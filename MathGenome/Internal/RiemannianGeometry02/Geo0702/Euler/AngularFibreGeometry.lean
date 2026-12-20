import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularFibreGeometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.EuclideanSphericalModels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.RelativeManifoldApproximation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.ProperEmbedding
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

noncomputable section

namespace Geo0702.Euler.AngularFibreGeometry

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.FrameData
open SmoothManifolds.MapClassData SmoothManifolds.TangentData
open Specs.Geo0702.Euler.AngularForm Specs.Geo0702.Euler.Pfaffian
open Geo0702.FrameData (BundleOrientation)
open Bundle Module Set Filter
open scoped Topology

universe u v

private theorem pairing_in_basis {r : ℕ} {F : Type u} [AddCommGroup F] [Module ℝ F]
    (g : LinearMap.BilinForm ℝ F) (e : Basis (Fin r) ℝ F)
    (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0) (x y : F) :
    g x y = ∑ i, e.repr x i * e.repr y i := by
  calc
    g x y = g (∑ i, e.repr x i • e i) (∑ j, e.repr y j • e j) := by
      rw [e.sum_repr, e.sum_repr]
    _ = _ := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp [he, mul_comm]


private theorem smooth_open_target {n d : ℕ} {a k : ModelKind}
    {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
    (S : SmoothManifold n a M) (Q : SmoothManifold d k X)
    (U : Set M) (hU : IsOpen U) (f : X → U)
    (hf : IsSmoothMap Q S (fun x => (f x).val)) :
    IsSmoothMap Q (frameDomainValue S U hU).manifold f := by
  let O := frameDomainValue S U hU
  let T := O.manifold
  intro x
  obtain ⟨c, hc, hx⟩ := Q.smoothStructure.property.1.1 x
  obtain ⟨e, he, hfx⟩ := S.smoothStructure.property.1.1 (f x).val
  let eU := e.subtypeRestr (s := ⟨U, hU⟩) ⟨f x⟩
  have heU : eU ∈ T.smoothStructure.val := by
    change eU ∈ O.manifold.smoothStructure.val
    rw [O.induced]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas
        (⊤ : ℕ∞) _ S.smoothStructure.property.1 U hU) ⟨⟨f x⟩, e, he, rfl⟩
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    Q.smoothStructure.property.1 T.smoothStructure.property.1 f x).mpr
  refine ⟨?_, c, hc, eU, heU, hx, ?_, ?_⟩
  · exact ((continuous_iff_continuousAt.mpr (fun y => (hf y).1)).subtype_mk
      (fun y => (f y).property)).continuousAt
  · simpa [eU] using hfx
  · exact (hf x).2 c hc e he hx hfx

private theorem constant_smoothAt {n d : ℕ} {a k : ModelKind}
    {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
    (S : SmoothManifold n a M) (Q : SmoothManifold d k X) (p : M) (x : X) :
    ManifoldSmoothAt Q.smoothStructure.val S.smoothStructure.val (fun _ : X => p) x :=
  ⟨continuousAt_const, fun _ _ c _ _ _ =>
    ⟨univ, isOpen_univ, mem_univ _, fun _ => (c p).val, contDiffOn_const, EventuallyEq.rfl⟩⟩

open P202.Geometry.EuclideanSphericalModels
open P202.SpaceFormData (Sphere)
open SmoothManifolds.RelativeManifoldApproximation
open SmoothManifolds.FiniteRegularityData (chartDerivative)

private theorem vector_to_euclidean {d k : ℕ} {a : ModelKind}
    {X : Type u} [TopologicalSpace X] (Q : SmoothManifold d a X)
    {f : X → EuclideanSpace ℝ (Fin k)}
    (hf : ∀ x, VectorSmoothAt Q.smoothStructure.val f x) :
    IsSmoothMap Q (euclideanManifold k) f := by
  intro x
  obtain ⟨c, hc, hx⟩ := Q.smoothStructure.property.1.1 x
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    Q.smoothStructure.property.1 (euclideanManifold k).smoothStructure.property.1 f x).mpr
  refine ⟨(hf x).1, c, hc, euclideanChart k, euclideanChart_mem k, hx, by simp, ?_⟩
  exact ((hf x).postcomp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).contDiff).2 c hc hx

private theorem euclidean_to_vector {d k : ℕ} {a : ModelKind}
    {X : Type u} [TopologicalSpace X] (Q : SmoothManifold d a X)
    {f : X → EuclideanSpace ℝ (Fin k)}
    (hf : IsSmoothMap Q (euclideanManifold k) f) (x : X) :
    VectorSmoothAt Q.smoothStructure.val f x := by
  have h : VectorSmoothAt Q.smoothStructure.val (fun y => WithLp.ofLp (f y)) x :=
    ⟨(PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).continuous.continuousAt.comp (hf x).1,
      fun c hc hx => (hf x).2 c hc (euclideanChart k) (euclideanChart_mem k) hx (by simp)⟩
  exact h.postcomp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.contDiff

private theorem immersion_of_comp {l d n : ℕ} {a b c : ModelKind}
    {X : Type u} {Y : Type v} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (Q : SmoothManifold l a X) (R : SmoothManifold d b Y) (S : SmoothManifold n c Z)
    (f : X → Y) (g : Y → Z) (hf : IsSmoothMap Q R f) (hg : IsSmoothMap R S g)
    (hgf : IsSmoothMap Q S (g ∘ f)) (hi : IsImmersion Q S (g ∘ f)) :
    IsImmersion Q R f := by
  intro x
  obtain ⟨e, he, hx⟩ := Q.smoothStructure.property.1.1 x
  obtain ⟨d, hd, hfx⟩ := R.smoothStructure.property.1.1 (f x)
  obtain ⟨k, hk, hgfx⟩ := S.smoothStructure.property.1.1 (g (f x))
  have h₁ := SmoothManifolds.manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ le_top hf
  have h₂ := SmoothManifolds.manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ le_top hgf
  apply (SmoothManifolds.MapClasses.chart_invariants Q R f h₁ x e d he hd hx hfx).2.1.mpr
  have hinj := (SmoothManifolds.MapClasses.chart_invariants
    Q S (g ∘ f) h₂ x e k he hk hx hgfx).2.1.mp (hi x)
  rw [SmoothManifolds.FiniteRegularity.chartDerivative_comp (⊤ : ℕ∞) le_top e d k f g
    x hx (hf x).1 ((hf x).2 e he d hd hx hfx) ((hg (f x)).2 d hd k hk hfx hgfx)] at hinj
  exact fun _ _ h => hinj (congrArg (chartDerivative d k g (f x)) h)

private theorem sphere_transport_immersion {d : ℕ} {X : Type u} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] (h : Sphere d 1 ≃ₜ X) :
    let R := sphereManifold d 1 one_pos
    let Q := transportedManifold R h
    IsImmersion Q (euclideanManifold (d+1)) (fun x => (h.symm x).val) := by
  intro R Q x
  let Z := euclideanManifold (d+1)
  let j : Sphere d 1 → EuclideanSpace ℝ (Fin (d+1)) := Subtype.val
  have hj := sphere_inclusion_smooth d 1 one_pos
  have hf : IsSmoothMap Q Z (j ∘ h.symm) :=
    SmoothManifolds.manifoldContDiff_comp _ _ _ _ R.smoothStructure.property.1.1 _ _
      (transportedManifold_maps R h).2 hj
  obtain ⟨e, he, hx⟩ := R.smoothStructure.property.1.1 (h.symm x)
  let t := h.symm.toOpenPartialHomeomorph.trans e
  have ht : t ∈ Q.smoothStructure.val :=
    SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.transportAtlas_isContDiffAtlas _ _ _ R.smoothStructure.property.1)
      ⟨e, he, rfl⟩
  have hxt : x ∈ t.source := ⟨mem_univ _, hx⟩
  let k := euclideanChart (d+1)
  have hk := euclideanChart_mem (d+1)
  have hxk : j (h.symm x) ∈ k.source := by simp [k]
  have hi : IsImmersionAt R Z j (h.symm x) :=
    (SmoothManifolds.MapClasses.smooth_tangent_invariants R Z j hj _
      _ (sphereDifferential_spec d 1 one_pos _)).2.1.mpr
      (sphereDifferential_injective d 1 one_pos _)
  have hinj := (SmoothManifolds.MapClasses.chart_invariants R Z j
    (SmoothManifolds.manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ le_top hj)
    (h.symm x) e k he hk hx hxk).2.1.mp hi
  apply (SmoothManifolds.MapClasses.chart_invariants Q Z (j ∘ h.symm)
    (SmoothManifolds.manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ le_top hf)
    x t k ht hk hxt hxk).2.1.mpr
  have hder := SmoothManifolds.FiniteRegularity.chartDerivative_exists (⊤ : ℕ∞)
    (by simp) e k j (h.symm x) ((hj (h.symm x)).2 e he k hk hx hxk)
  obtain ⟨F, hF, heq⟩ := hder
  have hderiv : chartDerivative t k (j ∘ h.symm) x = chartDerivative e k j (h.symm x) :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq t
      (fun y => (k (j (h.symm y))).val) x hxt _
      ⟨F, hF, heq.comp_tendsto h.symm.continuous.continuousAt⟩
  rwa [hderiv]

section Bundle

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- Extend the prescribed basis by applying its fixed change of basis
to a local positive orthonormal frame. -/
private theorem extend_basis (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (p : M) (e : Basis (Fin r) ℝ (E p))
    (he : ∀ i j, g.form p (e i) (e j) = if i = j then 1 else 0)
    (ho : e.orientation = o.fiber p) :
    ∃ (V : Set M) (hV : IsOpen V) (hp : p ∈ V) (b : LocalFrame B V hV),
      isPositiveOrthonormalValue g o b ∧ b.basis ⟨p, hp⟩ = e := by
  obtain ⟨V, hV, hp, b₀, hb₀⟩ := o.local_positive p
  obtain ⟨f, hf⟩ := Geo0702.Core.Frames.localOrthonormalFrame g b₀
  let pV : V := ⟨p, hp⟩
  let L (x : V) : E p ≃ₗ[ℝ] E x.val :=
    (f.basis pV).repr.trans (f.basis x).repr.symm
  have hL (x : V) (v : E p) :
      L x v = ∑ j, (f.basis pV).repr v j • f.section_ j x := by
    rw [← (f.basis x).sum_repr (L x v)]
    simp only [L, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, f.basis_eq]
  let b : LocalFrame B V hV := {
    section_ := fun j x => L x (e j)
    basis := fun x => e.map (L x)
    basis_eq := fun x j => Basis.map_apply _ _ _
    smooth := by
      intro j x
      obtain ⟨k, hk⟩ := B.covers x.val
      apply SmoothManifolds.Frames.smoothAt_of_sectionCoordinates B V hV k _ x hk
      have hs : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val V hV)
          (fun y => ∑ l, (f.basis pV).repr (e j) l •
            SmoothManifolds.Frames.sectionCoordinates B V k (f.section_ l) y) x := by
        apply VectorSmoothAt.sum
        intro l
        exact (SmoothManifolds.Frames.sectionCoordinates_smoothAt B V hV k
          _ x hk (f.smooth l x)).postcomp (contDiff_id.const_smul _)
      apply hs.congr
      have hopen : IsOpen (B.baseSet k) :=
        B.trivialization_baseSet k ▸ (B.trivialization k).open_baseSet
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hk)] with y hy
      change _ = SmoothManifolds.Frames.sectionCoordinates B V k (fun z => L z (e j)) y
      simp only [SmoothManifolds.Frames.sectionCoordinates,
        ← B.fiberCoordinates_apply k y.val hy, hL, map_sum, map_smul] }
  refine ⟨V, hV, hp, b, ?_, ?_⟩
  · intro x
    constructor
    · intro i j
      change g.form x.val (L x (e i)) (L x (e j)) = _
      rw [pairing_in_basis (g.form x.val) (f.basis x) (hf x).1, ← he i j,
        pairing_in_basis (g.form p) (f.basis pV) (hf pV).1]
      simp [L]
    · have hmap : (f.basis pV).map (L x) = f.basis x := by
        apply DFunLike.ext
        intro j
        simp [L]
      change (e.map (L x)).orientation = _
      calc
        (e.map (L x)).orientation = ((f.basis pV).map (L x)).orientation := by
          rw [Basis.orientation_map, Basis.orientation_map, ho, (hf pV).2, hb₀ pV]
        _ = o.fiber x.val := by rw [hmap, (hf x).2, hb₀ x]
  · apply DFunLike.ext
    intro j
    simp [b, L, pV]


/-- A trivialization identifies the induced fibre topology with the topology
on its vector coordinates. -/
private def fibre_chart (p : M) (i : ι) (hi : p ∈ B.baseSet i) :
    letI := fibreTopology (r := r) (E := E) p
    E p ≃ₜ Euclidean r := by
  letI := fibreTopology (r := r) (E := E) p
  let t := B.trivialization i
  have hp : p ∈ t.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  refine {
    toEquiv := (B.fiberCoordinates i p hi).toEquiv
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · have hcont : Continuous (fun x : E p => (⟨p, x⟩ : TotalSpace (Euclidean r) E)) :=
      continuous_induced_dom
    apply continuous_iff_continuousAt.mpr
    intro x
    have htx : (⟨p, x⟩ : TotalSpace (Euclidean r) E) ∈ t.source := t.mem_source.mpr hp
    exact (t.toOpenPartialHomeomorph.continuousAt htx).snd.comp hcont.continuousAt
  · apply continuous_induced_rng.mpr
    apply continuous_iff_continuousAt.mpr
    intro x
    have hc := (t.toOpenPartialHomeomorph.continuousAt_symm (t.mem_target.mpr hp : (p, x) ∈ t.target)).comp
      (continuous_const.prodMk continuous_id : Continuous (fun y : Euclidean r => (p, y))).continuousAt
    change ContinuousAt (fun y => (⟨p, (B.fiberCoordinates i p hi).symm y⟩ :
      TotalSpace (Euclidean r) E)) x
    simp only [B.fiberCoordinates_symm_apply]
    change ContinuousAt (fun y => (⟨p, t.symm p y⟩ : TotalSpace (Euclidean r) E)) x
    simpa only [t.mk_symm hp, Function.comp_def] using hc

end Bundle

private theorem smooth_comp {d l n : ℕ} {a b c : ModelKind}
    {X : Type u} {Y : Type v} {Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z]
    {Q : SmoothManifold d a X} {R : SmoothManifold l b Y} {S : SmoothManifold n c Z}
    {f : X → Y} {g : Y → Z} (hf : IsSmoothMap Q R f) (hg : IsSmoothMap R S g) :
    IsSmoothMap Q S (g ∘ f) :=
  SmoothManifolds.manifoldContDiff_comp _ _ _ _ R.smoothStructure.property.1.1 f g hf hg

private theorem immersion_comp {d l n : ℕ} {a b c : ModelKind}
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (Q : SmoothManifold d a X) (R : SmoothManifold l b Y) (S : SmoothManifold n c Z)
    (f : X → Y) (g : Y → Z) (hf : IsSmoothMap Q R f) (hg : IsSmoothMap R S g)
    (hi : IsImmersion Q R f) (hj : IsImmersion R S g) :
    IsImmersion Q S (g ∘ f) := by
  intro x
  let L := SmoothManifolds.differential Q R f hf x
  let K := SmoothManifolds.differential R S g hg (f x)
  have hL := SmoothManifolds.differential_spec Q R f hf x
  have hK := SmoothManifolds.differential_spec R S g hg (f x)
  have hcomp := SmoothManifolds.differential_comp Q R S f g hf hg x L K hL hK
  apply (SmoothManifolds.MapClasses.smooth_tangent_invariants Q S _ (smooth_comp hf hg)
    x _ hcomp).2.1.mpr
  exact ((SmoothManifolds.MapClasses.smooth_tangent_invariants R S g hg _ K hK).2.1.mp
    (hj (f x))).comp
      ((SmoothManifolds.MapClasses.smooth_tangent_invariants Q R f hf x L hL).2.1.mp (hi x))

open Specs.Geo0702.Euler.AngularFibreGeometry (unitFibreGeometryType)

theorem unitFibreGeometry : unitFibreGeometryType.{u,v} := by
  intro n m a M _ S ι E _ _ _ B hm g o hU T hp P g' o' hg' ho' p
  letI := P.space.topology
  letI := fibreTopology (r := 2*m) (E := E) p
  -- Choose a basis to build the atlas before introducing the prescribed basis.
  let d := 2*m-1
  have hd : 2*m = d+1 := by dsimp [d]; omega
  obtain ⟨V₀, hV₀, hp₀, f₀, _⟩ := o.local_positive p
  obtain ⟨f, hf⟩ := Geo0702.Core.Frames.localOrthonormalFrame g f₀
  let e := (f.basis ⟨p, hp₀⟩).reindex (finCongr hd)
  have he : ∀ i j, g.form p (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    simpa [e] using (hf ⟨p, hp₀⟩).1 ((finCongr hd).symm i) ((finCongr hd).symm j)
  obtain ⟨i, hi⟩ := B.covers p
  let J := B.fiberCoordinates i p hi
  let L : E p ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d+1)) :=
    e.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (d+1) → ℝ)).symm
  let A := (J.symm.trans L).toContinuousLinearEquiv
  let H : E p ≃ₜ EuclideanSpace ℝ (Fin (d+1)) :=
    (fibre_chart (B := B) p i hi).trans A.toHomeomorph
  have hH (x : E p) : H x = L x := by
    change L (J.symm (J x)) = L x
    rw [LinearEquiv.symm_apply_apply]
  have hnorm (x : E p) : g.form p x x = ‖H x‖^2 := by
    rw [hH, EuclideanSpace.real_norm_sq_eq, pairing_in_basis _ e he]
    simp [L, pow_two]
  let Hs : UnitFibre g p ≃ₜ Sphere d 1 := H.subtype (fun x => by
    change g.form p x x = 1 ↔ H x ∈ Metric.sphere 0 1
    rw [hnorm, mem_sphere_zero_iff_norm]
    constructor
    · intro h
      nlinarith [norm_nonneg (H x)]
    · intro h
      rw [h, one_pow])
  letI : T2Space (UnitFibre g p) := Hs.isEmbedding.t2Space
  letI : SecondCountableTopology (UnitFibre g p) := Hs.isEmbedding.secondCountableTopology
  letI : CompactSpace (UnitFibre g p) := Hs.symm.compactSpace
  let R := sphereManifold d 1 one_pos
  let Q := transportedManifold R Hs.symm
  have hHs : IsSmoothMap Q R Hs := (transportedManifold_maps R Hs.symm).2
  have hs : IsSmoothMap Q (euclideanManifold (d+1)) (fun x => (Hs x).val) :=
    smooth_comp hHs (sphere_inclusion_smooth d 1 one_pos)
  have hv (x : UnitFibre g p) : VectorSmoothAt Q.smoothStructure.val (fun y => H y.val) x :=
    euclidean_to_vector Q hs x
  let fTot (x : UnitFibre g p) : TotalSpace (Euclidean (2*m)) E := ⟨p, x.val⟩
  have hTot : IsSmoothMap Q B.totalManifold fTot := by
    intro x
    apply SmoothManifolds.Frames.smoothAt_from_trivialization B Q.smoothStructure.property.1 i hi
      (constant_smoothAt S Q p x) ((hv x).postcomp A.symm.contDiff) (fun _ => rfl)
    exact Eventually.of_forall fun y => (A.symm_apply_apply (J y.val)).symm
  let j := fibreInclusion g p
  have hj : IsSmoothMap Q T j := smooth_open_target B.totalManifold Q _ hU j hTot
  -- In this open trivialization, the fibre map has the round inclusion as
  -- its vertical component. The chart chain rule transfers injectivity.
  let U₀ : Set (Punctured (r := 2*m) (E := E)) := projection ⁻¹' B.baseSet i
  have hU₀ : IsOpen U₀ := (B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet).preimage
    (continuous_iff_continuousAt.mpr (fun z => (hp z).1))
  obtain ⟨T₀, hT₀, _⟩ := SmoothManifolds.BoundaryRegularLevels.open_subset_embedding_boundary T U₀ hU₀
  let j₀ : UnitFibre g p → U₀ := fun x => ⟨j x, hi⟩
  have hj₀ : IsSmoothMap Q T₀ j₀ :=
    SmoothManifolds.SubmanifoldRestrictions.restrict_embedded_target Q T _ _ T₀ j
      (fun _ => hi) hT₀ hj
  have hval : IsSmoothMap T₀ B.totalManifold (fun z : U₀ => z.val.val) :=
    smooth_comp hT₀.1 (frameDomainValue B.totalManifold _ hU).smooth_inclusion
  let coords (z : U₀) := A (((B.trivialization i) z.val.val).2)
  have hcoords : IsSmoothMap T₀ (euclideanManifold (d+1)) coords := by
    apply vector_to_euclidean T₀
    intro z
    exact ((SmoothManifolds.Frames.trivializationCoordinates_smoothAt B i z.val.val z.property).comp (g := fun y : U₀ => y.val.val)
      B.totalManifold.smoothStructure.property.1.1 (hval z)).postcomp A.contDiff
  have hcj : IsImmersion Q (euclideanManifold (d+1)) (coords ∘ j₀) :=
    sphere_transport_immersion Hs.symm
  have him₀ := immersion_of_comp Q T₀ (euclideanManifold (d+1)) j₀ coords hj₀ hcoords hs hcj
  have him : IsImmersion Q T j := immersion_comp Q T₀ T j₀ Subtype.val hj₀ hT₀.1 him₀ hT₀.2.2.1
  have hinj : Function.Injective j :=
    fun _ _ h => Subtype.ext (TotalSpace.mk_injective p (congrArg Subtype.val h))
  refine ⟨Q, SmoothManifolds.ProperEmbedding.compact_injective_immersion Q T j hj hinj him, ?_⟩
  intro b hb ho
  constructor
  · intro k x _
    let W : EuclideanSpace ℝ (Fin (d+1)) →L[ℝ] ℝ :=
      (((b.coord k).comp L.symm.toLinearMap).toContinuousLinearMap)
    have hw := (hv x).postcomp W.contDiff
    exact hw.congr (Eventually.of_forall fun y => by
      change b.coord k (L.symm (H y.val)) = b.repr y.val k
      rw [hH, LinearEquiv.symm_apply_apply]
      rfl)
  · obtain ⟨V, hV, hmem, b, hb, hbasis⟩ := extend_basis g o p b hb ho
    refine ⟨V, hV, hmem, b, hb, hbasis, ?_, ?_, ?_⟩
    · exact smooth_open_target T Q _ _ _ hj
    · intro z
      exact ⟨fun k l => by rw [hg']; exact (hb ⟨projection z.val, z.property⟩).1 k l,
        by rw [ho']; exact (hb ⟨projection z.val, z.property⟩).2⟩
    · exact fun _ => hbasis

end Geo0702.Euler.AngularFibreGeometry
