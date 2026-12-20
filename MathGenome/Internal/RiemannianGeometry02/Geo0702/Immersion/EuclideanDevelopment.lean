import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.EuclideanDevelopment
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.AdaptedCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.FlatFrame
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.LocalPrimitive
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Geo0702.Immersion.EuclideanDevelopment

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData SmoothManifolds.BundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.BundleMetricData
  SmoothManifolds.FrameData SmoothManifolds.SectionExtensionData
  SmoothManifolds.ParametricTransversalityData SmoothManifolds.PartitionData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.TorsionMetricData
open P202.Geometry P202.Geometry.FlatLocalEuclidean
open Specs.Geo0702.Immersion.EuclideanDevelopment Specs.Geo0702.Core.BundleCurvature
open Specs.Geo0702.Immersion.ImmersionData (NormalData)
open Specs.Geo0702.Immersion.FundamentalData
open Geo0702.Immersion.FundamentalData (pairSection pairSection_val)
open Geo0702.Immersion.LocalPrimitive
open Set Filter
open scoped Topology ContDiff

universe u v w

private theorem exists_metric_coordinates {r : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] (A : V ≃ₗ[ℝ] Euclidean r) (G : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, G x y = G y x) (hp : ∀ x ≠ 0, 0 < G x x) :
    ∃ T : V ≃ₗ[ℝ] Euclidean r, ∀ x y, euclideanPairing r (T x) (T y) = G x y := by
  letI : InnerProductSpace.Core ℝ V := {
    inner := fun x y => G x y
    conj_inner_symm := fun x y => hs y x
    re_inner_nonneg := by
      intro x
      by_cases hx : x = 0
      · subst x; simp
      · exact (hp x hx).le
    add_left := G.map_add₂
    smul_left := by intros; simp
    definite := fun x hx => by
      by_contra h
      exact (ne_of_gt (hp x h)) hx }
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ V :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  have hd : Module.finrank ℝ V = r := by rw [A.finrank_eq]; simp [Euclidean]
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hd)
  refine ⟨b.toBasis.equivFun, fun x y => ?_⟩
  have h := b.repr.inner_map_map x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  exact h

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {F : M → Type w}
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) F)]
  {B : SmoothVectorBundle S r ι F} {W : Set M} {hW : IsOpen W}

private theorem tensor_zero_of_sections (D : Connection B) (R : Tensor B)
    (hR : Represents D R)
    (h : ∀ (X Y : Field S) (s : Section B) (p : M),
      (Geo0702.BundleData.bundleCurvature D X Y s).val p = 0) (p : M) :
    R.val p = 0 := by
  ext x y z
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p x
  obtain ⟨Y, hY⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p y
  obtain ⟨s, hs⟩ := ConnectionForms.section_evaluation_surjective B p z
  rw [← hX, ← hY, ← hs, hR]
  exact h X Y s p

private def frameComponent (b : LocalFrame B W hW)
    (s : Section B) (i : Fin r) : M → ℝ :=
  totalize (fun z : W => (b.basis z).equivFun (s.val z.val) i)

private theorem frameComponent_rep (b : LocalFrame B W hW)
    (s : Section B) (q : W) (i : Fin r) :
    ∃ f : GlobalSmooth S, f.val =ᶠ[𝓝 q.val] frameComponent b s i := by
  obtain ⟨f, hf⟩ := ConnectionForms.local_coefficients_representative B b _
    (restrictGlobalSection s W hW).property q
  exact ⟨f i, hf i⟩

private theorem frameComponent_smooth (b : LocalFrame B W hW)
    (s : Section B) (q : W) (i : Fin r) :
    ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val (frameComponent b s i) q.val := by
  obtain ⟨f, hf⟩ := frameComponent_rep b s q i
  exact SmoothManifolds.ScalarContDiffAt.congr
    ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property q.val) hf

private theorem frameComponent_derivative (D : Connection B) (b : LocalFrame B W hW)
    (h : ∀ (s : LocalSection B W hW) (q : W) (v : TangentSpace S q.val) (i : Fin r),
      scalarDerivative S (totalize (fun z : W => (b.basis z).equivFun (s.val z) i))
        q.val v =
        (b.basis q).equivFun (pointDerivative D (SmoothManifolds.SectionExtension.totalSection s.val)
          q.val v) i)
    (X : Field S) (s : Section B) (q : W) (i : Fin r) :
    scalarDerivative S (frameComponent b s i) q.val (X.val q.val) =
      (b.basis q).equivFun ((D.cov X s).val q.val) i := by
  let t := restrictGlobalSection s W hW
  have ht : ∀ᶠ z in 𝓝 q.val, s.val z = SmoothManifolds.SectionExtension.totalSection t.val z := by
    filter_upwards [hW.mem_nhds q.property] with z hz
    exact (SmoothManifolds.SectionExtension.totalSection_of_mem t.val z hz).symm
  have hd := ConnectionForms.pointDerivative_congr B D s.val _ q.val
    ⟨s, Eventually.of_forall (fun _ => rfl)⟩ ht
  have hh := h t q (X.val q.val) i
  change _ = (b.basis q).equivFun
    (ConnectionForms.pointDerivative D (SmoothManifolds.SectionExtension.totalSection t.val)
      q.val (X.val q.val)) i at hh
  rw [← hd, ConnectionForms.pointDerivative_global] at hh
  exact hh


private theorem in_chart_coordinates (d : TangentIndex S) (q : M)
    (hq : q ∈ d.val.source) (hb : q ∈ (tangentBundle S).baseSet d) :
    IsChartCoordinates S q d.val ((tangentBundle S).fiberCoordinates d q hb) := by
  have he : (tangentBundle S).fiberCoordinates d q hb =
      (tangentStructure S).fiberCoordinates.equiv d.val d.property q hq :=
    LinearEquiv.ext ((tangentRealization S).coordinates d q hq)
  rw [he]
  exact (tangentStructure S).fiberCoordinates.isCoordinates d.val d.property q hq

open private coordinate_field_germs from MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.FlatFrame

private theorem closed_of_coordinate_symmetry {d : ℕ} {O : Set (Euclidean n)}
    {α : Euclidean n → Euclidean n →L[ℝ] Euclidean d}
    (hO : IsOpen O) (hα : ContDiffOn ℝ (⊤ : ℕ∞) α O)
    (h : ∀ x ∈ O, ∀ j l : Fin n,
      fderiv ℝ α x (Pi.single j 1) (Pi.single l 1) =
        fderiv ℝ α x (Pi.single l 1) (Pi.single j 1)) :
    ClosedOn O α := by
  classical
  intro X Y hX hY x hx
  let D := fderiv ℝ α x
  let A : Euclidean n →ₗ[ℝ] Euclidean n →ₗ[ℝ] Euclidean d :=
    LinearMap.mk₂ ℝ (fun v w => D v w) (by intros; simp) (by intros; simp)
      (by intros; simp) (by intros; simp)
  have hA : A = A.flip := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro j
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro l
    simpa only [Pi.basisFun_apply, LinearMap.flip_apply, A, LinearMap.mk₂_apply, D] using h x hx j l
  have hsym : D (X x) (Y x) = D (Y x) (X x) :=
    LinearMap.congr_fun (LinearMap.congr_fun hA (X x)) (Y x)
  have hαx := (hα.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hXx := (hX.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hYx := (hY.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_clm_apply hαx hYx, fderiv_clm_apply hαx hXx]
  simp only [VectorField.lieBracket, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_sub]
  dsimp only [D] at hsym
  rw [hsym]
  abel

/-- Integrate a bundle-valued solder form after expressing it in a frame in
which the connection differentiates coefficients. -/
private theorem integrate_solder (D : Connection B)
    (b : LocalFrame B W hW) (p : W)
    (parallel : ∀ (X : Field S) (s : Section B) (q : W) (i : Fin r),
      scalarDerivative S (frameComponent b s i) q.val (X.val q.val) =
        (b.basis q).equivFun ((D.cov X s).val q.val) i)
    (θ : (q : M) → TangentSpace S q →ₗ[ℝ] F q)
    (σ : Field S → Section B)
    (hσ : ∀ X q, (σ X).val q = θ q (X.val q))
    (closed : ∀ X Y q, (D.cov X (σ Y)).val q - (D.cov Y (σ X)).val q =
      (σ (bracket X Y)).val q) :
    ∃ (U : Set M) (hU : IsOpen U) (_ : p.val ∈ U) (hUW : U ⊆ W)
      (T : SmoothManifold r .euclidean (ULift.{u} (Euclidean r))),
      liftedEuclideanChart r ∈ T.smoothStructure.val ∧
      ∃ f : M → Euclidean r,
        ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val (ULift.up ∘ f) U ∧
        ∀ q : U, HasEuclideanDifferential S T f q.val
          ((b.basis ⟨q.val, hUW q.property⟩).equivFun.toLinearMap.comp (θ q.val)) := by
  classical
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p.val
  let d : TangentIndex S := ⟨e, he⟩
  let inv : Euclidean n → M := fun x => e.symm (euclideanModelPoint x)
  let O := euclideanChartDomain d ∩ inv ⁻¹' W
  have hO : IsOpen O :=
    (e.symm.isOpen_inter_preimage hW).preimage continuous_euclideanModelPoint
  have hpO : (e p.val).val ∈ O := by
    refine ⟨e.map_source hp, ?_⟩
    change e.symm (e p.val) ∈ W
    rw [e.left_inv hp]
    exact p.property
  have hsrc {x : Euclidean n} (hx : x ∈ O) : inv x ∈ e.source :=
    e.map_target hx.1
  have hb {x : Euclidean n} (hx : x ∈ O) : inv x ∈ (tangentBundle S).baseSet d :=
    (tangentRealization S).baseSet d ▸ hsrc hx
  have hinv {x : Euclidean n} (hx : x ∈ O) : (e (inv x)).val = x :=
    congrArg Subtype.val (e.right_inv hx.1)
  have hbase (q : M) (hq : q ∈ e.source) : q ∈ (tangentBundle S).baseSet d :=
    (tangentRealization S).baseSet d ▸ hq
  let A (q : M) : Euclidean n →L[ℝ] Euclidean r :=
    if hq : q ∈ e.source ∩ W then
      (((b.basis ⟨q, hq.2⟩).equivFun.toLinearMap.comp (θ q)).comp
        ((tangentBundle S).fiberCoordinates d q (hbase q hq.1)).symm.toLinearMap).toContinuousLinearMap
    else 0
  let α : Euclidean n → Euclidean n →L[ℝ] Euclidean r := fun x => A (inv x)
  have htransport (q : M) (hq : q ∈ e.source) : α (e q).val = A q :=
    congrArg A (e.left_inv hq)
  have hαat (q : M) (hq : q ∈ e.source) (hqW : q ∈ W) (j : Fin n) :
      α (e q).val (Pi.single j 1) =
        (b.basis ⟨q, hqW⟩).equivFun (θ q (coordinateVector d j q)) := by
    rw [htransport q hq]
    simp only [A, dite_eq_left (show q ∈ e.source ∩ W from ⟨hq, hqW⟩),
      LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
      SmoothVectorBundle.fiberCoordinates_symm_apply, coordinateVector]
  have hchartW (q : M) (hq : q ∈ e.source) (hx : (e q).val ∈ O) : q ∈ W := by
    have h := hx.2
    change e.symm (e q) ∈ W at h
    rwa [e.left_inv hq] at h
  have hw (x : Euclidean n) (hx : x ∈ O) (j : Fin n) :
      ∃ X : Field S,
        (∀ᶠ q in 𝓝 (inv x), X.val q = coordinateVector d j q) ∧
        ∀ i : Fin r, (fun q => α (e q).val (Pi.single j 1) i) =ᶠ[𝓝 (inv x)]
          frameComponent b (σ X) i := by
    obtain ⟨X, hX⟩ := coordinate_field_germs d (inv x) (hb hx)
    refine ⟨X j, hX j, fun i => ?_⟩
    have hc : ContinuousAt (fun q => (e q).val) (inv x) :=
      continuous_subtype_val.continuousAt.comp (e.continuousAt (hsrc hx))
    have hp' : (e (inv x)).val ∈ O := by rwa [hinv hx]
    filter_upwards [hX j, e.open_source.mem_nhds (hsrc hx),
      hc.preimage_mem_nhds (hO.mem_nhds hp')] with q hq hqe hqx
    rw [hαat q hqe (hchartW q hqe hqx) j, frameComponent,
      totalize_of_mem _ _ (hchartW q hqe hqx), hσ, hq]
  have hαbasis (j : Fin n) (i : Fin r) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => α x (Pi.single j 1) i) O := by
    intro x hx
    obtain ⟨X, _, hX⟩ := hw x hx j
    have hs := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      (frameComponent_smooth b (σ X) ⟨inv x, hx.2⟩ i)
    obtain ⟨V, hV, hqV, f, hf, heq⟩ := hs.2 e he (hsrc hx)
    have hc : ContinuousAt inv x :=
      (e.continuousAt_symm hx.1).comp continuous_euclideanModelPoint.continuousAt
    have hEq : (fun y => α y (Pi.single j 1) i) =ᶠ[𝓝 x] f := by
      filter_upwards [(hX i).comp_tendsto hc, heq.comp_tendsto hc, hO.mem_nhds hx]
        with y hy hyf hyO
      simpa only [Function.comp_apply, hinv hyO] using hy.trans hyf.symm
    have hxf : x ∈ V := hinv hx ▸ hqV
    exact ((hf.contDiffAt (hV.mem_nhds hxf)).congr_of_eventuallyEq hEq).contDiffWithinAt
  have hα : ContDiffOn ℝ (⊤ : ℕ∞) α O := by
    apply contDiffOn_clm_apply.mpr
    intro v
    have hv := (Pi.basisFun ℝ (Fin n)).sum_repr v
    simp only [Pi.basisFun_repr, Pi.basisFun_apply] at hv
    have hh : (fun x => α x v) = fun x => ∑ j, v j • α x (Pi.single j 1) := by
      funext x
      conv_lhs => rw [← hv]
      simp
    rw [hh]
    exact ContDiffOn.sum (fun j _ => (contDiffOn_pi.mpr (hαbasis j)).const_smul (v j))
  have hsym (x : Euclidean n) (hx : x ∈ O) (j l : Fin n) :
      fderiv ℝ α x (Pi.single j 1) (Pi.single l 1) =
        fderiv ℝ α x (Pi.single l 1) (Pi.single j 1) := by
    obtain ⟨X, hX, hXf⟩ := hw x hx j
    obtain ⟨Y, hY, hYf⟩ := hw x hx l
    let q : W := ⟨inv x, hx.2⟩
    have hqO : (d.val q.val).val ∈ O := by
      change (e (inv x)).val ∈ O
      rwa [hinv hx]
    have hkb (a : Fin n) :
        (tangentBundle S).fiberCoordinates d q.val (hb hx) (coordinateVector d a q.val) =
          Pi.single a 1 := by
      exact ((tangentBundle S).fiberCoordinates d q.val (hb hx)).apply_symm_apply _
    have hder (Z A : Field S) (a t : Fin n) (i : Fin r)
        (hA : A.val q.val = coordinateVector d t q.val)
        (hf : (fun z => α (e z).val (Pi.single a 1) i) =ᶠ[𝓝 q.val]
          frameComponent b (σ Z) i) :
        fderiv ℝ α x (Pi.single t 1) (Pi.single a 1) i =
          (b.basis q).equivFun ((D.cov A (σ Z)).val q.val) i := by
      have hD := (hα.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
      have hcard : DifferentiableAt ℝ (fun y => α y (Pi.single a 1)) x :=
        hD.clm_apply (differentiableAt_const _)
      have hcalc := scalarDerivative_eq_fderiv d q.val (hb hx) _ _ O hO hqO
        (hαbasis a i) hf (A.val q.val)
      rw [parallel A (σ Z) q i, hA, hkb t, hinv hx] at hcalc
      rw [fderiv_apply hcard i, fderiv_clm_apply hD (differentiableAt_const _)] at hcalc
      simpa using hcalc.symm
    have hbr := LeviCivita.coordinate_bracket_zero d q.val (hb hx) j l X Y hX hY
    have heq := closed X Y q.val
    rw [hσ, hbr, map_zero, sub_eq_zero] at heq
    funext i
    rw [hder Y X l j i hX.self_of_nhds (hYf i), hder X Y j l i hY.self_of_nhds (hXf i), heq]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO _ hpO
  obtain ⟨T, hT⟩ := standard_target_exists.{u} r
  have hballtarget : Metric.ball (e p.val).val ε ⊆ Subtype.val '' e.target := by
    intro x hx
    exact ⟨euclideanModelPoint x, (hball hx).1, rfl⟩
  obtain ⟨ρ, f, _, hρε, hU, hpU, hf, hdf⟩ := local_primitive S T hT e he p.val hp ε hε
    hballtarget α (hα.mono hball) (closed_of_coordinate_symmetry Metric.isOpen_ball
      (hα.mono hball) (fun x hx => hsym x (hball hx)))
  let U := ChartDomain e (Metric.ball (e p.val).val ρ)
  have hsub (q : U) : (e q.val).val ∈ O :=
    hball (Metric.ball_subset_ball hρε.le q.property.2)
  have hUW : U ⊆ W := by
    intro q hq
    exact hchartW q hq.1 (hsub ⟨q, hq⟩)
  refine ⟨U, hU, hpU, hUW, T, hT, f, hf, fun q => ?_⟩
  let E := (tangentBundle S).fiberCoordinates d q.val (hbase q.val q.property.1)
  have hcoords : IsChartCoordinates S q.val e E :=
    in_chart_coordinates d q.val q.property.1 (hbase q.val q.property.1)
  have hd := hdf q.val q.property E hcoords
  have heq : (α (e q.val).val).toLinearMap.comp E.toLinearMap =
      (b.basis ⟨q.val, hUW q.property⟩).equivFun.toLinearMap.comp (θ q.val) := by
    rw [htransport q.val q.property.1]
    have hq : q.val ∈ e.source ∩ W := ⟨q.property.1, hUW q.property⟩
    simp only [A, dite_eq_left hq, LinearMap.coe_toContinuousLinearMap]
    apply LinearMap.ext
    intro v
    change (b.basis ⟨q.val, hUW q.property⟩).equivFun (θ q.val (E.symm (E v))) =
      (b.basis ⟨q.val, hUW q.property⟩).equivFun (θ q.val v)
    rw [LinearEquiv.symm_apply_apply]
  exact heq ▸ hd


theorem exists_development : ExistsDevelopment.{u,v,w} := by
  classical
  intro n k M _ S ι E _ _ _ B g C hC N he p
  obtain ⟨V, G, D, hθ, hG, hD, hmetric, hclosed, hcurv⟩ :=
    Geo0702.Immersion.AdaptedCurvature.exists_adapted_connection g C hC N
  letI := V.space.topology
  let σ : Field S → Section V.space.bundle :=
    fun X => ⟨fun q => thetaValue q (X.val q), hθ X⟩
  obtain ⟨R, hR, _⟩ := Geo0702.BundleCurvature.tensor_exists_unique D
  have hflat : Specs.Geo0702.Immersion.FlatFrame.FlatOn D R univ := by
    refine ⟨hR, fun q _ => tensor_zero_of_sections D R hR (fun X Y s z => ?_) q⟩
    simpa only [zero_smul] using hcurv 0 he X Y s z
  obtain ⟨j, hj⟩ := V.space.bundle.covers p
  obtain ⟨T₀, hT₀⟩ := exists_metric_coordinates
    (V.space.bundle.fiberCoordinates j p hj) (G.form p) (G.symmetric p) (G.positive p)
  obtain ⟨W, hW, hpW, _, b, _, hiso, hpar⟩ := Geo0702.Immersion.FlatFrame.metric_trivialization
    D R univ p isOpen_univ (mem_univ _) hflat G.form G.smooth hmetric
    (euclideanPairing (n + k)) T₀ hT₀
  have hpar' := frameComponent_derivative D b hpar
  obtain ⟨U, hU, hpU, hUW, T, hT, f, hf, hdf⟩ :=
    integrate_solder D b ⟨p, hpW⟩ hpar' (thetaValue (E := E)) σ (fun _ _ => rfl) hclosed
  let L (q : U) := (b.basis ⟨q.val, hUW q.property⟩).equivFun
  have hL (q : U) (x y : TangentSpace S q.val × E q.val) :
      euclideanPairing (n + k) (L q x) (L q y) = sumPairingValue g N q.val x y := by
    rw [← hG]
    exact hiso ⟨q.val, hUW q.property⟩ x y
  refine ⟨⟨U, hU, hpU, T, hT, f, hf, L, hL, hdf, ?_, ?_, ?_⟩⟩
  · intro q
    ext z
    constructor
    · rintro ⟨ξ, rfl⟩ x
      rw [hL]
      simp [sumPairingValue]
    · intro hz
      obtain ⟨⟨v, ξ⟩, rfl⟩ := (L q).surjective z
      have hzero := hz v
      change euclideanPairing (n + k) (L q (v, 0)) (L q (v, ξ)) = 0 at hzero
      rw [hL] at hzero
      have hv : pairing g q.val v v = 0 := by
        simpa [sumPairingValue] using hzero
      have hv' : v = 0 := by
        by_contra h
        exact (ne_of_gt (g.positive q.val v h)) hv
      exact ⟨ξ, by rw [hv']⟩
  · intro Y ξ q i
    let s := pairSection V Y ξ
    let z : W := ⟨q.val, hUW q.property⟩
    have hgerm : frameComponent b s i =ᶠ[𝓝 q.val]
        totalize (fun y : U => L y (Y.val y.val, ξ.val y.val) i) := by
      filter_upwards [hU.mem_nhds q.property] with y hy
      rw [frameComponent, totalize_of_mem _ _ (hUW hy), totalize_of_mem _ _ hy]
      rfl
    exact SmoothManifolds.ScalarContDiffAt.congr (frameComponent_smooth b s z i) hgerm
  · intro X Y ξ q i
    let s := pairSection V Y ξ
    let z : W := ⟨q.val, hUW q.property⟩
    have hgerm : frameComponent b s i =ᶠ[𝓝 q.val]
        totalize (fun y : U => L y (Y.val y.val, ξ.val y.val) i) := by
      filter_upwards [hU.mem_nhds q.property] with y hy
      rw [frameComponent, totalize_of_mem _ _ (hUW hy), totalize_of_mem _ _ hy]
      rfl
    obtain ⟨a, ha⟩ := frameComponent_rep b s z i
    rw [ConnectionForms.scalarDerivative_representative _ a _ (ha.trans hgerm),
      ← ConnectionForms.scalarDerivative_representative _ a _ ha, hpar' X s z i]
    rw [hD X Y ξ s (fun _ => rfl)]

end Geo0702.Immersion.EuclideanDevelopment
