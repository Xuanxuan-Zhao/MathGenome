import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LoopSets
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ParallelCriterion
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Transport
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.FixedVectors
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.PeriodCriterion
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo0702.Holonomy.FixedVectors

open Set Filter
open scoped Topology
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
open SmoothManifolds.BundleMetricData SmoothManifolds.FrameData SmoothManifolds.PathIntegration
open P202.ConnectionData
open Specs.Geo0702.Core.Transport
open Specs.Geo0702.Holonomy.FixedVectors

universe u v w

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

open private singleSubdivision from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base
open private fiberEquiv fiberEquiv_apply fiberEquiv_symm_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

private abbrev model (x : Euclidean n) : ModelSpace n .euclidean :=
  ⟨x, Set.mem_univ x⟩

private def affineRay (x₀ : Euclidean n) (z : Euclidean n × ℝ) : Euclidean n :=
  x₀ + z.2 • (z.1 - x₀)

private theorem affineRay_smooth (x₀ : Euclidean n) :
    ContDiff ℝ (⊤ : ℕ∞) (affineRay x₀) :=
  contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))

private theorem affineRay_mem {U : Set (Euclidean n)} (hU : Convex ℝ U)
    {x₀ x : Euclidean n} (h₀ : x₀ ∈ U) (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc 0 1) :
    affineRay x₀ (x, t) ∈ U := by
  exact hU.add_smul_mem h₀ (by simpa using hx) ht

private noncomputable def ray (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (p : M) (_hp : p ∈ e.source) (U : Set (Euclidean n)) (hU : Convex ℝ U)
    (h₀ : (e p).val ∈ U) (htarget : ∀ x ∈ U, model x ∈ e.target)
    (x : Euclidean n) : PiecewiseSmoothPath S 0 1 := by
  classical
  by_cases hx : x ∈ U
  · let f := fun t : ℝ => e.symm (model (affineRay (e p).val (x, t)))
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, model (affineRay (e p).val (x, t)) ∈ e.target :=
      fun t ht => htarget _ (affineRay_mem hU h₀ hx ht)
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => affineRay (e p).val (x, t)) :=
      (affineRay_smooth _).comp (contDiff_const.prodMk contDiff_id)
    have hfc : ContinuousOn f (Icc 0 1) :=
      e.continuousOn_symm.comp (Continuous.subtype_mk hf.continuous _).continuousOn hm
    have hs := SmoothManifolds.PeriodCriterion.smoothOnInterval_of_chart_coordinates
      S e he f 0 1 zero_le_one hfc (fun t ht => e.map_target (hm t ht))
      _ hf (fun t ht => congrArg Subtype.val (e.right_inv (hm t ht)))
    refine ⟨zero_le_one, fun t => f t, ?_⟩
    apply piecewiseSmoothOn_congr _ (fun _ ht => IccExtend_of_mem zero_le_one _ ht)
    apply piecewiseSmoothOn_of_smoothPieces S _ (singleSubdivision zero_lt_one)
    intro i hi
    have hi0 : i = 0 := by change i < 1 at hi; omega
    subst i
    simpa [singleSubdivision] using hs
  · exact (BasedPath.constant S p zero_le_one).val

private theorem ray_apply (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (p : M) (hp : p ∈ e.source) (U : Set (Euclidean n)) (hU : Convex ℝ U)
    (h₀ : (e p).val ∈ U) (htarget : ∀ x ∈ U, model x ∈ e.target)
    {x : Euclidean n} (hx : x ∈ U) (t : Icc (0 : ℝ) 1) :
    ray e he p hp U hU h₀ htarget x t = e.symm (model (affineRay (e p).val (x, t))) := by
  classical
  simp only [ray, dite_eq_left hx]

private theorem chartBall (e : ModelChart n .euclidean M) {p : M} (hp : p ∈ e.source) :
    ∃ ε > 0, ∀ x ∈ Metric.ball (e p).val ε, model x ∈ e.target := by
  have hm : Continuous (model : Euclidean n → ModelSpace n .euclidean) :=
    Continuous.subtype_mk continuous_id _
  have h := (e.open_target.preimage hm).mem_nhds (show model (e p).val ∈ e.target from e.map_source hp)
  exact Metric.mem_nhds_iff.mp h

private theorem paths_exist [ConnectedSpace M] (p q : M) :
    ∃ (a b : ℝ), Nonempty (BasedPath S a b p q) := by
  let R : Set M := {q | ∃ (a b : ℝ), Nonempty (BasedPath S a b p q)}
  have hlocal (z : M) : ∃ V : Set M, IsOpen V ∧ z ∈ V ∧
      ∀ y ∈ V, Nonempty (BasedPath S 0 1 z y) := by
    obtain ⟨e, he, hze⟩ := S.smoothStructure.property.1.1 z
    obtain ⟨ε, hε, htarget⟩ := chartBall e hze
    let U := Metric.ball (e z).val ε
    let V := e.source ∩ (fun y => (e y).val) ⁻¹' U
    have hV : IsOpen V := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      exact inter_mem (e.open_source.mem_nhds hy.1)
        ((continuous_subtype_val.continuousAt.comp (e.continuousAt hy.1))
          (Metric.isOpen_ball.mem_nhds hy.2))
    have h₀ : (e z).val ∈ U := Metric.mem_ball_self hε
    refine ⟨V, hV, ⟨hze, h₀⟩, ?_⟩
    intro y hy
    let γ := ray e he z hze U (convex_ball _ _) h₀ htarget (e y).val
    refine ⟨⟨γ, ?_, ?_⟩⟩
    · change γ ⟨0, by simp⟩ = z
      rw [show γ = ray e he z hze U (convex_ball _ _) h₀ htarget (e y).val from rfl,
        ray_apply e he z hze U (convex_ball _ _) h₀ htarget hy.2]
      simpa [affineRay] using e.left_inv hze
    · change γ ⟨1, by simp⟩ = y
      rw [show γ = ray e he z hze U (convex_ball _ _) h₀ htarget (e y).val from rfl,
        ray_apply e he z hze U (convex_ball _ _) h₀ htarget hy.2]
      simpa [affineRay] using e.left_inv hy.1
  have hop : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨a,b,⟨γ⟩⟩ := hz
    obtain ⟨V,hV,hzV,hpaths⟩ := hlocal z
    exact mem_of_superset (hV.mem_nhds hzV) (fun y hy =>
      let ⟨η⟩ := hpaths y hy
      ⟨0, 1, ⟨γ.concat η⟩⟩)
  have hclosed : IsClosed R := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨V,hV,hzV,hpaths⟩ := hlocal z
    apply mem_of_superset (hV.mem_nhds hzV)
    intro y hy hyR
    obtain ⟨a,b,⟨γ⟩⟩ := hyR
    obtain ⟨η⟩ := hpaths y hy
    exact hz ⟨0, 1, ⟨γ.concat η.reverse⟩⟩
  have hall := IsClopen.eq_univ ⟨hclosed, hop⟩
    (show R.Nonempty from ⟨p, 0, 0, ⟨BasedPath.constant S p le_rfl⟩⟩)
  exact show q ∈ R from hall ▸ Set.mem_univ q

private theorem basedTransport_equiv (C : BundleConnection B) {a b : ℝ} {p q : M}
    (γ : BasedPath S a b p q) :
    ∃ L : E p ≃ₗ[ℝ] E q, ∀ x, L x = γ.parallelTransport C x := by
  obtain ⟨L,hL,_⟩ := parallelTransportAt_linearEquiv C γ.val
    ⟨a, left_mem_Icc.mpr γ.val.ordered⟩ ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
  refine ⟨((fiberEquiv γ.property.1).symm.trans L).trans (fiberEquiv γ.property.2), ?_⟩
  intro x
  change fiberEquiv γ.property.2 (L ((fiberEquiv γ.property.1).symm x)) = _
  calc
    _ = fiberCast γ.property.2 (L ((fiberEquiv γ.property.1).symm x)) :=
      fiberEquiv_apply γ.property.2 _
    _ = γ.parallelTransport C x := congrArg (fiberCast γ.property.2)
      ((hL _).trans (congrArg (parallelTransport C γ.val) (fiberEquiv_symm_apply γ.property.1 x)))

private theorem loop_mem_holonomy [ConnectedSpace M] (C : BundleConnection B)
    (g : SmoothFiberMetric B) (hg : IsMetricCompatible C g.form)
    {p : M} {a b : ℝ} (γ : BasedLoop S a b p) :
    ∃ A ∈ fullHolonomy C g hg p, ∀ x, (A : E p ≃ₗ[ℝ] E p) x = γ.parallelTransport C x := by
  obtain ⟨L, hL⟩ := basedTransport_equiv C γ
  have hpair {q z : M} (h : q = z) (x y : E q) :
      g.form z (fiberCast h x) (fiberCast h y) = g.form q x y := by cases h; rfl
  have hmem : L ∈ fiberOrthogonalGroup (g.form p) := by
    intro x y
    rw [hL, hL]
    change g.form p (fiberCast γ.property.2 _) (fiberCast γ.property.2 _) = _
    rw [hpair]
    have ht := parallelTransportAt_pairing C g.form g.smooth hg γ.val
      ⟨a, left_mem_Icc.mpr γ.val.ordered⟩ ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
      (fiberCast γ.property.1.symm x) (fiberCast γ.property.1.symm y)
    exact ht.trans (hpair γ.property.1.symm x y)
  exact ⟨⟨L, hmem⟩, ⟨a,b,γ,hL⟩, hL⟩

private theorem parallelSection_along (C : BundleConnection B) (g : SmoothFiberMetric B)
    (hg : IsMetricCompatible C g.form) {σ : Section B} (hσ : IsParallelSection C σ)
    {p q : M} {a b : ℝ} (γ : BasedPath S a b p q) :
    γ.parallelTransport C (σ.val p) = σ.val q := by
  have hcast {y z : M} (h : y = z) : fiberCast h (σ.val y) = σ.val z := by cases h; rfl
  rw [BasedPath.parallelTransport, hcast,
    (ParallelCriterion.parallelSection_iff_endpoint_transport C g hg σ).mp hσ γ.val, hcast]

private theorem transport_independent (C : BundleConnection B)
    {p q : M} {x : E p} (hx : ∀ {a b : ℝ} (γ : BasedLoop S a b p), γ.parallelTransport C x = x)
    {a b c d : ℝ} (γ : BasedPath S a b p q) (η : BasedPath S c d p q) :
    γ.parallelTransport C x = η.parallelTransport C x := by
  have heq := hx (γ.concat η.reverse)
  rw [BasedPath.parallelTransport_concat] at heq
  exact (BasedPath.parallelTransport_reverse C η).2.injective
    (heq.trans ((BasedPath.parallelTransport_reverse C η).1 x).symm)

private theorem rays_smooth (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (p : M) (hp : p ∈ e.source) (U : Set (Euclidean n)) (hU : Convex ℝ U)
    (h₀ : (e p).val ∈ U) (htarget : ∀ x ∈ U, model x ∈ e.target) :
    SmoothFamilyPiece (ray e he p hp U hU h₀ htarget) U 0 1 := by
  let γ := ray e he p hp U hU h₀ htarget
  let F := affineRay (e p).val
  let f := fun z => e.symm (model (F z))
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := affineRay_smooth _
  have hm : Continuous (fun z => model (F z)) := Continuous.subtype_mk hF.continuous _
  have htgt (z : Euclidean n × ℝ) (hz : z ∈ U ×ˢ Icc (0 : ℝ) 1) :
      model (F z) ∈ e.target := htarget _ (affineRay_mem hU h₀ hz.1 hz.2)
  have hchart (z : Euclidean n × ℝ) (hz : z ∈ U ×ˢ Icc (0 : ℝ) 1) :
      (e (f z)).val = F z := congrArg Subtype.val (e.right_inv (htgt z hz))
  have heq (z : Euclidean n × ℝ) (hz : z ∈ U ×ˢ Icc (0 : ℝ) 1) :
      IccExtend (γ z.1).ordered (γ z.1).toFun z.2 = f z :=
    (IccExtend_of_mem (γ z.1).ordered _ hz.2).trans (ray_apply e he p hp U hU h₀ htarget hz.1 _)
  intro x hx t ht d hd hdt
  let z : Euclidean n × ℝ := (x, t)
  have hz : z ∈ U ×ˢ Icc (0 : ℝ) 1 := ⟨hx, ht⟩
  have hdf : f z ∈ d.source := heq z hz ▸ hdt
  obtain ⟨W, hW, hWz, G, hG, hGerm⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 e he d hd) (e.map_target (htgt z hz)) hdf
  have hf : ContinuousAt f z :=
    ContinuousAt.comp (f := fun z => model (F z)) (g := e.symm) (e.symm.continuousAt (htgt z hz)) hm.continuousAt
  refine ⟨F ⁻¹' W, hW.preimage hF.continuous, ?_, G ∘ F,
    hG.comp hF.contDiffOn (fun _ h => h), ?_⟩
  · change F z ∈ W
    rw [← hchart z hz]
    exact hWz
  filter_upwards [(hGerm.comp_tendsto hf).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := U ×ˢ Icc (0 : ℝ) 1) (a := z)] with z' hG' hz'
  change G (e (f z')).val = (d (f z')).val at hG'
  rw [hchart z' hz'] at hG'
  exact hG'.trans (congrArg (fun y => (d y).val) (heq z' hz').symm)

open private fiberCast_trivialization_symm trivialization_fiberCast from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Transport

private theorem section_coordinates (C : BundleConnection B)
    (s : (y : M) → E y)
    (hs : ∀ {a b : ℝ} {y z : M} (γ : BasedPath S a b y z),
      γ.parallelTransport C (s y) = s z)
    (p : M) (i : ι) (hi : p ∈ B.baseSet i)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source) :
    ∃ W : Set (Euclidean n), IsOpen W ∧ (e p).val ∈ W ∧
      ∃ F : Euclidean n → Euclidean r, ContDiffOn ℝ (⊤ : ℕ∞) F W ∧
        (fun y => F (e y).val) =ᶠ[𝓝 p] (fun y => ((B.trivialization i) ⟨y, s y⟩).2) := by
  obtain ⟨ε, hε, htarget⟩ := chartBall e hp
  let U := Metric.ball (e p).val ε
  have h₀ : (e p).val ∈ U := Metric.mem_ball_self hε
  let γ := ray e he p hp U (convex_ball _ _) h₀ htarget
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  have hstart (x : Euclidean n) (hx : x ∈ U) : γ x t₀ = p := by
    rw [ray_apply _ _ _ _ _ _ _ _ hx]
    simpa [affineRay, t₀] using e.left_inv hp
  have hend (x : Euclidean n) (hx : x ∈ U) : γ x t₁ = e.symm (model x) := by
    rw [ray_apply _ _ _ _ _ _ _ _ hx]
    simp [affineRay, t₁]
  have hcont : ContinuousOn (fun z : Euclidean n × Icc (0 : ℝ) 1 => γ z.1 z.2)
      (U ×ˢ univ) := by
    let m := fun z : Euclidean n × Icc (0 : ℝ) 1 =>
      model (affineRay (e p).val (z.1, z.2.val))
    have hm : Continuous m := Continuous.subtype_mk
      ((affineRay_smooth _).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
    apply (e.continuousOn_symm.comp hm.continuousOn (fun z hz =>
      htarget _ (affineRay_mem (convex_ball _ _) h₀ hz.1 z.2.property))).congr
    exact fun z hz => ray_apply _ _ _ _ _ _ _ _ hz.1 z.2
  let node : Fin (0 + 2) → ℝ := fun j => j.val
  have hpiece (j : Fin (0 + 1)) : SmoothFamilyPiece γ U (node j.castSucc) (node j.succ) := by
    have hj : j = 0 := Fin.ext (by have := j.isLt; change j.val = 0; omega)
    subst j
    simpa [node] using rays_smooth e he p hp U (convex_ball _ _) h₀ htarget
  let x₀ := (e p).val
  let v₀ := ((B.trivialization i) ⟨p, s p⟩).2
  have hv₀ : (B.trivialization i).symm p v₀ = s p := by
    dsimp only [v₀]
    rw [← SmoothVectorBundle.fiberCoordinates_apply B i p hi,
      ← SmoothVectorBundle.fiberCoordinates_symm_apply B i p hi]
    exact LinearEquiv.symm_apply_apply _ _
  have hsource : γ x₀ t₀ ∈ B.baseSet i := hstart x₀ h₀ ▸ hi
  have hterminal : γ x₀ t₁ ∈ B.baseSet i := by
    rw [hend x₀ h₀]
    exact e.left_inv hp ▸ hi
  obtain ⟨W, hW, hW₀, F, hF, hFG⟩ :=
    parallelTransportAt_smooth.{u,v,w,0} (B := B) C γ U Metric.isOpen_ball hcont
      node (fun j k hjk => Nat.cast_le.mpr hjk) (by simp [node]) (by simp [node]) hpiece
      t₀ (0 : Fin 1) i i x₀ h₀ t₁ (by simp [t₁, node]) hsource hterminal v₀
  let f := fun x : Euclidean n => ((x, (1 : ℝ)), v₀)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
  refine ⟨f ⁻¹' W, hW.preimage hf.continuous, hW₀, F ∘ f,
    hF.comp hf.contDiffOn (fun _ h => h), ?_⟩
  have hec : ContinuousAt (fun y => (e y).val) p :=
    ContinuousAt.comp (f := fun y => e y) (g := Subtype.val) continuous_subtype_val.continuousAt (e.continuousAt hp)
  have hUlim : ∀ᶠ y in 𝓝 p, (e y).val ∈ U :=
    hec (Metric.isOpen_ball.mem_nhds h₀)
  have hlim : Tendsto (fun y => f (e y).val) (𝓝 p)
      (𝓝[((U ×ˢ Icc (0 : ℝ) 1) ×ˢ univ)] (f x₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.continuous.continuousAt.comp hec,
      hUlim.mono (fun _ hy => ⟨⟨hy, t₁.property⟩, mem_univ _⟩)⟩
  have hlim' : Tendsto (fun y => f (e y).val) (𝓝 p)
      (𝓝[((U ×ˢ Icc (node (0 : Fin 1).castSucc) (node (0 : Fin 1).succ)) ×ˢ univ)]
        ((x₀, (t₁ : ℝ)), v₀)) := by
    simpa [node, t₁, f] using hlim
  filter_upwards [hFG.comp_tendsto hlim', hUlim, e.open_source.mem_nhds hp] with y hFy hyU hye
  have hq : γ (e y).val t₁ = y := (hend _ hyU).trans (e.left_inv hye)
  let β : BasedPath S 0 1 p y := ⟨γ (e y).val, hstart _ hyU, hq⟩
  have hEq := hs β
  change fiberCast hq (parallelTransportAt C (γ (e y).val) t₀ t₁
    (fiberCast (hstart _ hyU).symm (s p))) = s y at hEq
  rw [← hv₀, fiberCast_trivialization_symm] at hEq
  change F (f (e y).val) =
    ((B.trivialization i) ⟨(γ (e y).val) (projIcc 0 1 (γ (e y).val).ordered 1),
      parallelTransportAt C (γ (e y).val) t₀ (projIcc 0 1 (γ (e y).val).ordered 1)
        ((B.trivialization i).symm (γ (e y).val t₀) v₀)⟩).2 at hFy
  rw [projIcc_of_mem _ t₁.property] at hFy
  exact hFy.trans ((trivialization_fiberCast i hq _).symm.trans
    (congrArg (fun z => ((B.trivialization i) ⟨y, z⟩).2) hEq))

private theorem section_smooth (C : BundleConnection B)
    (s : (y : M) → E y)
    (hs : ∀ {a b : ℝ} {y z : M} (γ : BasedPath S a b y z),
      γ.parallelTransport C (s y) = s z) :
    SmoothManifolds.SectionExtensionData.SmoothSection B s := by
  intro p
  obtain ⟨i, hi⟩ := B.covers p
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates B i hi
  refine ⟨?_, fun e he hp => section_coordinates C s hs p i hi e he hp⟩
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨W, hW, hpW, F, hF, hG⟩ := section_coordinates C s hs p i hi e he hp
  have hec : ContinuousAt (fun y => (e y).val) p :=
    ContinuousAt.comp (f := fun y => e y) (g := Subtype.val) continuous_subtype_val.continuousAt (e.continuousAt hp)
  have hcomp : ContinuousAt (fun y => F (e y).val) p :=
    ContinuousAt.comp (f := fun y => (e y).val) (g := F)
      (hF.continuousOn.continuousAt (hW.mem_nhds hpW)) hec
  exact hcomp.congr hG

theorem evaluation_iso : EvaluationIso.{u,v,w} := by
  intro n r M _ _ S ι E _ _ _ B C g hg p
  classical
  have hfixed (σ : parallelSections C) : σ.val.val p ∈ fixedVectors C g hg p := by
    intro A hA
    obtain ⟨a,b,γ,hγ⟩ := hA
    exact (hγ _).trans (parallelSection_along C g hg σ.property γ)
  let ev : parallelSections C →ₗ[ℝ] fixedVectors C g hg p :=
    { toFun := fun σ => ⟨σ.val.val p, hfixed σ⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro σ τ h
    have hp : σ.val.val p = τ.val.val p := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    funext q
    obtain ⟨a,b,⟨γ⟩⟩ := paths_exist (S := S) p q
    rw [← parallelSection_along C g hg σ.property γ,
      ← parallelSection_along C g hg τ.property γ, hp]
  have hsurj : Function.Surjective ev := by
    intro x
    have hloop {a b : ℝ} (γ : BasedLoop S a b p) : γ.parallelTransport C x.val = x.val := by
      obtain ⟨A,hA,hγ⟩ := loop_mem_holonomy C g hg γ
      exact (hγ x.val).symm.trans (x.property A hA)
    have hex (q : M) : ∃ a b : ℝ, Nonempty (BasedPath S a b p q) := paths_exist p q
    let path (q : M) : BasedPath S (hex q).choose (hex q).choose_spec.choose p q :=
      Classical.choice (hex q).choose_spec.choose_spec
    let s (q : M) : E q := (path q).parallelTransport C x.val
    have hs {a b : ℝ} {y z : M} (γ : BasedPath S a b y z) :
        γ.parallelTransport C (s y) = s z := by
      exact (BasedPath.parallelTransport_concat C (path y) γ x.val).symm.trans
        (transport_independent C hloop ((path y).concat γ) (path z))
    let σ : Section B := ⟨s, section_smooth C s hs⟩
    have hσ : IsParallelSection C σ := by
      apply (ParallelCriterion.parallelSection_iff_endpoint_transport C g hg σ).mpr
      intro a b γ
      exact hs (⟨γ, rfl, rfl⟩ : BasedPath S a b γ.start γ.finish)
    refine ⟨⟨σ, hσ⟩, Subtype.ext ?_⟩
    change s p = x.val
    exact hloop (path p)
  exact ⟨LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩, fun _ => rfl⟩

end Geo0702.Holonomy.FixedVectors
