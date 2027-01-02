import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MultiJetParameterJet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.TOP08.Geometry IndexGeometry.TOP08.JetSpec
namespace IndexGeometry.TOP08.MultiJetParameterJet
open ContinuousLinearMap
set_option maxHeartbeats 1000000

variable {D T U V W : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem mixed {H : T × U → W} {a : T} {y : U}
    (hs : ContDiffAt ℝ ∞ H (a,y)) (d : T) :
    HasFDerivAt (fun u => fderiv ℝ H (a,u) (d,0))
      (fderiv ℝ (fun w => (fderiv ℝ H w).comp (inr ℝ T U)) (a,y) (d,0)) y := by
  have hd := ((hs.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have ha := hd.clm_comp (hasFDerivAt_const (inr ℝ T U) (a,y) (𝕜 := ℝ))
  have hi := (hasFDerivAt_const a y (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
  have hb := (hd.comp y hi).clm_apply (hasFDerivAt_const (d,(0 : U)) y (𝕜 := ℝ))
  rw [ha.fderiv]
  convert hb using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  simp
  exact hs.isSymmSndFDerivAt (by simp) _ _

private theorem vertical {s : Set U} {y : U} (hy : y ∈ s)
    {g : U → V} (hg : ContDiffWithinAt ℝ ∞ g s y)
    {r : U → V → W} (hr : ContDiffWithinAt ℝ ∞ (Function.uncurry r)
      (s ×ˢ univ) (y,g y)) :
    DifferentiableWithinAt ℝ (fun u => fderiv ℝ (r u) (g u)) s y ∧
    ∀ᶠ u in 𝓝[s] y, DifferentiableAt ℝ (r u) (g u) := by
  constructor
  · have h := hr.fderivWithin (hg.of_le (m := 1) (by simp)) uniqueDiffOn_univ
      (by simp) hy (fun _ _ => mem_univ _)
    simpa only [fderivWithin_univ] using h.differentiableWithinAt one_ne_zero
  · have ht : Tendsto (fun u => (u,g u)) (𝓝[s] y) (𝓝[s ×ˢ univ] (y,g y)) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact tendsto_id.prodMk hg.continuousWithinAt
    have he := (hr.of_le (m := 1) (by simp)).eventually (by simp)
    rw [insert_eq_self.mpr (show (y,g y) ∈ s ×ˢ (univ : Set V) from ⟨hy,trivial⟩)] at he
    filter_upwards [ht.eventually he, self_mem_nhdsWithin] with u hu hus
    exact ((hu.differentiableWithinAt one_ne_zero).hasFDerivWithinAt.comp_hasFDerivAt
      (g u) ((hasFDerivAt_const u (g u)).prodMk (hasFDerivAt_id (g u)))
      (Eventually.of_forall fun _ => ⟨hus,trivial⟩)).differentiableAt

private theorem parameter [FiniteDimensional ℝ D]
    {H : (D × T) × U → W} {p : D} {t : T} {u : U}
    (hH : DifferentiableAt ℝ H ((p,t),u))
    (l : D →ₗ[ℝ] V) {r : V → W} (hr : DifferentiableAt ℝ r (l p))
    (he : ∀ᶠ q in 𝓝 p, H ((q,t),u) = r (l q)) (d : D) :
    fderiv ℝ H ((p,t),u) ((d,0),0) = fderiv ℝ r (l p) (l d) := by
  have ha := hH.hasFDerivAt.comp p (((hasFDerivAt_id (𝕜 := ℝ) p).prodMk
    (hasFDerivAt_const t p)).prodMk (hasFDerivAt_const u p))
  have hb := hr.hasFDerivAt.comp p (l.toContinuousLinearMap.hasFDerivAt)
  exact DFunLike.congr_fun (ha.unique (hb.congr_of_eventuallyEq he)) d

theorem factor : factorType := by
  intro D V _ _ _ _ _ _ b X M p t x h R H e z L A hh hR hH he
  let y := e x
  let s := range X.model
  have hy : y ∈ s := ⟨chartAt _ x x, rfl⟩
  have hx : e.symm y = x := extChartAt_to_inv (I := X.model) x
  let g := fun (d : D) (u : E X) => h d (e.symm u)
  let r := fun (u : E X) (w : V) => R (w,e.symm u)
  have hs (d : D) : ContMDiffAt X.model 𝓘(ℝ,V) ∞ (h d) x := by
    exact (hh.comp ((contMDiff_const (c := d)).prodMk contMDiff_id)) x
  have hg : ContDiffWithinAt ℝ ∞ (g p) s y :=
    (contMDiffAt_iff.mp (hs p)).2
  have hd (d : D) : HasFDerivWithinAt (g d)
      (show E X →L[ℝ] V from mvfderiv X.model (h d) x) s y :=
    ((hs d).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hr : ContDiffWithinAt ℝ ∞ (Function.uncurry r) (s ×ˢ univ) (y,g p y) := by
    have hf := (contMDiffAt_iff.mp hR).2
    rw [ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ] at hf
    have hf' : ContDiffWithinAt ℝ ∞ (fun q : V × E X => R (q.1,e.symm q.2))
        (univ ×ˢ s) (h p x,y) := hf
    have hp : g p y = h p x := by simp [g,hx]
    rw [hp]
    exact hf'.comp (f := fun q : E X × V => (q.2,q.1)) (y,h p x)
      (contDiff_snd.prodMk contDiff_fst).contDiffWithinAt (fun _ hq => ⟨hq.2,hq.1⟩)
  obtain ⟨hL, hnear⟩ := vertical hy hg hr
  let K := fun u => fderiv ℝ (r u) (g p u)
  have hK : K y = L := by simp only [K,r,g,hx,L]
  obtain ⟨O,ho,hz,hsm⟩ := hH
  have hc : ContDiffAt ℝ ∞ H ((p,t),y) := hsm.contDiffAt (ho.mem_nhds hz)
  have ht : Tendsto (fun u => ((p,t),u)) (𝓝[s] y) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt
  rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.prod_comm, eventually_map] at he
  refine ⟨fderivWithin ℝ K s y, ?_⟩
  intro d
  have eq : (fun u => fderiv ℝ H ((p,t),u) ((d,0),0)) =ᶠ[𝓝[s] y]
      (fun u => K u (g d u)) := by
    filter_upwards [hnear, ht.eventually (ho.eventually_mem hz), he.curry] with u hu hou heu
    let l : D →ₗ[ℝ] V := (LinearMap.proj (e.symm u)).comp h
    exact parameter ((hsm.contDiffAt (ho.mem_nhds hou)).differentiableAt (by simp)) l
      (r := r u) hu heu d
  constructor
  · have h0 := eq.eq_of_nhdsWithin hy
    change fderiv ℝ H ((p,t),y) ((d,0),0) = K y (g d y) at h0
    rw [hK, show g d y = h d x by simp [g,hx]] at h0
    exact h0
  · intro v
    have ha := (mixed hc (d,0)).hasFDerivWithinAt (s := s)
    have hb := hL.hasFDerivWithinAt.clm_apply (hd d)
    have heq := (X.model.uniqueDiffOn y hy).eq ha
      (hb.congr_of_eventuallyEq eq (eq.eq_of_nhdsWithin hy))
    change fderiv ℝ A z ((d,0),0) =
      (K y).comp (show E X →L[ℝ] V from mvfderiv X.model (h d) x) +
      (fderivWithin ℝ K s y).flip (g d y) at heq
    rw [heq, hK, show g d y = h d x by simp [g,hx]]
    exact add_comm _ _

end IndexGeometry.TOP08.MultiJetParameterJet
