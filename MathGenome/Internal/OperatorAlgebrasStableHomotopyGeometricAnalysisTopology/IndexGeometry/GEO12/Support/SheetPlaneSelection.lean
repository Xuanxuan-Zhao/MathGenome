import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SheetFrameCompactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SheetTransversality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SheetPlaneSelection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
open Filter Metric Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Support
open Geometry GraphPeak SheetFrames SheetPlaneSelection

set_option maxHeartbeats 1000000

private lemma approaching (P : ℕ → Space → Prop)
    (h : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∃ y ∈ ball (0 : Space) r, P n y) :
    ∃ (σ : ℕ → ℕ) (y : ℕ → Space), StrictMono σ ∧ Tendsto y atTop (𝓝 0) ∧
      ∀ n, P (σ n) (y n) := by
  obtain ⟨r,_,hr,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u hu y hy hp using fun k => frequently_atTop.mp (h _ (hr k)).frequently k
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_id_le hu
  refine ⟨u ∘ φ,y ∘ φ,hm,Tendsto.comp ?_ hφ.tendsto_atTop,fun n => hp (φ n)⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  exact (mem_ball.mp (hy n)).trans hn

private lemma slopes {b : ℕ → G} {L B : G} (hb : FrameLimit b B)
    (flat : ∀ w : Plane, (L.symm (B (w,0))).2 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ m : Plane →L[ℝ] ℝ, ‖m‖ < ε ∧
      ∀ w : Plane, (L.symm (b n (w,0))).2 = m (L.symm (b n (w,0))).1 := by
  let T := Space →L[ℝ] Space
  let W (a : T) := L.symm.toContinuousLinearMap.comp
    (a.comp (ContinuousLinearMap.inl ℝ Plane ℝ))
  let H (a : T) := (ContinuousLinearMap.fst ℝ Plane ℝ).comp (W a)
  let V (a : T) := (ContinuousLinearMap.snd ℝ Plane ℝ).comp (W a)
  let A : T := B.toContinuousLinearMap
  have hi : Function.Injective (H A).toLinearMap := by
    intro u v huv
    have eq : L.symm (B (u,0)) = L.symm (B (v,0)) :=
      Prod.ext huv ((flat u).trans (flat v).symm)
    exact congrArg Prod.fst (B.injective (L.symm.injective eq))
  have inv : (H A).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, rfl⟩
  have cw : Continuous W := continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have ch : Continuous H := continuous_const.clm_comp cw
  have cv : Continuous V := continuous_const.clm_comp cw
  have ci : ContinuousAt (fun a => (H a).inverse) A :=
    (inv.contDiffAt_map_inverse (n := 1)).continuousAt.comp ch.continuousAt
  let slope (a : T) := (V a).comp (H a).inverse
  have cs : ContinuousAt slope A := cv.continuousAt.clm_comp ci
  have vz : V A = 0 := ContinuousLinearMap.ext flat
  have small : ‖slope A‖ < ε := by simp [slope,vz,hε]
  filter_upwards [(ch.continuousAt.tendsto.comp hb.1).eventually inv.eventually_nhds,
    (cs.norm.tendsto.comp hb.1).eventually (gt_mem_nhds small)] with n hn hs
  let a := (b n).toContinuousLinearMap
  refine ⟨slope a,hs,fun w => ?_⟩
  change V a w = V a ((H a).inverse (H a w))
  rw [show (H a).inverse (H a w) = w from hn.inverse_apply_eq.mpr rfl]

variable {N : Manifold} {h : RiemannianMetric N} {x : N}
  {e : OpenPartialHomeomorph Space N} {R : ℝ}

private lemma rotatedD (c : Centered h x e R) (L : G) (t : Sheet h) (p : t.S)
    {y : Space} (hy : y ∈ ball 0 R) (he : e y = t.f p) (v : Tangent t.S p) :
    D t (affine e 0 L) p v = L.symm (D t e p v) := by
  have hb := (c.2.2.2.2.1.contMDiffAt
    ((e.isOpen_image_of_subset_source isOpen_ball c.2.2.1).mem_nhds
      (show t.f p ∈ e '' ball 0 R from ⟨y,hy,he⟩))).mdifferentiableAt (by simp)
  have hf := (t.embedded.1.1 p).mdifferentiableAt (by simp)
  have eq := mfderiv_comp_apply p
    (L.symm.toContinuousLinearMap.hasFDerivAt (x := (e.symm ∘ t.f) p)).differentiableAt.mdifferentiableAt
    (hb.comp p hf) v
  rw [mfderiv_eq_fderiv,L.symm.toContinuousLinearMap.hasFDerivAt.fderiv] at eq
  have rot : (affine e 0 L).symm ∘ t.f = L.symm ∘ (e.symm ∘ t.f) := by
    funext z
    change L.symm (-0 + e.symm (t.f z)) = L.symm (e.symm (t.f z))
    rw [neg_zero, zero_add]
  unfold D
  rw [rot]
  exact eq

private def Good (e : OpenPartialHomeomorph Space N) (t : Sheet h) (ε : ℝ) (p : t.S) :=
  ∃ m : Plane →L[ℝ] ℝ, ‖m‖ < ε ∧ ∀ v, (D t e p v).2 = m (D t e p v).1

private lemma good_of_adapted (change : SheetFrames.changeD)
    (c : Centered h x e R) {L B : G} {t : Sheet h} {p : t.S}
    {y : Space} (hy : y ∈ ball 0 R) (ha : Adapted e y t p B)
    {ε : ℝ} (hm : ∃ m : Plane →L[ℝ] ℝ, ‖m‖ < ε ∧
      ∀ w : Plane, (L.symm (B (w,0))).2 = m (L.symm (B (w,0))).1) :
    Good (affine e 0 L) t ε p := by
  obtain ⟨m,hsmall,hgraph⟩ := hm
  refine ⟨m,hsmall,fun v => ?_⟩
  have hz := ha.2.2 v
  rw [change N h x e R c y hy t p ha.1 B v] at hz
  have eq : B ((B.symm (D t e p v)).1,0) = D t e p v := by
    rw [← hz, Prod.mk.eta, B.apply_symm_apply]
  rw [rotatedD c L t p hy ha.1]
  simpa only [eq] using hgraph (B.symm (D t e p v)).1

private def Window (e : OpenPartialHomeomorph Space N) (s : ℕ → Sheet h) :=
  ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∃ᶠ n in atTop,
    ∀ y ∈ ball (0 : Space) r, ∀ p : (s n).S, e y = (s n).f p → Good e (s n) ε p

-- Failure forces points at all scales, even along a prescribed subsequence.
private lemma bad_points {s : ℕ → Sheet h} (fail : ¬ Window e s)
    {σ : ℕ → ℕ} (hs : StrictMono σ) {U : Set Space} (hu : U ∈ 𝓝 (0 : Space)) :
    ∃ ε > 0, ∃ (τ : ℕ → ℕ) (y : ℕ → Space) (p : ∀ n, (s (σ (τ n))).S),
      StrictMono τ ∧ Tendsto y atTop (𝓝 0) ∧
      ∀ n, y n ∈ U ∧ e (y n) = (s (σ (τ n))).f (p n) ∧
        ¬ Good e (s (σ (τ n))) ε (p n) := by
  unfold Window at fail
  simp only [not_forall, not_exists, not_and, not_frequently] at fail
  obtain ⟨ε,hε,hbad⟩ := fail
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hu
  let P := fun n y => y ∈ U ∧ ∃ p : (s (σ n)).S,
    e y = (s (σ n)).f p ∧ ¬ Good e (s (σ n)) ε p
  have occ : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∃ y ∈ ball (0 : Space) r, P n y := by
    intro r hr
    filter_upwards [hs.tendsto_atTop.eventually (hbad (min r d) (lt_min hr hd))] with n hn
    obtain ⟨y,hy,p,he,hp⟩ := hn
    exact ⟨y,ball_subset_ball (min_le_left _ _) hy,
      hsub (ball_subset_ball (min_le_right _ _) hy), p, he, hp⟩
  obtain ⟨τ,y,ht,hy,hp⟩ := approaching P occ
  choose p he using fun n => (hp n).2
  exact ⟨ε,hε,τ,y,p,ht,hy,fun n => ⟨(hp n).1,he n⟩⟩

private theorem selection_aux (center : SheetFrames.centeredExists)
    (frames : SheetFrames.framesExist) (rotateChart : SheetFrames.rotate)
    (change : SheetFrames.changeD) (transv : SheetTransversality.transversality) :
    selection := by
  intro N dim closedN h s x supply
  obtain ⟨e,R,c⟩ := center N dim closedN h x
  by_cases ok : Window e s
  · exact ⟨e,R,c,ok⟩
  obtain ⟨_,_,σ,y,p,hs,hy,hp⟩ := bad_points ok (strictMono_id : StrictMono (id : ℕ → ℕ))
    (ball_mem_nhds (0 : Space) c.1)
  obtain ⟨φ,a,L,hφ,ha,al,ol⟩ := frames N dim closedN h x e R c
    (s ∘ σ) y p hy (fun n => (hp n).2.1) (fun n => (hp n).1)
  obtain ⟨r,cr⟩ := rotateChart N h x e R c L ol
  refine ⟨affine e 0 L,r,cr,?_⟩
  change Window (affine e 0 L) s
  by_contra fail
  have hu : L ⁻¹' ball (0 : Space) R ∈ 𝓝 (0 : Space) :=
    L.continuous.continuousAt (isOpen_ball.mem_nhds
      (show L 0 ∈ ball 0 R by rw [map_zero]; exact mem_ball_self c.1))
  obtain ⟨ε,hε,τ,z,q,ht,hz,hq⟩ := bad_points fail (hs.comp hφ) hu
  let ρ := (σ ∘ φ) ∘ τ
  have hLz : Tendsto (L ∘ z) atTop (𝓝 0) := by
    simpa only [map_zero] using (L.continuous.tendsto 0).comp hz
  have he (n) : e (L (z n)) = (s (ρ n)).f (q n) := by
    have eq := (hq n).2.1
    change e (0 + L (z n)) = _ at eq
    rwa [zero_add] at eq
  obtain ⟨ψ,b,B,hψ,hb,bl,ob⟩ := frames N dim closedN h x e R c
    (s ∘ ρ) (L ∘ z) q hLz he (fun n => (hq n).1)
  let κ := τ ∘ ψ
  have hk := ht.comp hψ
  have hi := ((hs.comp hφ).comp ht).comp hψ
  have hy' := hy.comp (hφ.comp hk).tendsto_atTop
  have hz' := hLz.comp hψ.tendsto_atTop
  have al' : FrameLimit (a ∘ κ) L :=
    ⟨al.1.comp hk.tendsto_atTop, al.2.comp hk.tendsto_atTop⟩
  obtain ⟨d,hd,C,hC⟩ := supply e R c (ρ ∘ ψ) hi _ hy'
    (fun n => p (φ (κ n))) _ L al' ol
    (Eventually.of_forall fun n => ⟨(hp _).1,ha (κ n)⟩)
  obtain ⟨d',hd',C',hC'⟩ := supply e R c (ρ ∘ ψ) hi _ hz'
    (fun n => q (ψ n)) _ B bl ob
    (Eventually.of_forall fun n => ⟨(hq _).1,hb n⟩)
  have flat := transv e (s ∘ (ρ ∘ ψ)) _ _ (a ∘ κ) b L B d d' C C'
    hd hd' hy' hz' al'.1 al'.2 bl.1 bl.2 hC hC'
  obtain ⟨n,hm⟩ := (slopes bl flat hε).exists
  exact (hq (ψ n)).2.2 (good_of_adapted change c (hq (ψ n)).1 (hb n) hm)

theorem sheetPlaneSelection : SheetPlaneSelection.selection :=
  selection_aux centeredExists framesExist rotateCentered changeD sheetTransversality

end IndexGeometry.GEO12.Support
