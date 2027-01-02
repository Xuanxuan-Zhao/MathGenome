import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftPatching
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftDiagonalKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftSmoothKernel

noncomputable section
open Set JointExpansions.AN19 Topology
namespace IndexGeometry.GEO12.LiftPatching
open Psi LiftApproximation LiftBundleGeometry LiftLocalization
variable {M : Manifold} {D T : SmoothBundle M ℂ}

open private liftSupportSubset from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftSmoothKernel

-- Localization allows an arbitrary right cutoff. Recover support in the
-- actual left cutoff from the component formula inside the chart.
private lemma factored (C : Presentation D T) (W : BundleCalculus.Cutoffs C.atlas)
    (k : W.I) (j : C.atlas.Index) (hj : j = W.idx k)
    (η : TestSpace (patch C.atlas j)) (b : Fin D.rank) (r : Fin T.rank)
    (d : Sym M.dim) (P : Action D T) (hp : EntryAction d C W k j η b r P) :
    LiftDiagonalKernel.FactoredAction C (W.idx k) (W.outCut k) (hj ▸ η) b r d P := by
  subst j
  intro f
  refine ⟨?_,(hp f).2⟩
  intro x hx
  by_cases h : C.base x ∈ (C.atlas.chart (W.idx k)).source
  · obtain ⟨u,_,hu⟩ := (hp f).2
    apply (T.coord (C.center (W.idx k)) x).injective
    rw [map_zero]
    funext l
    have hz := image_eq_zero_of_notMem_tsupport hx
    rw [BundleCalculus.liftCut,indicator_of_mem h] at hz
    have he := hu l _ ((C.atlas.chart _).map_source h)
    have eb : C.base.symm ((C.atlas.chart (W.idx k)).symm ((C.atlas.chart (W.idx k)) (C.base x))) = x := by
      rw [(C.atlas.chart (W.idx k)).left_inv h,C.base.symm_apply_apply]
    simp only [hz,zero_mul,ite_self,Pi.zero_apply] at he ⊢
    exact (congrArg (fun y => T.coord (C.center (W.idx k)) y ((P f).val y) l) eb).symm.trans he
  exact (hp f).1 x (fun hh => h (liftSupportSubset _ _ hh))

private lemma entryPrincipal (hM : Closed M) (R : Piece D T) (hj : R.j = R.W.idx R.k)
    {d b : Sym M.dim} (hd : PrincipalHomogeneous univ 1 d b)
    {P : Action D T} (hp : R.Realizes d P) {σ : Symbol D T}
    (he : EntrySymbol R b σ) : PrincipalSymbol 1 P σ := by
  obtain ⟨τ,⟨C,K,a,ha,hc,hl,hr⟩,ht⟩ := LiftDiagonalKernel.factoredPrincipal hM hd
    _ _ _ _ _ _ _ (factored _ _ _ _ hj _ _ _ _ _ hp)
  refine ⟨C,K,a,ha,hc,hl,?_⟩
  intro i x hx ξ hn v
  have eq : σ x ξ = τ x ξ := by
    by_cases h : R.C.base x ∈ (R.C.atlas.chart (R.W.idx R.k)).source
    · ext w
      apply (T.coord (R.C.center (R.W.idx R.k)) x).injective
      funext l
      rw [he.2 x h ξ w l,(ht x ξ hn).2 h w l]
      have hη (z : E M.dim) : (show TestSpace (patch R.C.atlas (R.W.idx R.k)) from hj ▸ R.η) z =
          R.η z := by
        clear ht
        generalize R.η = η
        generalize R.j = j at hj η
        subst j
        rfl
      simp only [hη]
      split <;> ring
    rw [he.1 x h ξ,(ht x ξ hn).1 (fun hh => h (liftSupportSubset _ _ hh))]
  rw [eq,hr i x hx ξ hn v]

private lemma termPrincipal (ho : LiftApproximation.Spec.liftOrder)
    (hl : LiftApproximation.Spec.principalLimit) (r : Term D T)
    (ε : ℝ) (hε : ε ∈ Ioo (0:ℝ) 1) (Q : Action r.B r.R)
    (hq : r.piece.Realizes (r.piece.cut ε) Q) :
    PrincipalSymbol 1 (r.change.act Q) (r.change.sym (r.cut ε)) := by
  apply r.compatible.1
  rcases r.leading with ⟨ha,_,hc⟩ | ⟨hj,b,hb,_,ht⟩
  · rw [hc]
    exact (LiftSmoothKernel.retainedSmoothing ho r.closed r.piece ha ε hε.1 hq).1.2.2
  obtain ⟨_,_,h⟩ := (hl r.piece.axes.toAxes hb ∅ isCompact_empty).2
  exact entryPrincipal r.closed r.piece hj (h ε hε.1).1 hq (ht ε hε)

private lemma opened (a : M) : IsOpen (operatorPatch D T a) :=
  ((isOpen_extChartAt_source _).inter (D.opened a)).inter (T.opened a)

variable {σ : Symbol D T} {τ : ℝ → Symbol D T}

private lemma limitContinuous (hM : Closed M) (hf : LiftApproximation.Spec.frameLimit)
    (h : FrameExpression σ τ) : ContinuousSymbol σ := by
  have := hM.1
  intro a j p hp
  obtain ⟨K,hK,hp',hs⟩ := exists_compact_subset ((opened a).prod isOpen_univ) hp
  obtain ⟨n,L,he,_⟩ := h a K hK hs
  have hc : ContinuousOn (sample a σ) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hf L).1.congr (fun x => (he x).symm)
  exact ((continuous_apply j).continuousAt.comp (hc.continuousAt
    (mem_interior_iff_mem_nhds.mp hp'))).continuousWithinAt

-- Bound the reciprocal norm on the coordinate unit sphere, which may be empty.
private lemma dualBound (g : CotNorm M) (a : M) (S : Set M) (hs : IsCompact S)
    (ha : S ⊆ chartDomain a) :
    ∃ B : ℝ, ∀ x ∈ S, ∀ z, g.size x (dualCoord a x z) = 1 → ‖z‖ ≤ B := by
  let K := S ×ˢ Metric.sphere (0 : Fin M.dim → ℝ) 1
  let f := fun p : M × (Fin M.dim → ℝ) => g.size p.1 (dualCoord a p.1 p.2)
  have hk : IsCompact K := hs.prod (isCompact_sphere _ _)
  have hc : ContinuousOn f K := (g.cont a).mono (prod_mono ha (subset_univ _))
  have hn (p) (hp : p ∈ K) : f p ≠ 0 := by
    apply (g.pos _ _ ?_).ne'
    unfold dualCoord
    rw [map_ne_zero_iff _ ((chartBasis a p.1).constr ℝ).injective]
    exact norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hp.2).symm ▸ zero_lt_one)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (hc.inv₀ hn)
  refine ⟨B,?_⟩
  intro x hx z hz
  have nz : z ≠ 0 := by
    rintro rfl
    simp [dualCoord,g.zero] at hz
  have h := hB (x,‖z‖⁻¹ • z) ⟨hx,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm nz)⟩
  change ‖(g.size x (dualCoord a x (‖z‖⁻¹ • z)))⁻¹‖ ≤ B at h
  unfold dualCoord at h hz
  simpa [map_smul,g.scale,hz] using h

private lemma localBound (hf : LiftApproximation.Spec.frameLimit) (h : FrameExpression σ τ)
    (g : CotNorm M) (a : M) (S : Set M) (hs : IsCompact S) (ha : S ⊆ operatorPatch D T a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioo (0:ℝ) 1, ∀ x ∈ S, ∀ ξ, g.size x ξ = 1 → ∀ w,
      ‖T.coord a x ((τ ε - σ) x ξ w)‖ ≤ C * ε * ‖D.coord a x w‖ := by
  obtain ⟨B,hB⟩ := dualBound g a S hs (fun x hx => (ha hx).1.1)
  let K : Set (Samples D) := S ×ˢ Metric.closedBall 0 B ×ˢ Metric.sphere 0 1
  obtain ⟨n,L,he,ht⟩ := h a K
    (hs.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)))
    (prod_mono ha (subset_univ _))
  obtain ⟨C,hC,hh⟩ := (hf L).2
  refine ⟨C,hC,?_⟩
  intro ε hε x hx ξ hξ w
  by_cases hw : w = 0
  · simp [hw]
  let z := ((chartBasis a x).constr ℝ).symm ξ
  have ez : dualCoord a x z = ξ := LinearEquiv.apply_symm_apply _ _
  let v := D.coord a x w
  have hv : v ≠ 0 := (map_ne_zero_iff _ (D.coord a x).injective).mpr hw
  let p : K := ⟨(x,z,(‖v‖⁻¹ : ℂ) • v),hx,(by rw [Metric.mem_closedBall,dist_zero_right]; exact (hB x hx z (by rwa [ez]))),mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩
  have e := hh ε hε.1 p
  rw [← he p,← ht ε hε p] at e
  change ‖T.coord a x (τ ε x (dualCoord a x z) ((D.coord a x).symm ((‖v‖⁻¹ : ℂ) • v))) -
    T.coord a x (σ x (dualCoord a x z) ((D.coord a x).symm ((‖v‖⁻¹ : ℂ) • v)))‖ ≤ _ at e
  rw [ez,map_smul,show (D.coord a x).symm v = w from LinearEquiv.symm_apply_apply _ _,
    map_smul,map_smul,map_smul,map_smul,← smul_sub,norm_smul] at e
  simp only [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm] at e
  rw [Pi.sub_apply,Pi.sub_apply,LinearMap.sub_apply,map_sub,mul_comm (C * ε)]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hv)).mp e

private lemma globalBound (hM : Closed M) (hf : LiftApproximation.Spec.frameLimit)
    (h : FrameExpression σ τ) (g : CotNorm M) (u : BundleNorm D) (v : BundleNorm T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioo (0:ℝ) 1, CosphereBound g u v (τ ε - σ) (C * ε) := by
  have := hM.1
  obtain ⟨J⟩ := Results.refinement hM (operatorPatch D T) opened
    (fun x _ => mem_iUnion.mpr ⟨x,⟨mem_extChartAt_source _,D.covers x⟩,T.covers x⟩)
  obtain ⟨A,hA,hh⟩ := Results.comparison hM J g u v
  choose C hc using fun i => localBound hf h g (J.idx i) (tsupport (J.cut i))
    (isClosed_tsupport _).isCompact (J.sub i)
  obtain ⟨B,hB⟩ := (finite_range C).bddAbove
  refine ⟨A * max B 0, mul_nonneg hA.le (le_max_right _ _),?_⟩
  intro ε hε
  rw [mul_assoc]
  apply (hh _ _ (mul_nonneg (le_max_right _ _) hε.1.le)).1
  intro i x hx ξ hξ w
  exact ((hc i).2 ε hε x hx ξ hξ w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((hB (mem_range_self i)).trans (le_max_left _ _)) hε.1.le)
    (norm_nonneg _))

-- Apply partialActions to a singleton before choosing any Sobolev model.
private structure CutPair (r : Term D T) where
  P : Action r.B r.R
  Q : ℝ → Action r.B r.R
  before : r.piece.Realizes r.piece.uncut P
  after : ∀ ε ∈ Ioo (0:ℝ) 1, r.piece.Realizes (r.piece.cut ε) (Q ε)
  bound : ∀ {d : PositiveDensity r.N} (ν : Sobolev.DensityMeasure d)
    {I : Sobolev.Partition r.B univ} {O : Sobolev.Partition r.R univ} {s : ℝ}
    (X : Sobolev.Scale.Model d I s) (Y : Sobolev.Scale.Model d O (s-1)),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Ioo (0:ℝ) 1,
      ∃ L, ExtendsAction ν X Y (P - Q ε) L ∧ ‖L‖ ≤ B * ε

private lemma cutPairExists (hp : LiftApproximation.Spec.partialActions) (r : Term D T) :
    Nonempty (CutPair r) := by
  obtain ⟨P,Q,hp',hq,_,hb⟩ := hp r.closed (fun _ : Fin 1 => r.piece)
  refine ⟨P 0,Q 0,hp' 0,hq 0,?_⟩
  intro d ν I O s X Y
  simpa only [Fin.sum_univ_one] using hb ν X Y

section
variable {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s : ℝ}
    (X : Sobolev.Scale.Model d I s) (Y : Sobolev.Scale.Model d O (s-1))

private lemma transportedBound (r : Term D T) (p : CutPair r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioo (0:ℝ) 1,
      ∃ L, ExtendsAction ν X Y (r.change.act p.P - r.change.act (p.Q ε)) L ∧
        ‖L‖ ≤ C * ε := by
  obtain ⟨γ,μ,J,K,U,V,F,H,hF,hH⟩ := r.compatible.2.2 ν X Y
  obtain ⟨B,hB,h⟩ := p.bound μ U V
  refine ⟨‖H‖ * (B * ‖F‖), by positivity,?_⟩
  intro ε hε
  obtain ⟨L,hl,hb⟩ := h ε hε
  refine ⟨H.comp (L.comp F),?_,?_⟩
  · intro f x hx
    have he := hH _ _ (hl _ _ (hF f x hx))
    simpa only [Transport.act,LinearMap.comp_apply,LinearMap.sub_apply,map_sub,
      ContinuousLinearMap.comp_apply] using he
  calc
    _ ≤ _ := H.opNorm_comp_le _
    _ ≤ ‖H‖ * (B * ε * ‖F‖) := mul_le_mul_of_nonneg_left
      ((L.opNorm_comp_le F).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

private lemma transportedCompact (pc : LiftApproximation.Spec.partialCompact)
    (r : Term D T) (p : CutPair r) (hr : JointExpansions.AN19.Smoothing univ r.piece.a) :
    ∃ L, ExtendsAction ν X Y (r.change.act p.P) L ∧ IsCompactOperator L := by
  obtain ⟨γ,μ,J,K,U,V,F,H,hF,hH⟩ := r.compatible.2.2 ν X Y
  obtain ⟨L,hl,hc⟩ := pc r.closed r.piece (hr 0) p.before μ
    (s := s) (t := s-1) (by linarith) U V
  exact ⟨H.comp (L.comp F),fun f x hx => hH _ _ (hl _ _ (hF f x hx)),
    (hc.comp_clm F).clm_comp H⟩

private lemma sumExtends (hM : Closed M) {n : ℕ} (A : Fin n → Action D T)
    (L : Fin n → X.V →L[ℂ] Y.V) (hl : ∀ i, ExtendsAction ν X Y (A i) (L i)) :
    ExtendsAction ν X Y (∑ i, A i) (∑ i, L i) := by
  obtain ⟨g,_,eg⟩ := Quantize.smoothMap hM ν Y
  intro f x hx
  rw [eg,LinearMap.sum_apply,map_sum,sum_apply]
  exact Finset.sum_congr rfl fun i _ => (eg _ _).mp (hl i f x hx)
end

/-- Patch either axis of a localized lift, including the rapid remainder case. -/
theorem patchExpansion : Spec.patchExpansion := by
  intro pa pc ho hl hf M hM D T P σ rapid h
  obtain ⟨n,r,hr,hp,_,he⟩ := h
  let p := fun i => Classical.choice (cutPairExists pa (r i))
  rw [hp (fun i => (p i).P) (fun i => (p i).before)]
  constructor
  · refine ⟨fun ε => ∑ i, (r i).change.act ((p i).Q ε),
      fun ε => ∑ i, (r i).change.sym ((r i).cut ε),
      limitContinuous hM hf he,?_,globalBound hM hf he,?_⟩
    · intro ε hε
      apply LiftDiagonalKernel.finitePrincipal hM
      exact fun i => Or.inl (termPrincipal ho hl (r i) ε hε _ ((p i).after ε hε))
    intro d ν I O s X Y
    choose C hc hb using fun i => transportedBound ν X Y (r i) (p i)
    refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hc i),?_⟩
    intro ε hε
    choose L hl' hL using fun i => hb i ε hε
    refine ⟨∑ i, L i,?_,?_⟩
    · have eq : (∑ i, ((r i).change.act (p i).P - (r i).change.act ((p i).Q ε))) =
          (∑ i, (r i).change.act (p i).P) - ∑ i, (r i).change.act ((p i).Q ε) :=
        Finset.sum_sub_distrib (fun i => (r i).change.act (p i).P)
          (fun i => (r i).change.act ((p i).Q ε))
      have hsum := sumExtends ν X Y hM _ L hl'
      rw [eq] at hsum
      exact hsum
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hL i))
  intro hrapid d ν I O s X Y
  choose L hl' hc using fun i => transportedCompact ν X Y pc (r i) (p i) (hr hrapid i)
  exact ⟨∑ i, L i,sumExtends ν X Y hM _ L hl',
    (compactOperator (RingHom.id ℂ) X.V Y.V).sum_mem (f := L) (fun i _ => hc i)⟩

end IndexGeometry.GEO12.LiftPatching
