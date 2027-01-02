import Mathlib.Analysis.Calculus.Deriv.Prod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanVariation
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow Filter Set
namespace IndexGeometry.GEO12.MeanVariation

theorem reversal : Specs.IndexGeometry.GEO12.MeanVariation.reversal := by
  intro M m f x n hn
  refine ⟨⟨by rw [norm_neg, hn.1], fun v => by rw [inner_neg_right, hn.2, neg_zero]⟩, ?_, ?_⟩
  · simp only [scalarMean, flowSecondForm, inner_neg_right, mul_neg, Finset.sum_neg_distrib]
  · intros; exact inner_neg_right _ _

variable {I : Set ℝ} {t : ℝ}
private lemma intNE (h : I.OrdConnected) (h' : I.Nontrivial) : (interior I).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := h'.exists_lt
  exact (nonempty_Ioo.mpr hab).mono (interior_maximal (Ioo_subset_Icc_self.trans
    (h.out ha hb)) isOpen_Ioo)

section Mixed
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {p : E}
local notation "S" => Set.prod I (Set.univ : Set E)
private def D (J : Set ℝ) (f : ℝ × E → B) (v : ℝ × E) (q : ℝ × E) :=
  fderivWithin ℝ f (Set.prod J Set.univ) q v

private lemma spatial {f : ℝ × E → B} (ht : t ∈ I)
    (h : DifferentiableWithinAt ℝ f S (t,p)) (v : E) :
    fderiv ℝ (fun z => f (t,z)) p v = D I f (0,v) (t,p) := by
  have a := h.hasFDerivWithinAt.comp_hasFDerivAt p
    ((hasFDerivAt_const (𝕜 := ℝ) t p).prodMk (hasFDerivAt_id p))
    (Eventually.of_forall fun _ => ⟨ht, trivial⟩)
  exact congrArg (fun L : E →L[ℝ] B => L v) a.fderiv

private lemma temporal {f : ℝ × E → B}
    (h : DifferentiableWithinAt ℝ f S (t,p)) :
    HasDerivWithinAt (fun s => f (s,p)) (D I f (1,0) (t,p)) I t :=
  h.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s,p)) t
    (HasDerivWithinAt.prodMk (hasDerivWithinAt_id t I) (hasDerivWithinAt_const t I p))
    (fun _ hs => ⟨hs, trivial⟩)

private lemma dsmooth {f : ℝ × E → B} {k : ℕ} (ht : t ∈ I)
    (hu : UniqueDiffOn ℝ S) (h : ContDiffWithinAt ℝ (↑k + 1) f S (t,p)) (v : ℝ × E) :
    ContDiffWithinAt ℝ k (D I f v) S (t,p) :=
  (h.fderivWithin_right hu le_rfl ⟨ht,trivial⟩).clm_apply contDiffWithinAt_const

private lemma commute {f : ℝ × E → B} (ht : t ∈ I)
    (hu : UniqueDiffOn ℝ S) (hc : (t,p) ∈ closure (interior S))
    (h : ContDiffWithinAt ℝ 2 f S (t,p)) (v w : ℝ × E) :
    D I (D I f v) w (t,p) = D I (D I f w) v (t,p) := by
  have hs := h.isSymmSndFDerivWithinAt (by simp) hu hc ⟨ht,trivial⟩
  have hd := (h.fderivWithin_right (m := 1) hu (by norm_num) ⟨ht,trivial⟩).differentiableWithinAt (by simp)
  have aux (u z : ℝ × E) : D I (D I f u) z (t,p) =
      fderivWithin ℝ (fderivWithin ℝ f S) S (t,p) z u := by
    have a := hd.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const (𝕜 := ℝ) u _ _)
    unfold D
    rw [a.fderivWithin (hu _ ⟨ht,trivial⟩)]
    simp
  rw [aux, aux, hs w v]

private lemma slice {f : ℝ × E → B} {k : ℕ∞ω} (ht : t ∈ I)
    (h : ContDiffWithinAt ℝ k f S (t,p)) : ContDiffAt ℝ k (fun z => f (t,z)) p :=
  contDiffWithinAt_univ.mp (h.comp p (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
    (fun _ _ => ⟨ht,trivial⟩))

private lemma second {f : ℝ × E → B} (ht : t ∈ I)
    (hu : UniqueDiffOn ℝ S) (h : ContDiffWithinAt ℝ 2 f S (t,p)) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => f (t,z))) p v w =
      D I (D I f (0,w)) (0,v) (t,p) := by
  have a := ((slice ht h).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have b := a.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w p)
  have c : (fun z => fderiv ℝ (fun y => f (t,y)) z w) =ᶠ[𝓝 p]
      (fun z => D I f (0,w) (t,z)) := by
    have htend : Tendsto (fun z => (t,z)) (𝓝 p) (𝓝[insert (t,p) S] (t,p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
        Eventually.of_forall fun _ => Or.inr ⟨ht,trivial⟩⟩
    filter_upwards [htend.eventually (h.eventually (by simp))] with z hz
    exact spatial ht (hz.differentiableWithinAt (by norm_num)) w
  rw [← spatial ht ((dsmooth (k := 1) ht hu h (0,w)).differentiableWithinAt (by simp)),
    ← c.fderiv_eq, b.fderiv]
  simp

private lemma mixed {f : ℝ × E → B} (ho : I.OrdConnected) (hi : I.Nontrivial)
    (ht : t ∈ I) (h : ContDiffWithinAt ℝ 3 f S (t,p)) (V : E → B)
    (hv : ∀ z, HasDerivWithinAt (fun s => f (s,z)) (V z) I t) :
    ContDiffAt ℝ 2 V p ∧
    (∀ v, HasDerivWithinAt (fun s => fderiv ℝ (fun z => f (s,z)) p v)
      (fderiv ℝ V p v) I t) ∧
    (∀ v w, HasDerivWithinAt (fun s => fderiv ℝ (fderiv ℝ (fun z => f (s,z))) p v w)
      (fderiv ℝ (fderiv ℝ V) p v w) I t) := by
  have hi' := intNE ho hi
  have ui := uniqueDiffOn_convex ho.convex hi'
  have hu : UniqueDiffOn ℝ S := ui.prod uniqueDiffOn_univ
  have hc (q : ℝ × E) (hq : q ∈ S) : q ∈ closure (interior S) := by
    rw [Convex.closure_interior_eq_closure_of_nonempty_interior
      ((show Convex ℝ I from ho.convex).prod convex_univ) (by
        erw [interior_prod_eq, interior_univ]; exact hi'.prod univ_nonempty)]
    exact subset_closure hq
  have hp : (t,p) ∈ S := ⟨ht,trivial⟩
  have he : ∀ᶠ q in 𝓝[S] (t,p), ContDiffWithinAt ℝ 3 f S q := by
    simpa only [insert_eq_of_mem hp] using h.eventually (by simp)
  have hz : Tendsto (fun z => (t,z)) (𝓝 p) (𝓝[S] (t,p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨ht,trivial⟩⟩
  have hs : Tendsto (fun s => (s,p)) (𝓝[I] t) (𝓝[S] (t,p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun _ hq => ⟨hq,trivial⟩⟩
  let T : ℝ × E := (1,0)
  have ev : V =ᶠ[𝓝 p] fun z => D I f T (t,z) := by
    filter_upwards [hz.eventually he] with z hz'
    exact ((hv z).derivWithin (ui _ ht)).symm.trans
      ((temporal (f := f) (p := z) (hz'.differentiableWithinAt (by simp))).derivWithin (ui _ ht))
  have hd (v) : ContDiffWithinAt ℝ 2 (D I f v) S (t,p) := dsmooth (k := 2) ht hu h v
  have h2 := h.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  refine ⟨(slice ht (hd T)).congr_of_eventuallyEq ev, fun v => ?_, fun v w => ?_⟩
  · rw [ev.fderiv_eq, spatial ht ((hd T).differentiableWithinAt (by simp)),
      commute ht hu (hc _ hp) h2]
    apply (temporal ((hd (0,v)).differentiableWithinAt (by simp))).congr_of_eventuallyEq
    · filter_upwards [hs.eventually he, eventually_mem_nhdsWithin] with s hq hI
      exact spatial hI (hq.differentiableWithinAt (by simp)) v
    · exact spatial ht (h.differentiableWithinAt (by simp)) v
  · have eq : D I (D I f T) (0,w) =ᶠ[𝓝[S] (t,p)] D I (D I f (0,w)) T := by
      filter_upwards [he, eventually_mem_nhdsWithin] with q hq hI
      exact commute hI.1 hu (hc q hI) (hq.of_le (by norm_num)) T (0,w)
    rw [ev.fderiv.fderiv_eq, second ht hu (hd T)]
    unfold D at eq ⊢
    rw [eq.fderivWithin_eq_of_mem hp]
    have cc := commute ht hu (hc _ hp) (hd (0,w)) T (0,v)
    unfold D at cc
    rw [cc]
    apply (temporal ((dsmooth (k := 1) ht hu (hd (0,w)) (0,v)).differentiableWithinAt
      (by simp))).congr_of_eventuallyEq
    · filter_upwards [hs.eventually he, eventually_mem_nhdsWithin] with s hq hI
      exact second hI hu (hq.of_le (by norm_num)) v w
    · exact second ht hu h2 v w
end Mixed

variable {M : Manifold} {m : ℕ} {F : ℝ → M → Ambient m}
private abbrev chart (x : M) := extChartAt M.model x
private abbrev pt (x : M) := chart x x
private abbrev rep (f : M → Ambient m) (x : M) := f ∘ (chart x).symm

private lemma invSmooth (hb : M.model.boundary M = ∅) (x : M) :
    ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ (chart x).symm (pt x) := by
  let _ := ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
  exact (contMDiffWithinAt_extChartAt_symm_range_self x).contMDiffAt
    (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)

private lemma smoothRep (h : smoothMCF I F) (ht : t ∈ I) (x : M) :
    ContDiffWithinAt ℝ 3 (fun q : ℝ × Model M => rep (F q.1) x q.2)
      (Set.prod I univ) (t,pt x) := by
  have hi := invSmooth (h.2.2.2 t ht).1.2.1 x
  have a : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Model M)) (𝓘(ℝ,ℝ).prod M.model) ∞
      (fun q : ℝ × Model M => (q.1,(chart x).symm q.2)) (t,pt x) :=
    contMDiffAt_fst.prodMk (hi.comp (f := Prod.snd) (t,pt x) contMDiffAt_snd)
  have b := (h.2.2.1 (t,(chart x).symm (pt x)) ⟨ht,trivial⟩).comp
    (t,pt x) (a.contMDiffWithinAt (s := Set.prod I univ)) (by intro q hq; exact And.intro hq.1 (mem_univ _))
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact b.of_le (show (3 : ℕ∞ω) ≤ ∞ by simp)

private lemma inChart {x y : M} {f : M → Ambient m} {g : Model M → Ambient m}
    (hy : y ∈ (chart x).source) (he : f =ᶠ[𝓝 y] g ∘ chart x)
    (hg : DifferentiableAt ℝ g (chart x y)) (v : Tangent M y) :
    differential f y v = fderiv ℝ g (chart x y) (components x y v) := by
  have ha : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (chart x) y :=
    contMDiffAt_extChartAt' (by simpa [chart] using hy)
  unfold differential
  rw [he.mfderiv_eq, mfderiv_comp _ (mdifferentiableAt_iff_differentiableAt.mpr hg)
    (ha.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

private lemma firstRep {x y : M} {f : M → Ambient m}
    (hy : y ∈ (chart x).source) (hg : DifferentiableAt ℝ (rep f x) (chart x y))
    (v : Tangent M y) :
    differential f y v = fderiv ℝ (rep f x) (chart x y) (components x y v) := by
  refine inChart hy ?_ hg v
  filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
  exact congrArg f ((chart x).left_inv hz).symm

private lemma formRep {x : M} {f : M → Ambient m}
    (hg : ContDiffAt ℝ 2 (rep f x) (pt x)) (n : Ambient m) (v w : Tangent M x) :
    flowSecondForm f x n v w =
    ⟪fderiv ℝ (fderiv ℝ (rep f x)) (pt x) (components x x v) (components x x w),n⟫_ℝ := by
  let g := fun z => fderiv ℝ (rep f x) z (components x x w)
  have a := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have b := a.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (components x x w) (pt x))
  have he : (fun y => differential f y (extend x w y)) =ᶠ[𝓝 x] g ∘ chart x := by
    have hc : ContinuousAt (chart x) x := continuousAt_extChartAt x
    filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x),
      hc.eventually (hg.eventually (by simp))] with y hy hgy
    rw [firstRep hy (hgy.differentiableAt (by simp))]
    have heq : components x y (extend x w y) = components x x w :=
      ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm
    rw [heq]; rfl
  unfold flowSecondForm
  rw [inChart (mem_extChartAt_source x) he b.differentiableAt]
  unfold g
  erw [b.fderiv]
  simp

private def L (f : M → Ambient m) (x : M) : Tangent M x →ₗ[ℝ] Ambient m :=
  (mfderiv M.model 𝓘(ℝ, Ambient m) f x).toLinearMap

private lemma codim {f : M → Ambient m} (h : hypersurface f) (x : M) :
    Module.finrank ℝ (LinearMap.range (L f x))ᗮ = 1 := by
  have a := (LinearMap.range (L f x)).finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj (show Function.Injective (L f x) from h.2.2.2 x),
    Module.finrank_eq_card_basis (basis x), Fintype.card_fin, finrank_euclideanSpace_fin] at a
  have := h.1
  omega

private lemma normalEx {f : M → Ambient m} (h : hypersurface f) (x : M) :
    ∃ n, unitNormal f x n := by
  let K := (LinearMap.range (L f x))ᗮ
  have : Nontrivial K := Module.finrank_pos_iff.mp (by change 0 < Module.finrank ℝ K; rw [show Module.finrank ℝ K = 1 from codim h x]; decide)
  obtain ⟨u,hu⟩ := exists_ne (0 : K)
  have h0 : (u : Ambient m) ≠ 0 := by exact fun he => hu (Subtype.ext he)
  refine ⟨‖(u : Ambient m)‖⁻¹ • (u : Ambient m), norm_smul_inv_norm h0, fun v => ?_⟩
  erw [real_inner_smul_right, (LinearMap.range (L f x)).mem_orthogonal _ |>.mp u.property
    _ ⟨v,rfl⟩, mul_zero]

private lemma meanPair (f : M → Ambient m) (x : M) (v : Tangent M x) :
    ⟪differential f x v, meanVector f x⟫_ℝ = 0 := by
  unfold meanVector
  split
  · rename_i hn
    rw [real_inner_smul_right, hn.choose_spec.2 v, mul_zero]
  · simp

private lemma meanEq (h : smoothMCF I F) (hp : normalParametrization I F)
    (ht : t ∈ I) {x : M} {n : Ambient m} (hn : unitNormal (F t) x n) :
    meanVector (F t) x = scalarMean (F t) x n • n := by
  let K := (LinearMap.range (L (F t) x))ᗮ
  have memK (u : Ambient m) (hu : ∀ v, ⟪differential (F t) x v,u⟫_ℝ = 0) : u ∈ K := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    exact hu v
  let a : K := ⟨n,memK n hn.2⟩
  let b : K := ⟨meanVector (F t) x, memK _ (meanPair _ _)⟩
  have ha : a ≠ 0 := fun he => by
    have he' : n = 0 := congrArg Subtype.val he
    simpa [he'] using hn.1
  have hb : b ∈ Submodule.span ℝ {a} := by
    rw [(finrank_eq_one_iff_of_nonzero a ha).mp (codim (h.2.2.2 t ht).1 x)]
    trivial
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hb
  have he : meanVector (F t) x = c • n := congrArg Subtype.val hc.symm
  have hd := (h.2.2.2 t ht).2 x n hn
  rw [(hp t ht x).derivWithin (uniqueDiffOn_convex h.1.convex (intNE h.1 h.2.1) t ht),
    he, real_inner_smul_left, real_inner_self_eq_norm_sq, hn.1, one_pow, mul_one] at hd
  rw [he,hd]

private lemma chartPair {f : M → Ambient m} {x : M} {z : Model M} {n : Ambient m}
    (hf : hypersurface f)
    (hz : MDifferentiableAt 𝓘(ℝ,Model M) M.model (chart x).symm z)
    (hn : ∀ v, ⟪differential f ((chart x).symm z) v,n⟫_ℝ = 0) (w : Model M) :
    ⟪fderiv ℝ (rep f x) z w,n⟫_ℝ = 0 := by
  have a := mfderiv_comp z ((hf.2.2.1 _).mdifferentiableAt (by simp)) hz
  rw [mfderiv_eq_fderiv] at a
  have e : fderiv ℝ (rep f x) z w = differential f ((chart x).symm z)
      (mfderiv 𝓘(ℝ,Model M) M.model (chart x).symm z w) :=
    DFunLike.congr_fun a (show TangentSpace 𝓘(ℝ,Model M) z from w)
  rw [e, hn]

private lemma invNear {x : M} (hb : M.model.boundary M = ∅) :
    ∀ᶠ z in 𝓝 (pt x), MDifferentiableAt 𝓘(ℝ,Model M) M.model (chart x).symm z := by
  have ht : (chart x).target ∈ 𝓝 (pt x) := by
    have hbnd := ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
    have a := extChartAt_target_mem_nhdsWithin (I := M.model) x
    rwa [nhdsWithin_eq_nhds.mpr
      (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)] at a
  filter_upwards [eventually_eventually_nhds.mpr ht] with z hz
  exact (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) x z (mem_of_mem_nhds hz)).contMDiffAt hz |>.mdifferentiableAt (by simp)

section Spatial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E} {f g : E → Ambient m}
private lemma pairConst (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    {c : ℝ} (he : ∀ᶠ z in 𝓝 p, ⟪f z,g z⟫_ℝ = c) (u : E) :
    ⟪f p,fderiv ℝ g p u⟫_ℝ + ⟪fderiv ℝ f p u,g p⟫_ℝ = 0 := by
  have a : (fun z => ⟪f z,g z⟫_ℝ) =ᶠ[𝓝 p] (fun _ => c) := he
  rw [← fderiv_inner_apply ℝ hf hg, a.fderiv_eq]
  simp

private lemma df (hf : ContDiffAt ℝ 2 f p) (w : E) :
    DifferentiableAt ℝ (fun z => fderiv ℝ f z w) p :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const _)

private lemma evalD {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {a : E → B}
    (ha : ContDiffAt ℝ 2 a p) (v w : E) :
    fderiv ℝ (fun z => fderiv ℝ a z w) p v = fderiv ℝ (fderiv ℝ a) p v w := by
  have b := (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [(b.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w p)).fderiv]
  simp
end Spatial

private lemma sliceRep (h : smoothMCF I F) (ht : t ∈ I) (x : M) :
    ContDiffAt ℝ 2 (rep (F t) x) (pt x) :=
  (slice ht (smoothRep h ht x)).of_le (by norm_num)

private lemma center (x : M) : (chart x).symm (pt x) = x :=
  (chart x).left_inv (mem_extChartAt_source x)

private lemma diffTime (h : smoothMCF I F) (hp : normalParametrization I F)
    (ht : t ∈ I) (x : M) (v : Tangent M x) :
    HasDerivWithinAt (fun s => differential (F s) x v)
      (fderiv ℝ (rep (meanVector (F t)) x) (pt x) (components x x v)) I t := by
  have a := mixed h.1 h.2.1 ht (smoothRep h ht x) (rep (meanVector (F t)) x)
    (fun z => hp _ ht ((chart x).symm z))
  have e (s) (hs : s ∈ I) := firstRep (x := x) (y := x) (f := F s) (mem_extChartAt_source x)
    ((sliceRep h hs x).differentiableAt (by simp)) v
  exact (a.2.1 (components x x v)).congr_of_eventuallyEq
    (eventually_mem_nhdsWithin.mono e) (e t ht)

theorem metricLaw : Specs.IndexGeometry.GEO12.MeanVariation.metricLaw := by
  intro M m I F h hp t ht x n hn v w
  let f := rep (F t) x
  let V := rep (meanVector (F t)) x
  have hs := (h.2.2.2 t ht).1
  have hf := sliceRep h ht x
  have hv := (mixed h.1 h.2.1 ht (smoothRep h ht x) V
    (fun z => hp _ ht ((chart x).symm z))).1
  have eq (u r : Tangent M x) :
      ⟪differential (F t) x r,fderiv ℝ V (pt x) (components x x u)⟫_ℝ =
      -(scalarMean (F t) x n * flowSecondForm (F t) x n u r) := by
    have he : ∀ᶠ z in 𝓝 (pt x), ⟪fderiv ℝ f z (components x x r),V z⟫_ℝ = 0 := by
      filter_upwards [invNear (x := x) hs.2.1] with z hz
      exact chartPair hs hz (meanPair _ _) _
    have a := pairConst (df hf _) (hv.differentiableAt (by simp)) he (components x x u)
    have b : V (pt x) = scalarMean (F t) x n • n := by
      unfold V rep
      rw [Function.comp_apply, center, meanEq h hp ht hn]
    rw [b, evalD hf, real_inner_smul_right] at a
    rw [formRep hf, firstRep (x := x) (mem_extChartAt_source x) (hf.differentiableAt (by simp))]
    exact eq_neg_of_add_eq_zero_left a
  have a := (diffTime h hp ht x v).inner ℝ (diffTime h hp ht x w)
  have sym : flowSecondForm (F t) x n w v = flowSecondForm (F t) x n v w := by
    rw [formRep hf, formRep hf, hf.isSymmSndFDerivAt (by simp) (components x x w) (components x x v)]
  rw [real_inner_comm (differential (F t) x w) _, eq, eq, sym] at a
  convert a using 1
  ring

private lemma project {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {V N : E → Ambient m} {H : E → ℝ}
    (hv : ContDiffAt ℝ 2 V p) (hn : ContDiffAt ℝ 2 N p)
    (he : ∀ᶠ z in 𝓝 p, V z = H z • N z ∧ ‖N z‖ = 1) :
    (∀ w, ⟪fderiv ℝ V p w,N p⟫_ℝ = fderiv ℝ H p w) ∧
    ∀ u w, ⟪fderiv ℝ (fderiv ℝ V) p u w,N p⟫_ℝ =
      fderiv ℝ (fderiv ℝ H) p u w - H p * ⟪fderiv ℝ N p u,fderiv ℝ N p w⟫_ℝ := by
  have a : H =ᶠ[𝓝 p] fun z => ⟪V z,N z⟫_ℝ := by
    filter_upwards [he] with z hz
    rw [hz.1, real_inner_smul_left, real_inner_self_eq_norm_sq, hz.2, one_pow, mul_one]
  have b : (fun z => ⟪N z,N z⟫_ℝ) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
    filter_upwards [he] with z hz
    rw [real_inner_self_eq_norm_sq, hz.2, one_pow]
  have hH := (hv.inner ℝ hn).congr_of_eventuallyEq a
  have orth : ∀ᶠ z in 𝓝 p, ∀ w, ⟪N z,fderiv ℝ N z w⟫_ℝ = 0 := by
    filter_upwards [hn.eventually (by simp), eventually_eventually_nhds.mpr b] with z hz hz' w
    have hd := hz.differentiableAt (by simp)
    have c := pairConst hd hd hz' w
    rw [real_inner_comm (N z)] at c
    linarith
  have e (w : E) : (fun z => ⟪fderiv ℝ V z w,N z⟫_ℝ) =ᶠ[𝓝 p] (fun z => fderiv ℝ H z w) := by
    filter_upwards [hv.eventually (by simp), hn.eventually (by simp), he, orth,
      eventually_eventually_nhds.mpr a] with z h1 h2 h3 h4 h5
    have ha : H =ᶠ[𝓝 z] fun q => ⟪V q,N q⟫_ℝ := h5
    rw [ha.fderiv_eq, fderiv_inner_apply ℝ (h1.differentiableAt (by simp))
      (h2.differentiableAt (by simp)), h3.1, real_inner_smul_left, h4, mul_zero, zero_add]
  refine ⟨fun w => (e w).eq_of_nhds, fun u w => ?_⟩
  have c := DFunLike.congr_fun ((e w).fderiv_eq (𝕜 := ℝ)) u
  have nd := hn.differentiableAt (by simp)
  rw [fderiv_inner_apply ℝ (df hv w) nd, evalD hv, evalD hH] at c
  have d : V =ᶠ[𝓝 p] fun z => H z • N z := he.mono fun _ h => h.1
  have aux : ⟪fderiv ℝ V p w,fderiv ℝ N p u⟫_ℝ =
      H p * ⟪fderiv ℝ N p u,fderiv ℝ N p w⟫_ℝ := by
    rw [d.fderiv_eq, fderiv_fun_smul (hH.differentiableAt (by simp)) nd]
    simp [inner_add_left, real_inner_smul_left, orth.self_of_nhds u]
    rw [real_inner_comm (fderiv ℝ N p u)]
    exact Or.inl rfl
  rw [aux] at c
  linarith

private lemma constTime {g : ℝ → ℝ} {r c : ℝ} (ht : t ∈ I) (hu : UniqueDiffOn ℝ I)
    (hd : HasDerivWithinAt g r I t) (he : g =ᶠ[𝓝[I] t] fun _ => c) : r = 0 := by
  have hz := (hasDerivWithinAt_const t I c).congr_of_eventuallyEq he (he.eq_of_nhdsWithin ht)
  exact (hd.derivWithin (hu t ht)).symm.trans (hz.derivWithin (hu t ht))

set_option maxHeartbeats 1200000 in
theorem normalAndForm : Specs.IndexGeometry.GEO12.MeanVariation.normalAndForm := by
  intro M m I F h hp t ht x e p f N hN hunit n H A
  let V := rep (meanVector (F t)) x
  have hs := (h.2.2.2 t ht).1
  have hf := sliceRep h ht x
  obtain ⟨hv,h1,h2⟩ := mixed h.1 h.2.1 ht (smoothRep h ht x) V
    (fun z => hp _ ht ((chart x).symm z))
  have hu := uniqueDiffOn_convex h.1.convex (intNE h.1 h.2.1)
  have hz : Tendsto (fun z => (t,z)) (𝓝 p) (𝓝[I ×ˢ univ] (t,p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨ht,trivial⟩⟩
  have ha : Tendsto (fun s => (s,p)) (𝓝[I] t) (𝓝[I ×ˢ univ] (t,p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun _ hq => ⟨hq,trivial⟩⟩
  have hn : ContDiffAt ℝ 2 (N t) p := (slice ht hN).of_le (by simp)
  have nd := hn.differentiableAt (by simp)
  have he : ∀ᶠ z in 𝓝 p, V z = H z • N t z ∧ ‖N t z‖ = 1 :=
    (hz.eventually hunit).mono fun z hq => ⟨meanEq h hp ht hq,hq.1⟩
  obtain ⟨grad,hess⟩ := project hv hn he
  let U := D I (Function.uncurry N) (1,0) (t,p)
  have du : HasDerivWithinAt (fun s => N s p) U I t :=
    temporal (f := Function.uncurry N) (hN.differentiableWithinAt (by simp))
  refine ⟨-U, ?_, ?_, by rw [neg_neg]; exact du, ?_⟩
  · have a := constTime (c := 1) ht hu (du.inner ℝ du) (by
      filter_upwards [ha.eventually hunit] with s hs'
      rw [real_inner_self_eq_norm_sq, show ‖N s p‖ = 1 from hs'.1, one_pow])
    change ⟪-U,N t p⟫_ℝ = 0
    rw [inner_neg_left]
    rw [real_inner_comm U] at a
    linarith
  · intro v
    have a := constTime (c := 0) ht hu ((h1 v).inner ℝ du) (by
      filter_upwards [ha.eventually hunit, eventually_mem_nhdsWithin] with s hq hi
      exact chartPair (h.2.2.2 s hi).1 ((invSmooth hs.2.1 x).mdifferentiableAt (by simp)) hq.2 v)
    change ⟪fderiv ℝ f p v,U⟫_ℝ + ⟪fderiv ℝ V p v,N t p⟫_ℝ = 0 at a
    rw [grad, real_inner_comm U] at a
    rw [inner_neg_left]
    linarith
  · intro v w u r
    refine ⟨?_,?_,?_⟩
    · have a := pairConst nd nd (c := 1) (by
        filter_upwards [he] with z hc
        rw [real_inner_self_eq_norm_sq, hc.2, one_pow]) u
      rw [real_inner_comm (fderiv ℝ (N t) p u)] at a
      unfold A n
      rw [inner_neg_left]
      linarith
    · have a := pairConst (df hf r) nd (c := 0) (by
        filter_upwards [hz.eventually hunit, invNear (x := x) hs.2.1] with z hc hi
        exact chartPair hs hi hc.2 r) u
      rw [evalD hf] at a
      unfold A n
      rw [inner_neg_left, firstRep (x := x) (mem_extChartAt_source x) (hf.differentiableAt (by simp)),
        real_inner_comm _ (fderiv ℝ (N t) p u), formRep hf]
      exact neg_eq_of_add_eq_zero_right a
    · have a := (h2 u r).inner ℝ du
      change HasDerivWithinAt (fun s => ⟪fderiv ℝ (fderiv ℝ (rep (F s) x)) p u r,N s p⟫_ℝ)
        (⟪fderiv ℝ (fderiv ℝ f) p u r,U⟫_ℝ + ⟪fderiv ℝ (fderiv ℝ V) p u r,N t p⟫_ℝ) I t at a
      rw [hess] at a
      unfold A
      simp only [inner_neg_left, inner_neg_right, neg_neg]
      have eq (s) (hi : s ∈ I) := formRep (sliceRep h hi x) (N s p) v w
      convert a.congr_of_eventuallyEq (eventually_mem_nhdsWithin.mono eq) (eq t ht) using 1
      rw [real_inner_comm U]
      dsimp [p, e, pt, chart]
      ring

section Jacobi
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private lemma detOne {B : ℝ → Matrix ι ι ℝ} {C : Matrix ι ι ℝ}
    (hb : B t = 1) (hd : ∀ i j, HasDerivWithinAt (fun s => B s i j) (C i j) I t) :
    HasDerivWithinAt (fun s => (B s).det) (∑ i, C i i) I t := by
  classical
  have a := HasDerivWithinAt.fun_sum (u := Finset.univ) fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm ι))) =>
    (HasDerivWithinAt.fun_finsetProd (u := Finset.univ) fun i _ => hd (σ i) i).const_mul
      ((Equiv.Perm.sign σ : ℤ) : ℝ)
  rw [hb, Finset.sum_eq_single (1 : Equiv.Perm ι)] at a
  · simpa [Matrix.det_apply', Matrix.one_apply, Equiv.Perm.one_apply] using a
  · intro σ _ hσ
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j,hj,hne⟩ : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! hh
      apply hσ
      ext j
      change σ j = j
      by_cases hji : j = i
      · subst j
        by_contra hi
        exact hi (σ.injective (hh (σ i) hi))
      exact hh j hji
    rw [Finset.prod_eq_zero (f := fun k => (1 : Matrix ι ι ℝ) (σ k) k) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
      (Matrix.one_apply_ne hne), zero_smul]
  · simp

private lemma jacobi {B : ℝ → Matrix ι ι ℝ} {C : Matrix ι ι ℝ}
    (hb : IsUnit (B t).det) (hd : ∀ i j, HasDerivWithinAt (fun s => B s i j) (C i j) I t) :
    HasDerivWithinAt (fun s => (B s).det)
      ((B t).det * ∑ i, ∑ j, (B t)⁻¹ i j * C j i) I t := by
  let A := (B t)⁻¹
  have a := detOne (B := fun s => A * B s) (C := A * C) (Matrix.nonsing_inv_mul _ hb)
    (fun i j => HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ =>
      (hd k j).const_mul (A i k))
  have b := a.const_mul (B t).det
  have e (s : ℝ) : (B t).det * (A * B s).det = (B s).det := by
    rw [← Matrix.det_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hb, Matrix.one_mul]
  simp_rw [e] at b
  exact b
end Jacobi

private lemma gramPos {f : M → Ambient m} (h : hypersurface f) (x : M) (b : Frame M x) :
    0 < (inducedGram f x b).det := by
  have li := b.linearIndependent.map' (L f x) (LinearMap.ker_eq_bot.mpr (h.2.2.2 x))
  exact (Matrix.posDef_gram_of_linearIndependent li).det_pos

private lemma gramChange (f : M → Ambient m) (x : M) (b c : Frame M x) :
    (inducedGram f x c).det = (b.toMatrix c).det ^ 2 * (inducedGram f x b).det := by
  have e : inducedGram f x c =
      (b.toMatrix c).transpose * inducedGram f x b * b.toMatrix c := by
    ext i j
    change ⟪L f x (c i),L f x (c j)⟫_ℝ = _
    conv_lhs =>
      rw [← b.sum_toMatrix_smul_self c i, ← b.sum_toMatrix_smul_self c j]
    simp only [map_sum, map_smul, sum_inner, inner_sum, Matrix.mul_apply, Matrix.transpose_apply,
      real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    change _ = _ * ⟪L f x (b l), L f x (b k)⟫_ℝ * _
    ring
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem densityLaw : Specs.IndexGeometry.GEO12.MeanVariation.densityLaw := by
  intro M m I F h hp t ht x b
  have hs := (h.2.2.2 t ht).1
  obtain ⟨n,hn⟩ := normalEx hs x
  let a := basis x
  let B := fun s => inducedGram (F s) x a
  let H := scalarMean (F t) x n
  let C := Matrix.of fun i j => -2 * H * flowSecondForm (F t) x n (a j) (a i)
  have hd (i j) : HasDerivWithinAt (fun s => B s i j) (C i j) I t := by
    have hd := metricLaw h hp t ht x n hn (a j) (a i)
    have eq (s : ℝ) := real_inner_comm (differential (F s) x (a j)) (differential (F s) x (a i))
    exact hd.congr (fun s _ => eq s) (eq t)
  have hb : 0 < (B t).det := gramPos hs x a
  have tr : (∑ i, ∑ j, (B t)⁻¹ i j * C j i) = -2 * H * H := by
    calc
      _ = -2 * H * ∑ i, ∑ j, (B t)⁻¹ i j * flowSecondForm (F t) x n (a i) (a j) := by
        simp only [Finset.mul_sum, C, Matrix.of_apply]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := rfl
  have d := jacobi (isUnit_iff_ne_zero.mpr hb.ne') hd
  rw [tr] at d
  have e (s) : (a.toMatrix b).det ^ 2 * (B s).det = (inducedGram (F s) x b).det :=
    (gramChange (F s) x a b).symm
  have d' := d.const_mul ((a.toMatrix b).det ^ 2)
  rw [← mul_assoc, e] at d'
  simp_rw [e] at d'
  have pos := gramPos hs x b
  have norm : ‖meanVector (F t) x‖ ^ 2 = H ^ 2 := by
    rw [meanEq h hp ht hn, norm_smul, hn.1, mul_one, Real.norm_eq_abs, sq_abs]
  rw [norm]
  convert d'.sqrt pos.ne' using 1
  have hv := Real.sqrt_pos.mpr pos
  field_simp
  rw [Real.sq_sqrt pos.le]

end IndexGeometry.GEO12.MeanVariation
