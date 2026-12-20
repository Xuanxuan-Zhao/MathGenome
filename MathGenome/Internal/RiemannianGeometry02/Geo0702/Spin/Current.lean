import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Current
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Dirac
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section

namespace Geo0702.Spin.Current

open Set Bundle Filter
open scoped Topology
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData
  _root_.SmoothManifolds.SectionExtension
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.ScalarData
open P202.Geometry.ConnectionForms (pointDerivative_congr pointDerivative_global
  exists_section_representative section_evaluation_surjective)
open P202.Geometry.ScalarCalculus (scalarDerivative_congr vectorSmooth_mul)
open Geo0702.BundleData
open Specs.Geo0702.Spin.Dirac Specs.Geo0702.Spin.Current
open private repr_eq_metric orthonormal_neighborhood from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Dirac

universe u v w

section Local
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

private theorem local_representative {U : Set M} {hU : IsOpen U}
    (s : LocalSection B U hU) (x : U) :
    ∃ t : Section B, ∀ᶠ q in 𝓝 x.val, t.val q = totalSection s.val q :=
  exists_section_representative B U hU _ (totalSection_smooth B hU _ s.property) x.val x.property

private theorem restrict_germ (s : Section B) {U : Set M} (hU : IsOpen U) (x : U) :
    ∀ᶠ q in 𝓝 x.val, s.val q = totalSection (restrictGlobalSection s U hU).val q := by
  filter_upwards [hU.mem_nhds x.property] with q hq
  rw [totalSection_of_mem _ q hq]
  rfl

private theorem covariant_germ {U : Set M} {hU : IsOpen U} (x : U) (X : Field S)
    (D : Connection B) (l : LocalSection B U hU)
    (G : Section B) (hG : ∀ᶠ q in 𝓝 x.val, G.val q = totalSection l.val q) :
    (D.cov X G).val x.val = pointDerivative D (totalSection l.val) x.val (X.val x.val) := by
  rw [← pointDerivative_global, pointDerivative_congr B D G.val _
    x.val ⟨G, Eventually.of_forall (fun _ => rfl)⟩ hG]

private theorem pairing_smoothAt
    (b : ∀ x, LinearMap.BilinForm ℝ (E x))
    (hb : ∀ i j l p, p ∈ B.baseSet i →
      VectorSmoothAt S.smoothStructure.val
        (fun q => b q ((B.trivialization i).symm q (Pi.single j 1))
          ((B.trivialization i).symm q (Pi.single l 1))) p)
    {s t : ∀ x, E x} {p : M}
    (hs : ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
      (fun q => (⟨q, s q⟩ : TotalSpace (Euclidean r) E)) p)
    (ht : ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
      (fun q => (⟨q, t q⟩ : TotalSpace (Euclidean r) E)) p) :
    VectorSmoothAt S.smoothStructure.val (fun q => b q (s q) (t q)) p := by
  obtain ⟨i, hi⟩ := B.covers p
  let α (q : M) := ((B.trivialization i) ⟨q, s q⟩).2
  let β (q : M) := ((B.trivialization i) ⟨q, t q⟩).2
  let γ (j l : Fin r) (q : M) := b q ((B.trivialization i).symm q (Pi.single j 1))
    ((B.trivialization i).symm q (Pi.single l 1))
  have hα := coordinates_smoothAt B i hi hs
  have hβ := coordinates_smoothAt B i hi ht
  have hsum : VectorSmoothAt S.smoothStructure.val
      (fun q => ∑ j : Fin r, ∑ l : Fin r, α q j * (β q l * γ j l q)) p := by
    apply VectorSmoothAt.sum
    intro j
    apply VectorSmoothAt.sum
    intro l
    exact vectorSmooth_mul (hα.postcomp (ContinuousLinearMap.proj (R := ℝ) j).contDiff)
      (vectorSmooth_mul (hβ.postcomp (ContinuousLinearMap.proj (R := ℝ) l).contDiff)
        (hb i j l p hi))
  apply hsum.congr
  have hO : IsOpen (B.baseSet i) :=
    B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  filter_upwards [hO.mem_nhds hi] with q hq
  exact (P202.Geometry.SmoothMetrics.bilinear_coordinates (B.fiberCoordinates i q hq)
    (b q) (s q) (t q)).symm

end Local

section Spinor
variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E}
  {J : ComplexStructure B}

private theorem hermitian_smoothAt (H : HermitianMetric J) (part : ℂ →L[ℝ] ℝ)
    {s t : ∀ x, E x} {p : M}
    (hs : ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
      (fun q => (⟨q, s q⟩ : TotalSpace (Euclidean (k + k)) E)) p)
    (ht : ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
      (fun q => (⟨q, t q⟩ : TotalSpace (Euclidean (k + k)) E)) p) :
    VectorSmoothAt S.smoothStructure.val (fun q => part (H.form q (s q) (t q))) p := by
  let d : ∀ q, LinearMap.BilinForm ℝ (E q) := fun q =>
    (LinearMap.compRight ℝ part.toLinearMap).comp (H.form q)
  exact pairing_smoothAt d (fun i j l q hq => (show VectorSmoothAt S.smoothStructure.val _ q from H.smooth i j l q hq).postcomp part.contDiff) hs ht

private def currentPart (g : RiemannianMetric S) (H : HermitianMetric J)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (part : ℂ →L[ℝ] ℝ) (s t : ∀ x, E x) (x : M) : TangentSpace S x :=
  (musical g x).symm (part.toLinearMap.comp
    (((H.form x).flip (t x)).comp ((LinearMap.applyₗ (R := ℝ) (M₂ := E x) (s x)).comp (cl x))))

private theorem currentPart_pairing (g : RiemannianMetric S) (H : HermitianMetric J)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (part : ℂ →L[ℝ] ℝ) (s t : ∀ x, E x) (x : M) (v : TangentSpace S x) :
    g.form x (currentPart g H cl part s t x) v = part (H.form x (cl x v (s x)) (t x)) :=
  DFunLike.congr_fun ((musical g x).apply_symm_apply _) v

private def smoothCurrentPart (g : RiemannianMetric S) (H : HermitianMetric J)
    {C : Connection (tangentBundle S)} {CS : Connection B}
    {cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)}
    (hc : CliffordCompatible C CS cl) (part : ℂ →L[ℝ] ℝ)
    {U : Set M} {hU : IsOpen U} (s t : LocalSection B U hU) :
    LocalSection (tangentBundle S) U hU := by
  let Z := currentPart g H cl part (totalSection s.val) (totalSection t.val)
  refine ⟨fun x => Z x.val, ?_⟩
  apply (_root_.SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _
    (fun x => (⟨x, Z x⟩ : TotalSpace (Euclidean n) (TangentSpace S))) U hU).mp
  intro p hp
  obtain ⟨V, hV, hpV, b, hb⟩ := orthonormal_neighborhood g p
  let frame (j : Fin n) : LocalSection (tangentBundle S) V hV := ⟨b.section_ j, b.smooth j⟩
  choose X hX using fun j : Fin n => local_representative (frame j) ⟨p, hpV⟩
  choose z hz hd using fun j : Fin n => hc U hU (restrictGlobalSection (X j) U hU) s
  let f (j : Fin n) (q : M) := part (H.form q (totalSection (z j).val q) (totalSection t.val q))
  let Y (j : Fin n) (q : M) := f j q • (X j).val q
  have hY (j : Fin n) : ∃ T : Field S, ∀ᶠ q in 𝓝 p, T.val q = Y j q := by
    apply exists_section_representative (tangentBundle S) U hU _ _ p hp
    intro q hq
    refine section_smul_smoothAt (tangentBundle S)
      ((_root_.SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr ?_) ((X j).property q)
    exact hermitian_smoothAt H part (totalSection_smooth B hU _ (z j).property q hq)
      (totalSection_smooth B hU _ t.property q hq)
  choose W hW using hY
  apply section_smoothAt_congr (tangentBundle S) ((∑ j, W j : Field S).property p)
  filter_upwards [hU.mem_nhds hp, hV.mem_nhds hpV, Filter.eventually_all.mpr hX,
    Filter.eventually_all.mpr hW] with q hq hqV hXq hWq
  rw [Submodule.coe_sum, Finset.sum_apply]
  rw [← (b.basis ⟨q, hqV⟩).sum_repr (Z q)]
  apply Finset.sum_congr rfl
  intro j _
  rw [hWq j, repr_eq_metric g (hb ⟨q, hqV⟩), currentPart_pairing]
  have hh : (X j).val q = b.basis ⟨q, hqV⟩ j := by
    rw [hXq j, totalSection_of_mem _ q hqV]
    exact (b.basis_eq _ _).symm
  simp only [Y, f, totalSection_of_mem _ q hq, hz j ⟨q, hq⟩, restrictGlobalSection, hh]

set_option maxHeartbeats 800000 in
private theorem currentPart_derivative (g : RiemannianMetric S) (H : HermitianMetric J)
    {C : Connection (tangentBundle S)} {CS : Connection B}
    {cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)}
    (hg : P202.LeviCivitaData.IsMetricCompatible g C) (hH : IsHermitianConnection J H CS)
    (hc : CliffordCompatible C CS cl)
    (ha : ∀ x v s t, H.form x (cl x v s) t = - H.form x s (cl x v t))
    (part : ℂ →L[ℝ] ℝ) (hpart : part = Complex.reCLM ∨ part = Complex.imCLM)
    {U : Set M} {hU : IsOpen U} (s t : LocalSection B U hU)
    (Z : LocalSection (tangentBundle S) U hU)
    (hZ : ∀ (x : U) v, g.form x.val (Z.val x) v =
      part (H.form x.val (cl x.val v (s.val x)) (t.val x)))
    (x : U) (v : TangentSpace S x.val) :
    g.form x.val (pointDerivative C (totalSection Z.val) x.val v) v =
      part (H.form x.val (cl x.val v (pointDerivative CS (totalSection s.val) x.val v)) (t.val x) -
        H.form x.val (s.val x) (cl x.val v (pointDerivative CS (totalSection t.val) x.val v))) := by
  obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle S) x.val v
  let XL := restrictGlobalSection X U hU
  obtain ⟨z, hz, hdz⟩ := hc U hU XL s
  obtain ⟨Zg, hZg⟩ := local_representative Z x
  obtain ⟨zg, hzg⟩ := local_representative z x
  obtain ⟨tg, htg⟩ := local_representative t x
  have hZ0 : Zg.val x.val = Z.val x :=
    hZg.self_of_nhds.trans (totalSection_of_mem _ _ x.property)
  have hz0 : zg.val x.val = cl x.val v (s.val x) := by
    rw [hzg.self_of_nhds, totalSection_of_mem _ _ x.property, hz x]
    change cl x.val (X.val x.val) (s.val x) = _
    rw [hX]
  have ht0 : tg.val x.val = t.val x :=
    htg.self_of_nhds.trans (totalSection_of_mem _ _ x.property)
  have hDx : pointDerivative C (totalSection XL.val) x.val v = (C.cov X X).val x.val :=
    by
      rw [← hX, ← covariant_germ x X C XL X (restrict_germ X hU x)]
  let f (q : M) := g.form q (Zg.val q) (X.val q)
  let h (q : M) := part (H.form q (zg.val q) (tg.val q))
  have hsmooth : VectorSmoothAt S.smoothStructure.val f x.val :=
    pairing_smoothAt g.form g.smooth (Zg.property x.val) (X.property x.val)
  have heq : f =ᶠ[𝓝 x.val] h := by
    filter_upwards [hU.mem_nhds x.property, hZg, hzg, htg] with q hq hR hzq htq
    dsimp only [f, h]
    rw [hR, hzq, htq, totalSection_of_mem _ q hq, totalSection_of_mem _ q hq,
      totalSection_of_mem _ q hq, hz ⟨q, hq⟩]
    exact hZ ⟨q, hq⟩ (X.val q)
  -- Both pairings represent the same scalar germ. Their product rules
  -- contain the same term from differentiating the test field X.
  have hscalar := scalarDerivative_congr hsmooth heq v
  have hmetric := hg X Zg X x.val
  change scalarDerivative S f x.val (X.val x.val) =
    g.form x.val ((C.cov X Zg).val x.val) (X.val x.val) +
      g.form x.val (Zg.val x.val) ((C.cov X X).val x.val) at hmetric
  rw [covariant_germ x X C Z Zg hZg, hZ0, hX, hZ] at hmetric
  have hherm : scalarDerivative S h x.val v =
      part (H.form x.val ((CS.cov X zg).val x.val) (tg.val x.val) +
        H.form x.val (zg.val x.val) ((CS.cov X tg).val x.val)) := by
    rw [← hX]
    rcases hpart with rfl | rfl
    · exact (hH.2 X zg tg x.val).1
    · exact (hH.2 X zg tg x.val).2
  rw [covariant_germ x X CS z zg hzg, covariant_germ x X CS t tg htg, hX,
    hdz x v, hDx, hz0, ht0] at hherm
  simp only [XL, restrictGlobalSection, hX] at hherm
  rw [hmetric, hherm] at hscalar
  rw [ha x.val v (s.val x)] at hscalar
  simp only [LinearMap.add_apply, map_add, map_neg] at hscalar
  rw [map_sub]
  linarith

private theorem trace_in_basis (g : RiemannianMetric S) {x : M}
    (b : Module.Basis (Fin n) ℝ (TangentSpace S x)) (hb : IsOrthonormal g b)
    (A : Module.End ℝ (TangentSpace S x)) :
    LinearMap.trace ℝ (TangentSpace S x) A = ∑ i, g.form x (A (b i)) (b i) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag, LinearMap.toMatrix_apply]
  exact repr_eq_metric g hb _ _

theorem currentIdentity : CurrentIdentity.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B g J H C CS cl hg hH hc ha U hU s t
  let R := smoothCurrentPart g H hc Complex.reCLM s t
  let I := smoothCurrentPart g H hc Complex.imCLM s t
  have hpair (part : ℂ →L[ℝ] ℝ) (x : U) (v : TangentSpace S x.val) :
      g.form x.val ((smoothCurrentPart g H hc part s t).val x) v =
        part (H.form x.val (cl x.val v (s.val x)) (t.val x)) := by
    change g.form x.val (currentPart g H cl part (totalSection s.val) (totalSection t.val) x.val) v = _
    rw [currentPart_pairing, totalSection_of_mem _ _ x.property, totalSection_of_mem _ _ x.property]
  refine ⟨R, I, ?_, ?_, ?_⟩
  · intro x v
    apply Complex.ext
    · exact hpair Complex.reCLM x v
    · exact hpair Complex.imCLM x v
  · suffices hsupp : ∀ (part : ℂ →L[ℝ] ℝ),
        sectionSupport (smoothCurrentPart g H hc part s t).val ⊆
          sectionSupport s.val ∩ sectionSupport t.val by
      exact union_subset (hsupp _) (hsupp _)
    intro part
    apply closure_minimal _ (isClosed_closure.inter isClosed_closure)
    intro x hx
    have hz (h : s.val x = 0 ∨ t.val x = 0) :
        (smoothCurrentPart g H hc part s t).val x = 0 := by
      apply (musical g x.val).injective
      ext v
      change g.form x.val ((smoothCurrentPart g H hc part s t).val x) v =
        g.form x.val 0 v
      rw [hpair]
      rcases h with h | h <;> simp [h]
    exact ⟨subset_closure (fun h => hx (hz (Or.inl h))),
      subset_closure (fun h => hx (hz (Or.inr h)))⟩
  · intro x b hb
    have component (part : ℂ →L[ℝ] ℝ) (hpart : part = Complex.reCLM ∨ part = Complex.imCLM) :
        LinearMap.trace ℝ (TangentSpace S x.val)
            (pointDerivative C (totalSection (smoothCurrentPart g H hc part s t).val) x.val) =
          part (H.form x.val (frameExpression CS cl (totalSection s.val) x.val b) (t.val x) -
            H.form x.val (s.val x) (frameExpression CS cl (totalSection t.val) x.val b)) := by
      rw [trace_in_basis g b hb]
      simp_rw [currentPart_derivative g H hg.2 hH hc ha part hpart s t _ (hpair part)]
      simp only [frameExpression, map_sum, LinearMap.sum_apply, map_sub, Finset.sum_sub_distrib]
    apply Complex.ext
    · exact component Complex.reCLM (Or.inl rfl)
    · exact component Complex.imCLM (Or.inr rfl)

end Spinor

section Marked
open Geo0702.FrameData Geo0702.SpinStructureData Geo0702.CliffordSpec
open Geo0702.Spin.SpinorBundleSpec
open Specs.Geo0702.Core.Principal

set_option linter.style.haveILetI false in
/-- The marked-fiber formulas in the metric spin connection give the skew rule
used by the current identity for that same Clifford multiplication. -/
theorem markedClifford_skew
    {n m : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {K : SpinCover n} {D : SmoothSpinCover.{u} K}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q)
    (hdim : n = 2 * m ∨ n = 2 * m + 1)
    {ι : Type v} {E : M → Type w}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean (2 ^ m + 2 ^ m)) E)]
    {B : SmoothVectorBundle S (2 ^ m + 2 ^ m) ι E}
    {J : ComplexStructure B} (H : HermitianMetric J)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)) :
    letI := F.frames.topology
    ∀ (rep : ∀ (x : M) (p : Q), P.val.bundle.proj p = x →
        SpinFiberModel.{u} m ≃ₗ[ℝ] E x),
      (∀ x p hp ψ φ, H.form x (rep x p hp ψ) (rep x p hp φ) =
        hermitianPairing ψ.down φ.down) →
      (∀ x p hp v ψ, cl x v (rep x p hp ψ) =
        rep x p hp ⟨SpinModuleSpec.action n m ((markedFrame F P p hp).symm v) ψ.down⟩) →
      ∀ x v s t, H.form x (cl x v s) t = -H.form x s (cl x v t) := by
  letI := F.frames.topology
  intro rep hH hc x v s t
  obtain ⟨c, _, hx⟩ := P.val.bundle.toPrincipalBundle.covers x
  let p := c.section ⟨x, hx⟩
  have hp : P.val.bundle.proj p = x := c.section_proj ⟨x, hx⟩
  obtain ⟨ψ, rfl⟩ := (rep x p hp).surjective s
  obtain ⟨φ, rfl⟩ := (rep x p hp).surjective t
  obtain ⟨spin, hspin, _⟩ := spinModuleConstruction n m K.rank hdim
  simp only [hc, hH]
  change hermitianPairing (SpinModuleSpec.action n m ((markedFrame F P p hp).symm v) ψ.down)
      φ.down = -hermitianPairing ψ.down
        (SpinModuleSpec.action n m ((markedFrame F P p hp).symm v) φ.down)
  rw [← hspin, Geo0702.Spin.adjoint_pairing, spin.skewAdjoint]
  exact inner_neg_left _ _

end Marked

end Geo0702.Spin.Current
