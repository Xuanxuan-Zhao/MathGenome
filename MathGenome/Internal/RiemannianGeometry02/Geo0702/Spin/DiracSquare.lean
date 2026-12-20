import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.DiracSquare
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinConnection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.RoughOperator
import Mathlib.Tactic.Module
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

noncomputable section

namespace Geo0702.Spin.DiracSquare

open Set Filter Bundle
open scoped ContDiff Topology
open _root_.SmoothManifolds (ModelKind manifoldContDiff_restrict_open)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.FrameData _root_.SmoothManifolds.SectionExtension
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open P202.Geometry.ConnectionForms (pointDerivative_global pointDerivative_congr
  locality_section section_ext)
open Specs.Geo0702.Spin.Dirac Specs.Geo0702.Spin.DiracSquare

universe u v w

section Formula

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E}

private def restrictSmooth {r : ℕ} {ι' : Type*} {E' : M → Type*}
    [∀ p, AddCommGroup (E' p)] [∀ p, Module ℝ (E' p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E')]
    {B' : SmoothVectorBundle S r ι' E'} (s : Section B')
    (U : Set M) (hU : IsOpen U) : LocalSection B' U hU :=
  ⟨fun p => s.val p.val, (manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ _ U hU).mp
    (fun p _ => s.property p)⟩

private def extendSmooth {U : Set M} {hU : IsOpen U}
    (h : ∀ p : M, p ∈ U) (s : LocalSection B U hU) : Section B :=
  ⟨totalSection s.val, fun p => totalSection_smooth B hU _ s.property p (h p)⟩

private theorem cliffordSection (L : Connection (tangentBundle S)) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (hc : CliffordProductRule L C cl) (X : Field S) (s : Section B) :
    ∃ t : Section B, (∀ p, t.val p = cl p (X.val p) (s.val p)) ∧
      ∀ (Y : Field S) p, (C.cov Y t).val p =
        cl p ((L.cov Y X).val p) (s.val p) +
        cl p (X.val p) ((C.cov Y s).val p) := by
  obtain ⟨t, ht, hcov⟩ := hc univ isOpen_univ
    (restrictSmooth X univ isOpen_univ) (restrictSmooth s univ isOpen_univ)
  let t' := extendSmooth (fun _ => mem_univ _) t
  refine ⟨t', fun p => ?_, fun Y p => ?_⟩
  · exact (totalSection_of_mem t.val p (mem_univ p)).trans (ht ⟨p, mem_univ p⟩)
  · rw [← pointDerivative_global B C, ← pointDerivative_global (tangentBundle S) L,
      ← pointDerivative_global B C]
    have heX : totalSection (restrictSmooth X univ isOpen_univ).val = X.val := by
      funext q
      exact totalSection_of_mem _ q (mem_univ q)
    have hes : totalSection (restrictSmooth s univ isOpen_univ).val = s.val := by
      funext q
      exact totalSection_of_mem _ q (mem_univ q)
    have h := hcov ⟨p, mem_univ p⟩ (Y.val p)
    rw [heX, hes] at h
    exact h

private theorem hessian_apply (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) (p : M) (X Y : Field S) :
    RoughData.derivativeAt L C (RoughData.sectionDerivative C s) p (X.val p) (Y.val p) =
      (C.cov X (C.cov Y s)).val p - (C.cov (L.cov X Y) s).val p := by
  have eval (Z : Field S) : (RoughData.sectionDerivative C s).evaluate Z = C.cov Z s := by
    apply section_ext
    intro q
    exact pointDerivative_global B C s q Z
  rw [Geo0702.bundleFormDerivativeAt_rule L C _ p X Y,
    RoughData.derivativeEvaluation, eval, eval]
  rfl

private theorem hessian_skew (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L)
    (C : Connection B) (s : Section B) (p : M) (X Y : Field S) :
    let H := RoughData.derivativeAt L C (RoughData.sectionDerivative C s) p
    H (X.val p) (Y.val p) - H (Y.val p) (X.val p) =
      (Geo0702.BundleData.bundleCurvature C X Y s).val p := by
  dsimp only
  rw [hessian_apply, hessian_apply]
  change _ = (C.cov X (C.cov Y s) - C.cov Y (C.cov X s) -
    C.cov (P202.TorsionMetricData.bracket X Y) s).val p
  rw [P202.Geometry.CurvatureAlgebra.bracket_cov L hL.1 X Y,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  change _ = (C.cov X (C.cov Y s)).val p - (C.cov Y (C.cov X s)).val p -
    ((C.cov (L.cov X Y) s).val p + (-1 : ℝ) • (C.cov (L.cov Y X) s).val p)
  simp only [neg_one_smul]
  abel

private def cliffordTrace (g : RiemannianMetric S) (p : M)
    (cl : TangentSpace S p →ₗ[ℝ] Module.End ℝ (E p))
    (H : TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] E p) : E p :=
  let T := fun x y : TangentSpace S p =>
    LinearMap.mk₂ ℝ (fun z w => cl z (cl x (H w y)))
      (by intros; simp only [map_add, LinearMap.add_apply])
      (by intros; simp only [map_smul, LinearMap.smul_apply])
      (by intros; simp only [map_add, LinearMap.add_apply])
      (by intros; simp only [map_smul, LinearMap.smul_apply])
  RoughData.metricTrace g p
    (LinearMap.mk₂ ℝ (fun x y => RoughData.metricTrace g p (T x y))
      (by intros; simp [RoughData.metricTrace, T, map_add, Finset.sum_add_distrib])
      (by intros; simp [RoughData.metricTrace, T, map_smul, Finset.smul_sum])
      (by intros; simp [RoughData.metricTrace, T, map_add, Finset.sum_add_distrib])
      (by intros; simp [RoughData.metricTrace, T, map_smul, Finset.smul_sum]))

private theorem cliffordTrace_eq (g : RiemannianMetric S) (p : M)
    (cl : TangentSpace S p →ₗ[ℝ] Module.End ℝ (E p))
    (H : TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] E p)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)) (hb : IsOrthonormal g b) :
    cliffordTrace g p cl H = ∑ i, ∑ j, cl (b i) (cl (b j) (H (b i) (b j))) := by
  unfold cliffordTrace
  dsimp only
  rw [Geo0702.bundleMetricTrace_orthonormal g p _ b hb]
  simp only [LinearMap.mk₂_apply]
  simp_rw [Geo0702.bundleMetricTrace_orthonormal g p _ b hb, LinearMap.mk₂_apply]
  exact Finset.sum_comm

private theorem contraction_split {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : Fin n → Module.End ℝ V) (H : Fin n → Fin n → V)
    (hdiag : ∀ i z, c i (c i z) = -z)
    (hoff : ∀ i j, i ≠ j → ∀ z, c j (c i z) = -c i (c j z)) :
    ∑ i, ∑ j, c i (c j (H i j)) =
      -(∑ i, H i i) + (1 / 2 : ℝ) • ∑ i, ∑ j, c i (c j (H i j - H j i)) := by
  classical
  let T (i j : Fin n) := c i (c j (H i j))
  have hpair (i j : Fin n) :
      T i j + T j i = c i (c j (H i j - H j i)) + if i = j then -(H i i + H i i) else 0 := by
    by_cases h : i = j
    · subst j
      simp [T, hdiag]
    · simp [T, h, hoff i j h, sub_eq_add_neg]
  have h := congrArg (fun f : Fin n → Fin n → V => ∑ i, ∑ j, f i j)
    (funext fun i => funext (hpair i))
  simp only [Finset.sum_add_distrib] at h
  have hDiag (i : Fin n) : (∑ j : Fin n, if i = j then -(H i i + H i i) else 0) =
      -(H i i + H i i) := by simp
  simp_rw [hDiag] at h
  have hswap : ∑ i, ∑ j, T j i = ∑ i, ∑ j, T i j := Finset.sum_comm
  rw [hswap, Finset.sum_neg_distrib, Finset.sum_add_distrib] at h
  change (∑ i, ∑ j, T i j) = _
  calc
    (∑ i, ∑ j, T i j) = (1 / 2 : ℝ) • ((∑ i, ∑ j, T i j) + ∑ i, ∑ j, T i j) := by
      module
    _ = _ := by rw [h]; module

/-- Differentiate the contraction using an orthonormal frame on a neighborhood.
The two tangent-slot terms cancel by metric compatibility. -/
private theorem differentiate_frame (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L)
    (C : Connection B) (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (hc : CliffordProductRule L C cl) (D : Section B → Section B)
    (hD : HasFrameFormula g C cl D) (s : Section B) (p : M) :
    (D (D s)).val p = cliffordTrace g p (cl p)
      (RoughData.derivativeAt L C (RoughData.sectionDerivative C s) p) := by
  classical
  obtain ⟨U, hU, hp, ⟨f⟩⟩ :=
    SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S) p
  obtain ⟨f, hf⟩ := Geo0702.Core.Frames.localOrthonormalFrame g f
  let x : U := ⟨p, hp⟩
  let b := f.basis x
  obtain ⟨e, he⟩ := P202.Geometry.ConnectionForms.local_frame_representative (tangentBundle S) f x
  have he' (j : Fin n) : (e j).val p = b j := by
    rw [(he j).self_of_nhds, totalSection_of_mem _ _ hp]
    exact (f.basis_eq x j).symm
  choose t ht htCov using fun j => cliffordSection L C cl hc (e j) (C.cov (e j) s)
  have hgerm : ∀ᶠ q in 𝓝 p, (D s).val q = (∑ j, t j).val q := by
    have hE : ∀ᶠ q in 𝓝 p, ∀ j, (e j).val q = totalSection (f.section_ j) q :=
      Filter.eventually_all.mpr he
    filter_upwards [hU.mem_nhds hp, hE] with q hq hEq
    rw [hD s q (f.basis ⟨q, hq⟩) (hf ⟨q, hq⟩).1]
    simp only [Submodule.coe_sum, Finset.sum_apply, ht, frameExpression]
    apply Finset.sum_congr rfl
    intro j _
    rw [← pointDerivative_global B C, hEq j, totalSection_of_mem _ _ hq,
      ← f.basis_eq]
  have hder (X : Field S) :
      (C.cov X (D s)).val p =
        ∑ j, cl p (b j)
          (RoughData.derivativeAt L C (RoughData.sectionDerivative C s) p (X.val p) (b j)) := by
    let A (i j : Fin n) := b.repr ((L.cov X (e j)).val p) i
    have hs (i j : Fin n) : A i j = -A j i := by
      let c : ℝ := if i = j then 1 else 0
      let F := fun q => pairing g q ((e i).val q) ((e j).val q)
      have hF : (fun _ => c) =ᶠ[𝓝 p] F := by
        filter_upwards [hU.mem_nhds hp, he i, he j] with q hq hi hj
        change c = g.form q ((e i).val q) ((e j).val q)
        rw [hi, hj, totalSection_of_mem _ _ hq, totalSection_of_mem _ _ hq,
          ← f.basis_eq, ← f.basis_eq, (hf ⟨q, hq⟩).1]
      let const : GlobalSmooth S := algebraMap ℝ (GlobalSmooth S) c
      have hzero : scalarDerivative S F p (X.val p) = 0 := by
        rw [P202.Geometry.ConnectionForms.scalarDerivative_representative F const p hF,
          AlgHom.commutes]
        exact SmoothManifolds.derivation_kills_constants (germEvaluation S p) (X.val p) c
      have hmet := hL.2 X (e i) (e j) p
      change scalarDerivative S F p (X.val p) = _ at hmet
      rw [hzero, he', he'] at hmet
      have hRepr (z : TangentSpace S p) (j : Fin n) :=
        P202.Geometry.RicciScalarBianchi.orthonormal_repr g p b (hf x).1 z j
      change b.repr _ i = -(b.repr _ j)
      rw [hRepr, hRepr]
      change 0 = g.form p ((L.cov X (e i)).val p) (b j) +
        g.form p (b i) ((L.cov X (e j)).val p) at hmet
      rw [g.symmetric p ((L.cov X (e i)).val p) (b j)] at hmet
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hmet.symm)
    have hcoeff (j : Fin n) : (L.cov X (e j)).val p = ∑ i, A i j • b i :=
      (b.sum_repr ((L.cov X (e j)).val p)).symm
    let first := pointDerivative C s.val p
    have hcancel :
        (∑ j, cl p ((L.cov X (e j)).val p) (first (b j))) +
          (∑ j, cl p (b j) (first ((L.cov X (e j)).val p))) = 0 := by
      simp only [hcoeff, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      have hswap :
          (∑ j, ∑ i, A i j • cl p (b i) (first (b j))) =
          ∑ i, ∑ j, A i j • cl p (b i) (first (b j)) := Finset.sum_comm
      rw [hswap]
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro i _
      rw [hs j i, neg_smul, neg_add_cancel]
    rw [locality_section B C X _ _ p hgerm, map_sum]
    change ((∑ j, C.cov X (t j) : Section B) : (q : M) → E q) p = _
    simp only [Submodule.coe_sum, Finset.sum_apply, htCov, he',
      Finset.sum_add_distrib]
    have hH (j : Fin n) :
        RoughData.derivativeAt L C (RoughData.sectionDerivative C s) p (X.val p) (b j) =
        (C.cov X (C.cov (e j) s)).val p - first ((L.cov X (e j)).val p) := by
      rw [← he' j, hessian_apply, pointDerivative_global B C]
    simp_rw [hH, map_sub, Finset.sum_sub_distrib]
    have heval (j : Fin n) : (C.cov (e j) s).val p = first (b j) := by
      rw [← he' j, pointDerivative_global B C]
    rw [show (∑ j, cl p ((L.cov X (e j)).val p) ((C.cov (e j) s).val p)) =
      ∑ j, cl p ((L.cov X (e j)).val p) (first (b j)) by simp_rw [heval]]
    rw [eq_neg_of_add_eq_zero_left hcancel]
    abel
  rw [hD (D s) p b (hf x).1, cliffordTrace_eq g p _ _ b (hf x).1]
  unfold frameExpression
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_sum]
  apply congrArg (cl p (b i))
  rw [← he' i, pointDerivative_global B C, hder]

theorem formula_conditional : Formula.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B g L C cl D hL hcl hc hD s p b e hb he
  classical
  let H := RoughData.derivativeAt L C (RoughData.sectionDerivative C s) p
  rw [differentiate_frame g L hL C cl hc D hD s p, cliffordTrace_eq g p _ _ b hb]
  have hd (i : Fin n) (z : E p) : cl p (b i) (cl p (b i) z) = -z := by
    rw [hcl p (b i), hb, ite_eq_left rfl, neg_one_smul]
  have ho (i j : Fin n) (hij : i ≠ j) (z : E p) :
      cl p (b j) (cl p (b i) z) = -cl p (b i) (cl p (b j) z) := by
    have hs := hcl p (b i + b j) z
    let G : LinearMap.BilinForm ℝ (TangentSpace S p) := g.form p
    have hb' : ∀ i j, G (b i) (b j) = if i = j then 1 else 0 := hb
    have hnorm : G (b i + b j) (b i + b j) = 1 + 1 := by
      simp only [map_add, LinearMap.add_apply, hb', ite_true,
        ite_eq_right hij, ite_eq_right hij.symm, zero_add, add_zero]
    change _ = -G (b i + b j) (b i + b j) • z at hs
    rw [hnorm] at hs
    simp only [map_add, LinearMap.add_apply, hd] at hs
    have hh : -(1 + 1 : ℝ) • z = -z + -z := by module
    rw [hh] at hs
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (-z + ((cl p) (b j)) (((cl p) (b i)) z) +
        (((cl p) (b i)) (((cl p) (b j)) z) + -z)) + (z + z) := by abel
      _ = 0 := by rw [hs]; abel
  change (∑ i, ∑ j, cl p (b i) (cl p (b j) (H (b i) (b j)))) = _
  rw [contraction_split (fun i => cl p (b i)) (fun i j => H (b i) (b j)) hd ho]
  have hr : RoughData.roughLaplacian g L C s p = -(∑ i, H (b i) (b i)) := by
    unfold RoughData.roughLaplacian RoughData.connectionCodifferential
    rw [Geo0702.bundleMetricTrace_orthonormal g p _ b hb]
  rw [hr]
  have hskew (i j : Fin n) :
      H (b i) (b j) - H (b j) (b i) = (Geo0702.BundleData.bundleCurvature C (e i) (e j) s).val p := by
    rw [← he i, ← he j]
    exact hessian_skew g L hL C s p (e i) (e j)
  simp_rw [hskew]

/-- Contract a smooth covariant derivative against Clifford multiplication.
Local orthonormal frames and their smooth germ representatives certify smoothness. -/
private theorem existsFrameOperator (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (hc : CliffordProductRule L C cl) :
    ∃ D : Section B → Section B, HasFrameFormula g C cl D := by
  classical
  let contraction (s : Section B) (p : M) :=
    RoughData.metricTrace g p
      (LinearMap.mk₂ ℝ (fun v w => cl p v (pointDerivative C s.val p w))
        (by intros; simp only [map_add, LinearMap.add_apply])
        (by intros; simp only [map_smul, LinearMap.smul_apply])
        (by intros; simp only [map_add])
        (by intros; simp only [map_smul]))
  have hFrame (s : Section B) (p : M) (b : Module.Basis (Fin n) ℝ (TangentSpace S p))
      (hb : IsOrthonormal g b) : contraction s p = frameExpression C cl s.val p b := by
    exact Geo0702.bundleMetricTrace_orthonormal g p _ b hb
  have hSmooth (s : Section B) : SmoothManifolds.SectionExtensionData.SmoothSection B (contraction s) := by
    intro p
    obtain ⟨U, hU, hp, ⟨f⟩⟩ :=
      SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S) p
    obtain ⟨f, hf⟩ := Geo0702.Core.Frames.localOrthonormalFrame g f
    obtain ⟨e, he⟩ := P202.Geometry.ConnectionForms.local_frame_representative
      (tangentBundle S) f ⟨p, hp⟩
    choose t ht _ using fun j => cliffordSection L C cl hc (e j) (C.cov (e j) s)
    let T : Section B := ∑ j, t j
    apply section_smoothAt_congr B (T.property p)
    have hE : ∀ᶠ q in 𝓝 p, ∀ j, (e j).val q = totalSection (f.section_ j) q :=
      Filter.eventually_all.mpr he
    filter_upwards [hU.mem_nhds hp, hE] with q hq hEq
    rw [hFrame s q (f.basis ⟨q, hq⟩) (hf ⟨q, hq⟩).1]
    change ((∑ j, t j : Section B) : (q : M) → E q) q = _
    simp only [Submodule.coe_sum, Finset.sum_apply, ht, frameExpression]
    apply Finset.sum_congr rfl
    intro j _
    rw [← pointDerivative_global B C, hEq j, totalSection_of_mem _ _ hq, ← f.basis_eq]
  exact ⟨fun s => ⟨contraction s, hSmooth s⟩, hFrame⟩

end Formula

open Geo0702.Spin.SpinorBundleSpec
open Specs.Geo0702.Core.Principal
open scoped InnerProductSpace

open private markedFrame_isometry from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Spinors

theorem forSpinStructure_conditional : ForSpinStructure.{u} := by
  classical
  intro n m M Q _ _ S K D g o F P _ hdim L hL
  letI := F.frames.topology
  obtain ⟨algebraRep, hAlgebraRep, R, hR, e, A, ρ, hρ, α, omega, hOmega, J, Herm, rep, cl, C,
    hrep, hJ, hHerm, hcl, hLocal, hMoving, hConnection, _, hProduct⟩ :=
    Geo0702.Spin.SpinConnection.metricSpinConnection F P hdim L hL
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  refine ⟨algebraRep, hAlgebraRep, R, hR, e, A, ρ, hρ, α, omega, hOmega, J, Herm, rep, cl, C,
    hrep, hJ, hHerm, hcl, hLocal, hMoving, hConnection, ?_⟩
  obtain ⟨op, hFrame⟩ := existsFrameOperator g L C cl hProduct
  refine ⟨op, hFrame, formula_conditional g L C cl op hL ?_ hProduct hFrame⟩
  intro x v ψ
  let B := P.val.bundle.toPrincipalBundle
  obtain ⟨chart, _, hx⟩ := B.covers x
  let p := chart.section ⟨x, hx⟩
  have hp : B.proj p = x := chart.section_proj ⟨x, hx⟩
  obtain ⟨χ, rfl⟩ := (rep x p hp).surjective ψ
  let z := (markedFrame F P p hp).symm v
  have hg := markedFrame_isometry F P p hp z z
  change g.form x ((markedFrame F P p hp) z) ((markedFrame F P p hp) z) = _ at hg
  rw [LinearEquiv.apply_symm_apply] at hg
  simp only [hcl, ← map_smul]
  apply congrArg (rep x p hp)
  apply ULift.ext
  have hs := congrArg algebraRep (Geo0702.Spin.ι_square n z)
  rw [map_mul, hAlgebraRep, algebraRep.commutes] at hs
  have hs' := LinearMap.congr_fun hs χ.down
  change Geo0702.Spin.SpinModuleSpec.action n m z
      (Geo0702.Spin.SpinModuleSpec.action n m z χ.down) = (-g.form x v v) • χ.down
  rw [hg]
  exact hs'

end Geo0702.Spin.DiracSquare

universe v8_closure_bf5d86ced151b007_u0 v8_closure_bf5d86ced151b007_u1 v8_closure_bf5d86ced151b007_u2
theorem _root_.«Geo0702».«Spin».«DiracSquare».«forSpinStructure» : _root_.«Specs».«Geo0702».«Spin».«DiracSquare».«ForSpinStructure».{v8_closure_bf5d86ced151b007_u0} :=
  @_root_.«Geo0702».«Spin».«DiracSquare».«forSpinStructure_conditional».{v8_closure_bf5d86ced151b007_u0}
theorem _root_.«Geo0702».«Spin».«DiracSquare».«formula» : _root_.«Specs».«Geo0702».«Spin».«DiracSquare».«Formula».{v8_closure_bf5d86ced151b007_u0, v8_closure_bf5d86ced151b007_u1, v8_closure_bf5d86ced151b007_u2} :=
  @_root_.«Geo0702».«Spin».«DiracSquare».«formula_conditional».{v8_closure_bf5d86ced151b007_u0, v8_closure_bf5d86ced151b007_u1, v8_closure_bf5d86ced151b007_u2}
