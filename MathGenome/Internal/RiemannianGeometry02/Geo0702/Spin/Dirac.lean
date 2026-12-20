import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Dirac
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Spinors
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Clifford
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConnectionForms
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinConnection
set_option autoImplicit false
noncomputable section

namespace Geo0702.Spin.Dirac

open Set Bundle Filter
open scoped Topology InnerProductSpace
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData
  _root_.SmoothManifolds.SectionExtension
open P202.MetricData P202.ConnectionData P202.ScalarData
open P202.Geometry.ConnectionForms (pointDerivative_congr exists_section_representative
  covOn_smooth covOn_pointDerivative pointDerivative_add_section pointDerivative_smul_section
  pointDerivative_leibniz pointDerivative_global section_evaluation_surjective)
open Geo0702.BundleData Geo0702.CliffordSpec Geo0702.SpinStructureData
open Geo0702.Spin.SpinorBundleSpec
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Spin.Dirac

universe u v w

section Operator

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E}

private theorem repr_eq_metric (g : RiemannianMetric S) {x : M}
    {b : Module.Basis (Fin n) ℝ (TangentSpace S x)} (hb : IsOrthonormal g b)
    (v : TangentSpace S x) (i : Fin n) : b.repr v i = g.form x v (b i) := by
  classical
  let L := (Finsupp.lapply i).comp b.repr.toLinearMap
  let R := (g.form x).flip (b i)
  have h : L = R := b.ext fun j => by
    change b.repr (b j) i = g.form x (b j) (b i)
    rw [Module.Basis.repr_self_apply, hb j i]
  exact LinearMap.congr_fun h v

private theorem contraction_invariant (g : RiemannianMetric S) {x : M}
    {b e : Module.Basis (Fin n) ℝ (TangentSpace S x)}
    (hb : IsOrthonormal g b) (he : IsOrthonormal g e)
    (c : TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (d : TangentSpace S x →ₗ[ℝ] E x) :
    (∑ i, c (b i) (d (b i))) = ∑ i, c (e i) (d (e i)) := by
  classical
  calc
    (∑ i, c (b i) (d (b i))) =
        ∑ i, ∑ j, e.repr (b i) j • c (b i) (d (e j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← congrArg d (e.sum_repr (b i))]
      simp only [map_sum, map_smul]
    _ = ∑ j, ∑ i, b.repr (e j) i • c (b i) (d (e j)) := by
      rw [Finset.sum_comm]
      simp only [repr_eq_metric g hb, repr_eq_metric g he]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [g.symmetric x (b i) (e j)]
    _ = ∑ j, c (e j) (d (e j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← congrArg c (b.sum_repr (e j))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

private theorem orthonormal_neighborhood (g : RiemannianMetric S) (x : M) :
    ∃ (U : Set M) (hU : IsOpen U), x ∈ U ∧
      ∃ b : LocalFrame (tangentBundle S) U hU, ∀ y : U, IsOrthonormal g (b.basis y) := by
  obtain ⟨U, hU, hx, ⟨b⟩⟩ :=
    _root_.SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S) x
  obtain ⟨e, he⟩ := Geo0702.Core.Frames.localOrthonormalFrame g b
  exact ⟨U, hU, hx, e, fun y => (he y).1⟩

private def chosenBasis (g : RiemannianMetric S) (x : M) :
    {b : Module.Basis (Fin n) ℝ (TangentSpace S x) // IsOrthonormal g b} := by
  apply Classical.choice
  obtain ⟨U, hU, hx, b, hb⟩ := orthonormal_neighborhood g x
  exact ⟨⟨b.basis ⟨x, hx⟩, hb ⟨x, hx⟩⟩⟩

private def contraction (g : RiemannianMetric S) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)) (s : ∀ x, E x) (x : M) : E x :=
  frameExpression C cl s x (chosenBasis g x).val

private theorem contraction_eq (g : RiemannianMetric S) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)) (s : ∀ x, E x) {x : M}
    {b : Module.Basis (Fin n) ℝ (TangentSpace S x)} (hb : IsOrthonormal g b) :
    contraction g C cl s x = frameExpression C cl s x b :=
  contraction_invariant g (chosenBasis g x).property hb _ _

private theorem contraction_germ (g : RiemannianMetric S) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    {s t : ∀ x, E x} {x : M}
    (hs : ∃ z : Section B, ∀ᶠ y in 𝓝 x, z.val y = s y)
    (hst : ∀ᶠ y in 𝓝 x, s y = t y) :
    contraction g C cl s x = contraction g C cl t x := by
  unfold contraction frameExpression
  have h : pointDerivative C s x = pointDerivative C t x :=
    pointDerivative_congr B C s t x hs hst
  rw [h]

private def globalAction (g : RiemannianMetric S) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (hc : SmoothClifford (B := B) cl) (s : Section B) : Section B := by
  classical
  refine ⟨contraction g C cl s.val, fun x => ?_⟩
  obtain ⟨U, hU, hx, b, hb⟩ := orthonormal_neighborhood g x
  let t : LocalSection B U hU := ⟨fun y => s.val y.val,
    (_root_.SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ _ U hU).mp
      (fun p _ => s.property p)⟩
  let X (i : Fin n) : LocalSection (tangentBundle S) U hU := ⟨b.section_ i, b.smooth i⟩
  let t' (i : Fin n) : LocalSection B U hU :=
    ⟨covOn C U hU (X i) t, covOn_smooth B C U hU (X i) t⟩
  choose z hz using fun i : Fin n => hc U hU (X i) (t' i)
  choose w hw using fun i : Fin n => exists_section_representative B U hU
    (totalSection (z i).val) (totalSection_smooth B hU _ (z i).property) x hx
  have hsum : (∑ i, w i : Section B).val = fun y => ∑ i, (w i).val y := by
    rw [Submodule.coe_sum]
    exact funext (fun y => Finset.sum_apply y _ _)
  apply section_smoothAt_congr B ((∑ i, w i : Section B).property x)
  filter_upwards [hU.mem_nhds hx, Filter.eventually_all.mpr hw] with y hy hwy
  rw [hsum]
  change (∑ i, (w i).val y) = contraction g C cl s.val y
  rw [contraction_eq g C cl _ (hb ⟨y, hy⟩)]
  unfold frameExpression
  apply Finset.sum_congr rfl
  intro i _
  rw [hwy i, totalSection_of_mem _ y hy, hz i]
  change cl y (b.section_ i ⟨y, hy⟩) (covOn C U hU (X i) t ⟨y, hy⟩) = _
  have hi : covOn C U hU (X i) t ⟨y, hy⟩ =
      pointDerivative C (totalSection t.val) y (b.section_ i ⟨y, hy⟩) :=
    covOn_pointDerivative B C (X i) t ⟨y, hy⟩
  rw [hi]
  change cl y (b.section_ i ⟨y, hy⟩)
    (pointDerivative C (totalSection t.val) y (b.section_ i ⟨y, hy⟩)) = _
  have heq : ∀ᶠ q in 𝓝 y, s.val q = totalSection t.val q := by
    filter_upwards [hU.mem_nhds hy] with q hq
    rw [totalSection_of_mem _ q hq]
  have hd : pointDerivative C s.val y = pointDerivative C (totalSection t.val) y :=
    pointDerivative_congr B C s.val _ y ⟨s, Eventually.of_forall (fun _ => rfl)⟩ heq
  rw [← hd, b.basis_eq]

private def localAction (g : RiemannianMetric S) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (hc : SmoothClifford (B := B) cl) (U : Set M) (hU : IsOpen U)
    (s : LocalSection B U hU) : LocalSection B U hU := by
  refine ⟨fun x => contraction g C cl (totalSection s.val) x.val, ?_⟩
  apply (_root_.SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _
    (fun x => (⟨x, contraction g C cl (totalSection s.val) x⟩ :
      TotalSpace (Euclidean (k + k)) E)) U hU).mp
  intro x hx
  obtain ⟨t, ht⟩ := exists_section_representative B U hU
    (totalSection s.val) (totalSection_smooth B hU _ s.property) x hx
  apply section_smoothAt_congr B ((globalAction g C cl hc t).property x)
  filter_upwards [ht.eventually_nhds] with y hy
  exact contraction_germ g C cl ⟨t, Eventually.of_forall (fun _ => rfl)⟩ hy

private def linearAction (g : RiemannianMetric S) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (hc : SmoothClifford (B := B) cl) : Section B →ₗ[ℝ] Section B where
  toFun := globalAction g C cl hc
  map_add' s t := by
    apply Subtype.ext
    funext x
    change contraction g C cl (s + t).val x =
      contraction g C cl s.val x + contraction g C cl t.val x
    simp only [contraction, frameExpression, pointDerivative_add_section B C, map_add,
      Finset.sum_add_distrib]
  map_smul' r s := by
    apply Subtype.ext
    funext x
    change contraction g C cl (r • s).val x = r • contraction g C cl s.val x
    simp only [contraction, frameExpression, pointDerivative_smul_section B C, map_smul,
      Finset.smul_sum]

private theorem derivative_mulI (J : ComplexStructure B) (C : Connection B)
    (hC : IsComplexConnection J C) (s : Section B) (x : M) (v : TangentSpace S x) :
    pointDerivative C (Geo0702.BundleData.ComplexStructure.mulISection J s).val x v = J.mulI x (pointDerivative C s.val x v) := by
  obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle S) x v
  rw [← hX, pointDerivative_global B C, pointDerivative_global B C, hC]
  rfl

private def symbolMap (g : RiemannianMetric S)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)) (x : M) :
    Module.Dual ℝ (TangentSpace S x) →ₗ[ℝ] Module.End ℝ (E x) :=
  (cl x).comp (musical g x).symm.toLinearMap

private theorem sharp_expansion (g : RiemannianMetric S) {x : M}
    {b : Module.Basis (Fin n) ℝ (TangentSpace S x)} (hb : IsOrthonormal g b)
    (ξ : Module.Dual ℝ (TangentSpace S x)) :
    (∑ i, ξ (b i) • b i) = (musical g x).symm ξ := by
  have hm (v : TangentSpace S x) : g.form x ((musical g x).symm ξ) v = ξ v :=
    congrArg (fun t : Module.Dual ℝ (TangentSpace S x) => t v)
      ((musical g x).apply_symm_apply ξ)
  simpa only [repr_eq_metric g hb, hm] using b.sum_repr ((musical g x).symm ξ)

private theorem contraction_leibniz (g : RiemannianMetric S) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (s : Section B) (f : GlobalSmooth S) (x : M) :
    contraction g C cl (mulSection f s).val x - f.val x • contraction g C cl s.val x =
      symbolMap g cl x (scalarDerivative S f.val x) (s.val x) := by
  let b := chosenBasis g x
  have h := sharp_expansion g b.property (scalarDerivative S f.val x)
  change (∑ i, cl x (b.val i) (pointDerivative C (mulSection f s).val x (b.val i))) -
    f.val x • (∑ i, cl x (b.val i) (pointDerivative C s.val x (b.val i))) = _
  simp only [pointDerivative_leibniz B C, map_add, map_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, add_sub_cancel_right]
  change (∑ i, scalarDerivative S f.val x (b.val i) • cl x (b.val i) (s.val x)) =
    cl x ((musical g x).symm (scalarDerivative S f.val x)) (s.val x)
  rw [← h, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]

private theorem symbol_isUnit (g : RiemannianMetric S)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (hsq : ∀ x v, cl x v * cl x v = (-g.form x v v) • (1 : Module.End ℝ (E x)))
    (x : M) (ξ : Module.Dual ℝ (TangentSpace S x)) (hξ : ξ ≠ 0) :
    IsUnit (symbolMap g cl x ξ) := by
  let v := (musical g x).symm ξ
  have hv : v ≠ 0 := fun h => hξ ((musical g x).symm.injective (h.trans (map_zero _).symm))
  have ha : -g.form x v v ≠ 0 := neg_ne_zero.mpr (ne_of_gt (g.positive x v hv))
  let A := cl x v
  let T := (-g.form x v v)⁻¹ • A
  have hAT : A * T = 1 := by
    dsimp only [T]
    rw [mul_smul_comm, hsq, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hTA : T * A = 1 := by
    dsimp only [T]
    rw [smul_mul_assoc, hsq, smul_smul, inv_mul_cancel₀ ha, one_smul]
  exact ⟨⟨A, T, hAT, hTA⟩, rfl⟩

private def makeOperator (g : RiemannianMetric S) (J : ComplexStructure B) (C : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (hc : SmoothClifford (B := B) cl) (hC : IsComplexConnection J C)
    (hI : ∀ x v ψ, cl x v (J.mulI x ψ) = J.mulI x (cl x v ψ))
    (hsq : ∀ x v, cl x v * cl x v = (-g.form x v v) • (1 : Module.End ℝ (E x))) :
    DiracOperator g J C cl where
  operator := linearAction g C cl hc
  complex_linear s := by
    apply Subtype.ext
    funext x
    change contraction g C cl (Geo0702.BundleData.ComplexStructure.mulISection J s).val x =
      J.mulI x (contraction g C cl s.val x)
    simp only [contraction, frameExpression, derivative_mulI J C hC, hI, map_sum]
  in_frame s _ _ hb := contraction_eq g C cl s.val hb
  localOperator := localAction g C cl hc
  local_formula _ _ _ _ _ hb := contraction_eq g C cl _ hb
  restriction U hU s t ht x := by
    change contraction g C cl (totalSection t.val) x.val = contraction g C cl s.val x.val
    symm
    apply contraction_germ g C cl ⟨s, Eventually.of_forall (fun _ => rfl)⟩
    filter_upwards [hU.mem_nhds x.property] with y hy
    rw [totalSection_of_mem _ y hy, ht ⟨y, hy⟩]
  symbol := symbolMap g cl
  symbol_eq _ _ := rfl
  symbol_complex_linear x ξ ψ := hI x ((musical g x).symm ξ) ψ
  commutator f s x := contraction_leibniz g C cl s f x
  symbol_square x ξ := hsq x ((musical g x).symm ξ)
  elliptic := symbol_isUnit g cl hsq

theorem interiorFormula_conditional : InteriorFormula.{u} := by
  intro n k a M _ S ι E _ _ _ B g C cl hc
  refine ⟨localAction g C cl hc _ _, ?_⟩
  intro s x b hb
  exact contraction_eq g C cl _ hb

end Operator



open private markedFrame_isometry from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Spinors

set_option maxHeartbeats 1600000 in
set_option linter.style.haveILetI false in
theorem construction_conditional
    (metricSpin : Specs.Geo0702.Spin.SpinConnection.MetricSpinConnection.{u}) :
    Specs.Geo0702.Spin.Dirac.Construction.{u} := by
  intro n m M Q _ _ S K D g o F P _hn hdim nabla hnabla
  letI := F.frames.topology
  have h := metricSpin F P hdim nabla hnabla
  obtain ⟨algebraRep, halg, R, hR, e, A, ρ, hρ, α, ω, hω, h⟩ := h
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  obtain ⟨J, H, rep, cl, C, hrep, hJ, hH, hcl, hlocal, hmoving, hHerm, _hformula, hcompat⟩ := h
  refine ⟨algebraRep, halg, R, hR, e, A, ρ, hρ, α, ω, hω,
    J, H, rep, cl, C, hrep, hJ, hH, hcl, hlocal, hmoving, hHerm, ⟨?_⟩⟩
  have hc : SmoothClifford (B := A.bundle) cl := fun U hU X s => by
    obtain ⟨t, ht, _⟩ := hcompat U hU X s
    exact ⟨t, ht⟩
  have hp₀ (x : M) : ∃ p : Q, P.val.bundle.proj p = x := by
    obtain ⟨c, _, hx⟩ := P.val.bundle.toPrincipalBundle.covers x
    exact ⟨c.section ⟨x, hx⟩, c.section_proj ⟨x, hx⟩⟩
  have hI (x : M) (v : TangentSpace S x) (ψ : A.Fiber x) :
      cl x v (J.mulI x ψ) = J.mulI x (cl x v ψ) := by
    obtain ⟨p, hp⟩ := hp₀ x
    obtain ⟨η, rfl⟩ := (rep x p hp).surjective ψ
    simp only [hJ, hcl]
    apply congrArg (rep x p hp)
    apply ULift.ext
    exact (Geo0702.Spin.SpinModuleSpec.action n m ((markedFrame F P p hp).symm v)).map_smul
      Complex.I η.down
  have hsq (x : M) (v : TangentSpace S x) :
      cl x v * cl x v = (-g.form x v v) • (1 : Module.End ℝ (A.Fiber x)) := by
    obtain ⟨p, hp⟩ := hp₀ x
    let z := (markedFrame F P p hp).symm v
    have hg := markedFrame_isometry F P p hp z z
    change g.form x (markedFrame F P p hp ((markedFrame F P p hp).symm v))
      (markedFrame F P p hp ((markedFrame F P p hp).symm v)) = _ at hg
    rw [LinearEquiv.apply_symm_apply] at hg
    have hsqModel := congrArg (fun b : Cl n => algebraRep b) (Geo0702.Spin.ι_square n z)
    have hscalar (r : ℝ) : algebraRep (algebraMap ℝ (Cl n) r) =
        r • (1 : Geo0702.Spin.SpinModuleSpec.End m) :=
      (algebraRep.commutes r).trans (Algebra.algebraMap_eq_smul_one r)
    simp only [map_mul, halg, hscalar] at hsqModel
    apply LinearMap.ext
    intro ψ
    obtain ⟨η, rfl⟩ := (rep x p hp).surjective ψ
    change cl x v (cl x v (rep x p hp η)) = (-g.form x v v) • rep x p hp η
    simp only [hcl, ← map_smul]
    apply congrArg (rep x p hp)
    apply ULift.ext
    rw [hg]
    exact LinearMap.congr_fun hsqModel η.down
  exact makeOperator g J C cl hc hHerm.1 hI hsq

end Geo0702.Spin.Dirac

universe v8_closure_3171d48812fe2387_u0
theorem _root_.«Geo0702».«Spin».«Dirac».«construction» : _root_.«Specs».«Geo0702».«Spin».«Dirac».«Construction».{v8_closure_3171d48812fe2387_u0} :=
  @_root_.«Geo0702».«Spin».«Dirac».«construction_conditional».{v8_closure_3171d48812fe2387_u0} (@_root_.«Geo0702».«Spin».«SpinConnection».«metricSpinConnection».{v8_closure_3171d48812fe2387_u0})
theorem _root_.«Geo0702».«Spin».«Dirac».«interiorFormula» : _root_.«Specs».«Geo0702».«Spin».«Dirac».«InteriorFormula».{v8_closure_3171d48812fe2387_u0} :=
  @_root_.«Geo0702».«Spin».«Dirac».«interiorFormula_conditional».{v8_closure_3171d48812fe2387_u0}
