import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Compactness.CompleteContinuity
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14ReflexiveExamples
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSmoothTransfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantQuantization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantExcision

noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm
open scoped InnerProductSpace
variable {G : Type} [Group G]
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open ContinuousLinearMap hiding IsFredholm
omit [CompleteSpace E] in
lemma mem_weight {a : E ≃ₗᵢ[ℂ] E} {z : ℂ} {x : E} :
    x ∈ weight a z ↔ a x = z • x := by
  change a x - z • x = 0 ↔ _
  exact sub_eq_zero

omit [CompleteSpace E] [CompleteSpace F] in
lemma Intertwines.maps {A : Action G E} {B : Action G F} {T : E →L[ℂ] F}
    (h : Intertwines A B T) (g : G) (z : ℂ) :
    ∀ x ∈ weight (A g) z, T x ∈ weight (B g) z := by
  intro x hx
  rw [mem_weight, ← h, mem_weight.mp hx, map_smul]

section
variable (U : Submodule ℂ E) (V : Submodule ℂ F) [CompleteSpace U] [CompleteSpace V]
  (T : E →L[ℂ] F)

def block : U →L[ℂ] V :=
  V.orthogonalProjectionOnto.comp (T.comp U.subtypeL)

lemma block_adj : (block U V T).adjoint = block V U T.adjoint := by
  simp only [block, adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto]
  rfl

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace U] in
lemma block_val (h : ∀ x ∈ U, T x ∈ V) (x : U) :
    (block U V T x : F) = T x :=
  Submodule.starProjection_eq_self_iff.mpr (h x x.property)

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace U] in
lemma block_ker (h : ∀ x ∈ U, T x ∈ V) :
    (block U V T).ker = (T.comp U.subtypeL).ker := by
  ext x
  change block U V T x = 0 ↔ T x = 0
  rw [← Subtype.coe_inj, block_val U V T h]
  rfl

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace U] in
lemma finite_part (hf : IsFredholm T) :
    FiniteDimensional ℂ (T.comp U.subtypeL).ker := by
  have := hf.2.1
  let f : (T.comp U.subtypeL).ker →ₗ[ℂ] T.ker :=
    (U.subtype.comp (T.comp U.subtypeL).ker.subtype).codRestrict T.ker fun x => x.property
  exact FiniteDimensional.of_injective f fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun v : T.ker => (v : E)) h))

lemma block_fredholm (hf : IsFredholm T)
    (h : ∀ x ∈ U, T x ∈ V) (k : ∀ y ∈ V, T.adjoint y ∈ U) :
    IsFredholm (block U V T) := by
  have hr : ((block U V T).range : Set V) = Subtype.val ⁻¹' (T.range : Set F) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,(block_val U V T h x).symm⟩
    · rintro ⟨x,hx⟩
      refine ⟨U.orthogonalProjectionOnto x, ?_⟩
      change T x = (y : F) at hx
      change block U V T _ = y
      apply ext_inner_right ℂ
      intro v
      rw [Submodule.coe_inner, block_val U V T h, Submodule.coe_inner, ← hx,
          ← adjoint_inner_right, ← adjoint_inner_right]
      exact (sub_eq_zero.mp (by
        rw [← inner_sub_left]
        exact Submodule.starProjection_inner_eq_zero x _ (k v v.property))).symm
  have hc : IsClosed ((block U V T).range : Set V) := by
    rw [hr]
    exact hf.1.preimage continuous_subtype_val
  refine ⟨hc, ?_, ?_⟩
  · rw [block_ker U V T h]
    exact finite_part U T hf
  · have : FiniteDimensional ℂ (block U V T).adjoint.ker := by
      rw [block_adj, block_ker V U _ k]
      exact finite_part V _ hf.adjoint
    exact (cokernelEquivAdjointKer _ hc).symm.finiteDimensional
end

lemma block_index {A : Action G E} {B : Action G F} {T : E →L[ℂ] F}
    (hf : IsFredholm T) (h : Intertwines A B T) (g : G) (z : ℂ) :
    index A B T hf h g z =
    (block (weight (A g) z) (weight (B g) z) T).toLinearMap.index := by
  have hb := block_fredholm _ _ T hf (h.maps g z) (h.adjoint.maps g z)
  rw [← fredholmIndex_eq_native _ hb]
  unfold fredholmIndex
  rw [(cokernelEquivAdjointKer _ hb.1).finrank_eq, block_adj,
    block_ker _ _ _ (h.maps g z), block_ker _ _ _ (h.adjoint.maps g z)]
  rfl

theorem path (G E F : Type) [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    pathInvariant (G := G) (E := E) (F := F) := by
  intro A B X _ _ T hc hf h x y
  funext g z
  rw [block_index, block_index]
  let R t := block (weight (A g) z) (weight (B g) z) (T t)
  have cr : Continuous R := continuous_const.clm_comp (hc.clm_comp continuous_const)
  have ci : Continuous (fun t => (R t).toLinearMap.index) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hr := block_fredholm _ _ _ (hf t) ((h t).maps g z) ((h t).adjoint.maps g z)
    exact hr.to_native.index_continuousAt.comp (f := R) (x := t) cr.continuousAt
  exact isPreconnected_univ.constant ci.continuousOn (Set.mem_univ x) (Set.mem_univ y)

theorem perturbation (G E F : Type) [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    compactInvariant (G := G) (E := E) (F := F) := by
  intro A B T K hf ht hk hc
  let R (t : ℂ) := T + t • K
  have fr (t : ℂ) : IsFredholm (R t) :=
    hf.add_compact (K := t • K) (ExpandedFA.Compactness.compact_smul t _ hc)
  have er (t : ℂ) : Intertwines A B (R t) := by
    intro g x
    simp [R, ht g x, hk g x]
  have e : Intertwines A B (T + K) := by simpa [R] using er 1
  refine ⟨hf.add_compact hc, e, ?_⟩
  have eq := path G E F A B R (by unfold R; fun_prop) fr er 1 0
  unfold index at eq ⊢
  unfold R at eq
  rw [one_smul, zero_smul, add_zero] at eq
  exact eq

theorem restrict (G E F : Type) [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    restriction (G := G) (E := E) (F := F) := by
  intro A B T hf h H _ i
  exact ⟨fun g => h (i g), rfl⟩

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma sum_adj (T : E →L[ℂ] F) (S : H →L[ℂ] K) :
    (sumMap T S).adjoint = sumMap T.adjoint S.adjoint := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left]
  change inner ℂ x.fst (T y.fst) + inner ℂ x.snd (S y.snd) =
    inner ℂ (T.adjoint x.fst) y.fst + inner ℂ (S.adjoint x.snd) y.snd
  rw [adjoint_inner_left, adjoint_inner_left]

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] [CompleteSpace K] in
lemma sum_mult (T : E →L[ℂ] F) (S : H →L[ℂ] K) (ht : IsFredholm T) (hs : IsFredholm S)
    (A : Action G E) (C : Action G H) (g : G) (z : ℂ) :
    multiplicity (sumMap T S) (sumAction A C g) z =
      multiplicity T (A g) z + multiplicity S (C g) z := by
  let P := (T.comp (weight (A g) z).subtypeL).ker
  let Q := (S.comp (weight (C g) z).subtypeL).ker
  let R := ((sumMap T S).comp (weight (sumAction A C g) z).subtypeL).ker
  let e : R ≃ₗ[ℂ] P × Q := {
    toFun x :=
      (⟨⟨x.val.val.fst, mem_weight.mpr (congrArg WithLp.fst (mem_weight.mp x.val.property))⟩,
        congrArg WithLp.fst (show sumMap T S x.val.val = 0 from x.property)⟩,
       ⟨⟨x.val.val.snd, mem_weight.mpr (congrArg WithLp.snd (mem_weight.mp x.val.property))⟩,
        congrArg WithLp.snd (show sumMap T S x.val.val = 0 from x.property)⟩)
    invFun x := ⟨⟨WithLp.toLp 2 (x.1.val.val,x.2.val.val), mem_weight.mpr
      (congrArg (WithLp.toLp 2) (Prod.ext (mem_weight.mp x.1.val.property)
        (mem_weight.mp x.2.val.property)))⟩, congrArg (WithLp.toLp 2)
          (Prod.ext (show T x.1.val.val = 0 from x.1.property)
                    (show S x.2.val.val = 0 from x.2.property))⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := rfl
    right_inv _ := rfl }
  have : FiniteDimensional ℂ P := finite_part _ _ ht
  have : FiniteDimensional ℂ Q := finite_part _ _ hs
  change (Module.finrank ℂ R : ℤ) = (Module.finrank ℂ P : ℤ) + Module.finrank ℂ Q
  rw [e.finrank_eq, Module.finrank_prod, Nat.cast_add]

theorem sum_index : additive (G := G) (E := E) (F := F) (H := H) (K := K) := by
  intro A B C D T S ht hs et es
  have h : IsFredholm (sumMap T S) :=
    isFredholm_comp _ _ (isFredholm_comp _ _
      (isFredholm_of_native (WithLp.prodContinuousLinearEquiv 2 ℂ E H).isFredholm)
      (isFredholm_prodMap T S ht hs))
      (isFredholm_of_native (WithLp.prodContinuousLinearEquiv 2 ℂ F K).symm.isFredholm)
  have e : Intertwines (sumAction A C) (sumAction B D) (sumMap T S) := by
    intro g x
    exact congrArg (WithLp.toLp 2) (Prod.ext (et g x.fst) (es g x.snd))
  refine ⟨h,e,?_⟩
  funext g z
  simp only [index, Pi.add_apply, sum_adj, sum_mult T S ht hs,
    sum_mult T.adjoint S.adjoint ht.adjoint hs.adjoint]
  omega

open Module

omit [CompleteSpace E] in
lemma unitary_semisimple [FiniteDimensional ℂ E] (f : End ℂ E)
    (hi : Function.Injective f) (hu : ∀ x y, inner ℂ (f x) (f y) = inner ℂ x y) :
    f.IsSemisimple := by
  apply End.isSemisimple_iff.mpr
  intro p hp
  refine ⟨pᗮ, ?_, p.isCompl_orthogonal⟩
  have hs : Function.Surjective (f.restrict hp) :=
    LinearMap.surjective_of_injective fun _ _ h =>
      Subtype.ext (hi (congrArg (fun v : p => (v : E)) h))
  intro x hx
  apply (p.mem_orthogonal _).mpr
  intro y hy
  obtain ⟨w, hw⟩ := hs ⟨y,hy⟩
  have hw' : f w = y := congrArg (fun v : p => (v : E)) hw
  rw [← hw', hu]
  exact (p.mem_orthogonal x).mp hx w w.property

open private kernelDim from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSmoothTransfer

omit [CompleteSpace E] [CompleteSpace F] in
lemma mult_count {A : Action G E} {B : Action G F} {T : E →L[ℂ] F}
    (hf : IsFredholm T) (h : Intertwines A B T) (g : G) (z : ℂ) :
    letI : FiniteDimensional ℂ T.ker := hf.2.1
    multiplicity T (A g) z = ((kernelRep h g).charpoly.roots.count z : ℤ) := by
  have : FiniteDimensional ℂ T.ker := hf.2.1
  let f := kernelRep h g
  have hs := unitary_semisimple f (fun _ _ e => Subtype.ext
    ((A g).injective (congrArg (fun v : T.ker => (v : E)) e)))
    (fun x y => (A g).inner_map_map x y)
  change _ = (f.charpoly.roots.count z : ℤ)
  rw [Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq,
      hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  exact (kernelDim h g z).symm

omit [CompleteSpace E] [CompleteSpace F] in
lemma trace_part {A : Action G E} {B : Action G F} {T : E →L[ℂ] F}
    (hf : IsFredholm T) (h : Intertwines A B T) (g : G) :
    Function.HasFiniteSupport (fun z : ℂ => (multiplicity T (A g) z : ℂ) * z) ∧
    (∑ᶠ z : ℂ, (multiplicity T (A g) z : ℂ) * z) =
      LinearMap.trace ℂ T.ker (kernelRep h g) := by
  have : FiniteDimensional ℂ T.ker := hf.2.1
  let s := (kernelRep h g).charpoly.roots
  simp_rw [mult_count hf h g, Int.cast_natCast]
  have sub : Function.support (fun z : ℂ => (s.count z : ℂ) * z) ⊆ (s.toFinset : Set ℂ) := by
    intro z hz
    by_contra hn
    apply hz
    simp [Multiset.count_eq_zero_of_notMem (show z ∉ s by simpa using hn)]
  refine ⟨s.toFinset.finite_toSet.subset sub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ sub,
      End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  have eq := congrArg (Multiset.sumAddMonoidHom : Multiset ℂ →+ ℂ)
    s.toFinset_sum_count_nsmul_eq
  simp only [map_sum, map_nsmul] at eq
  simpa [nsmul_eq_mul, s] using eq

theorem character : characterFormula (G := G) (E := E) (F := F) := by
  intro A B T hf h g
  obtain ⟨p, hp⟩ := trace_part hf h g
  obtain ⟨q, hq⟩ := trace_part hf.adjoint h.adjoint g
  simp only [index, Int.cast_sub, sub_mul]
  rw [finsum_sub_distrib p q, hp, hq]

open MeasureTheory

theorem average : averaging (G := G) (E := E) (F := F) := by
  intro _ _ _ _ _ μ _ _ A B T hc P
  have hi : Integrable (orbit A B T) μ :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  constructor
  · intro g x
    let L := (B g).toContinuousLinearEquiv.toContinuousLinearMap
    change (∫ k, orbit A B T k ∂μ) (A g x) = L ((∫ k, orbit A B T k ∂μ) x)
    rw [integral_apply hi, integral_apply hi,
        ← L.integral_comp_comm (φ := fun k => orbit A B T k x)
          ((hc.clm_apply continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)),
        ← integral_mul_left_eq_self (μ := μ) (fun k => orbit A B T k (A g x)) g]
    apply integral_congr_ae
    filter_upwards with k
    change B (g * k) (T (A (g*k)⁻¹ (A g x))) = B g (B k (T (A k⁻¹ x)))
    rw [mul_inv_rev, map_mul, map_mul]
    change B g (B k (T (A k⁻¹ (A g⁻¹ (A g x))))) = _
    have eq : A g⁻¹ (A g x) = x := by
      change (A g⁻¹ * A g) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [eq]
  have hw (W : Submodule ℂ (E →L[ℂ] F)) (cw : IsClosed (W : Set (E →L[ℂ] F)))
      (w : ∀ g, orbit A B T g - T ∈ W) : P - T ∈ W := by
    have : CompleteSpace W := cw.completeSpace_coe
    let f (g : G) : W := ⟨_,w g⟩
    have cf : Continuous f := (hc.sub continuous_const).subtype_mk w
    have e := ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) (E := W) (Fₗ := E →L[ℂ] F) (μ := μ) W.subtypeL
      (cf.integrable_of_hasCompactSupport (.of_compactSpace _))
    change (∫ g, orbit A B T g - T ∂μ) = _ at e
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at e
    exact e.symm ▸ (show W.subtypeL (∫ g, f g ∂μ) ∈ W from Subtype.property _)
  refine ⟨hw, fun h => ?_⟩
  obtain ⟨W,cw,w⟩ := ExpandedFA.Compactness.compact_maps_form_closed_subspace
    (𝕂 := ℂ) (E := E) (F := F)
  have hk := (w _).mp (hw W cw fun g => (w _).mpr (h g))
  refine ⟨hk, fun ht => ?_⟩
  simpa using ht.add_compact (K := P - T) hk

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] [CompleteSpace K] in
lemma transfer_mult {A : Action G E} {C : Action G H}
    (T : E →L[ℂ] F) (S : H →L[ℂ] K) {a : E →L[ℂ] H} {b : H →L[ℂ] E}
    (ha : Intertwines A C a) (hb : Intertwines C A b)
    (p : ∀ x, T x = 0 → S (a x) = 0) (q : ∀ y, S y = 0 → T (b y) = 0)
    (l : ∀ x, T x = 0 → b (a x) = x) (r : ∀ y, S y = 0 → a (b y) = y)
    (g : G) (z : ℂ) :
    multiplicity T (A g) z = multiplicity S (C g) z := by
  let e : (T.comp (weight (A g) z).subtypeL).ker ≃ₗ[ℂ]
          (S.comp (weight (C g) z).subtypeL).ker := {
    toFun x := ⟨⟨a x.val.val,ha.maps g z _ x.val.property⟩,p _ x.property⟩
    invFun y := ⟨⟨b y.val.val,hb.maps g z _ y.val.property⟩,q _ y.property⟩
    map_add' x y := Subtype.ext (Subtype.ext (map_add a x.val.val y.val.val))
    map_smul' t x := Subtype.ext (Subtype.ext (map_smul a t x.val.val))
    left_inv x := Subtype.ext (Subtype.ext (l _ x.property))
    right_inv y := Subtype.ext (Subtype.ext (r _ y.property)) }
  exact congrArg Nat.cast e.finrank_eq

lemma adjoint_defect (T : E →L[ℂ] F) (c : F →L[ℂ] K) (d : K →L[ℂ] F)
    (h : ∀ x, x - d (c x) ∈ T.range) (x : F) (hx : T.adjoint x = 0) :
    c.adjoint (d.adjoint x) = x := by
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left, adjoint_inner_left]
  obtain ⟨u,hu⟩ := h y
  change T u = _ at hu
  symm
  rw [← sub_eq_zero, ← inner_sub_right, ← hu, ← adjoint_inner_left, hx, inner_zero_left]

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] [CompleteSpace K] in
lemma sends_zero {T : E →L[ℂ] F} {S : H →L[ℂ] K}
    {a : E →L[ℂ] H} {c : F →L[ℂ] K} (h : S.comp a = c.comp T)
    (x : E) (hx : T x = 0) : S (a x) = 0 := by
  change (S.comp a) x = 0
  rw [h, comp_apply, hx, map_zero]

theorem transfer_index : transfer (G := G) (E := E) (F := F) (H := H) (K := K) := by
  intro A B C D T S ht hs et es a b c d ha hb hc hd p q l r m n
  have u := congrArg ContinuousLinearMap.adjoint p.symm
  have v := congrArg ContinuousLinearMap.adjoint q.symm
  simp only [adjoint_comp] at u v
  funext g z
  unfold index
  rw [transfer_mult T S ha hb (sends_zero p) (sends_zero q) l r,
      transfer_mult T.adjoint S.adjoint hd.adjoint hc.adjoint (sends_zero v) (sends_zero u)
        (adjoint_defect T c d m) (adjoint_defect S d c n)]

end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open MeasureTheory Set Filter Topology
open scoped _root_.Manifold ContDiff

variable {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] {I : ModelWithCorners ℝ D H} [TopologicalSpace G] [ChartedSpace H G]
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable [IsManifold I ∞ G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasure μ] [FiniteDimensional ℝ V]

variable {L M : Type} [TopologicalSpace L] {J : ModelWithCorners ℝ V L}
  [TopologicalSpace M] [ChartedSpace L M] [IsManifold J ∞ M] [BoundarylessManifold J M]

lemma smooth_integral {f : G × M → W} (h : ContMDiff (I.prod J) 𝓘(ℝ,W) ∞ f) :
    ContMDiff J 𝓘(ℝ,W) ∞ (fun x => ∫ g, f (g,x) ∂μ) := by
  intro x
  let e := extChartAt J x
  have hx : e x ∈ interior e.target :=
    J.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  have hd : ContDiffOn ℝ ∞ (fun y => ∫ g, f (g,e.symm y) ∂μ) (interior e.target) := by
    refine LocalAverage.Smooth.integral (I := I) (p := fun g v => f (g,e.symm v)) ?_
      isOpen_interior
    intro g v hq
    have hc := (contMDiffOn_extChartAt_symm (I := J) (n := ∞) x).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hq)
    exact (h _).comp _ (contMDiffAt_fst.prodMk (hc.comp _ contMDiffAt_snd))
  rw [contMDiffAt_iff_source]
  exact (contMDiffAt_iff_contDiffAt.mpr
    (hd.contDiffAt (isOpen_interior.mem_nhds hx))).contMDiffWithinAt

theorem cutoff : cutoffSpec := by
  intro D H G V L M _ _ _ I _ _ _ _ _ _ _ _ _ _ J _ _ _ _ _ _ _ _ _ K U hk hu hku hinv
  let a := fun p : G × M => p.1 • p.2
  have ha : ContMDiff (I.prod J) J ∞ a := contMDiff_smul
  let sat := fun S : Set M => a '' (univ ×ˢ S)
  have compact (S : Set M) (h : IsCompact S) : IsCompact (sat S) :=
    (isCompact_univ.prod h).image ha.continuous
  have sub (S : Set M) (h : S ⊆ U) : sat S ⊆ U := by
    rintro _ ⟨⟨g,x⟩,hx,rfl⟩
    exact hinv g x (h hx.2)
  obtain ⟨P,hp,hkp,hpu⟩ := exists_compact_between (compact K hk) hu (sub K hku)
  obtain ⟨b,h1,h0,hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J
    (n := ⊤) (compact K hk).isClosed hkp
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let T : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let ν := Measure.haarMeasure T
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := T)⟩
  let c := fun p : G × M => p.1⁻¹ • p.2
  have hc : ContMDiff (I.prod J) J ∞ c :=
    ha.comp (((contMDiff_inv I ∞).comp contMDiff_fst).prodMk contMDiff_snd)
  let ψ := fun x => ∫ g : G, b (g⁻¹ • x) ∂ν
  refine ⟨ψ, sat P, smooth_integral ν (b.contMDiff.comp hc), ?_, ?_, ?_,
    compact P hp, sub P hpu, ?_, ?_⟩
  · intro x
    have ci : Continuous (fun g : G => b (g⁻¹ • x)) :=
      (b.contMDiff.continuous.comp hc.continuous).comp (continuous_id.prodMk continuous_const)
    refine ⟨integral_nonneg (fun g => (hb _).1), ?_⟩
    have e := integral_mono (μ := ν)
      (ci.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const (1 : ℝ)) (fun g => (hb _).2)
    simpa [ψ] using e
  · intro g x
    unfold ψ
    rw [← integral_mul_left_eq_self (μ := ν) (fun t : G => b (t⁻¹ • g • x)) g]
    simp only [mul_inv_rev, mul_smul, inv_smul_smul]
  · let O := interior {x | b x = 1}
    let Z := Prod.snd '' (c ⁻¹' Oᶜ)
    have hz : IsClosed Z := isClosedMap_snd_of_compactSpace _
      (isOpen_interior.isClosed_compl.preimage hc.continuous)
    refine Subset.trans (b := Zᶜ) ?_ (interior_maximal ?_ hz.isOpen_compl)
    · rintro x hx ⟨⟨g,y⟩,hy,rfl⟩
      exact hy (subset_interior_iff_mem_nhdsSet.mpr h1
        (show c (g,y) ∈ sat K from ⟨(g⁻¹,y),⟨mem_univ _,hx⟩,rfl⟩))
    · intro x hx
      have he (g : G) : b (g⁻¹ • x) = 1 :=
        interior_subset (s := {y | b y = 1}) (a := c (g,x)) (show c (g,x) ∈ O from by
          by_contra hn
          exact hx ⟨(g,x),hn,rfl⟩)
      change ψ x = 1
      simp [ψ,he]
  · rintro g _ ⟨⟨t,y⟩,hy,rfl⟩
    exact ⟨(g*t,y),⟨mem_univ _,hy.2⟩,mul_smul g t y⟩
  · intro x hx
    have he (g : G) : b (g⁻¹ • x) = 0 :=
      h0 _ fun h => hx ⟨(g,g⁻¹ • x),⟨mem_univ _,h⟩,smul_inv_smul g x⟩
    simp [ψ,he]
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open MeasureTheory Set Topology Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
lemma sep_const (c : ℝ) : Separated (ContinuousMap.const G c) := by
  refine ⟨Unit, inferInstance, fun _ => .const G c, fun _ => 1, ?_⟩
  simp

def coefficients (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subalgebra ℝ C(G,ℝ) where
  carrier := {f | Separated f}
  zero_mem' := sep_const 0
  one_mem' := sep_const 1
  algebraMap_mem' := sep_const
  add_mem' := by
    rintro f k ⟨ι,hi,a,b,p⟩ ⟨κ,hk,c,d,q⟩
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d, fun g h => ?_⟩
    simp [Fintype.sum_sum_type,p,q]
  mul_mem' := by
    rintro f k ⟨ι,hi,a,b,p⟩ ⟨κ,hk,c,d,q⟩
    refine ⟨ι × κ, inferInstance, fun i => a i.1 * c i.2,
      fun i => b i.1 * d i.2, fun g h => ?_⟩
    simp only [ContinuousMap.mul_apply, p, q, Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      mul_mul_mul_comm (a i g) (b i h) (c j g) (d j h)

variable {ι : Type} [Fintype ι]

lemma separates (ρ : G → Matrix ι ι ℝ) (hc : ∀ i j, Continuous (fun g => ρ g i j))
    (hm : ∀ g h, ρ (g*h) = ρ g * ρ h) (hi : Function.Injective ρ) :
    (coefficients G).SeparatesPoints := by
  intro x y h
  have hn : ∃ i j, ρ x i j ≠ ρ y i j := by
    by_contra! he
    exact h (hi (Matrix.ext he))
  obtain ⟨i,j,hij⟩ := hn
  let a (i j : ι) : C(G,ℝ) := ⟨_,hc i j⟩
  refine ⟨a i j,⟨a i j,?_,rfl⟩,hij⟩
  exact ⟨ι,inferInstance,a i,fun k => a k j,fun g t => by simp [a, hm, Matrix.mul_apply]⟩

variable [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasure μ]

omit [Group G] [IsTopologicalGroup G] in
lemma cint (f : C(G,ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

def scalarIntegral : C(G,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    (show C(G,ℝ) →ₗ[ℝ] ℝ from {
      toFun f := ∫ g, f g ∂μ
      map_add' f k := integral_add (cint μ f) (cint μ k)
      map_smul' t f := integral_smul t f })
    (μ.real univ) fun f => by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (f := f) (ae_of_all _ f.norm_coe_le_norm)

lemma positive_weight [μ.IsOpenPosMeasure] (hs : (coefficients G).SeparatesPoints)
    (e : C(G,ℝ)) (he : 0 < e 1) :
    ∃ p : C(G,ℝ), Separated p ∧ (∀ g, 0 ≤ p g) ∧
      0 < ∫ g, p g * e g ∂μ := by
  let b : C(G,ℝ) := e ⊔ 0
  have hb : 0 < scalarIntegral μ (b*b*e) := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := 1) (b*b*e).continuous (.of_compactSpace _)
    · intro g
      change 0 ≤ max (e g) 0 * max (e g) 0 * e g
      rcases le_total (e g) 0 with h|h
      · simp [max_eq_right h]
      · rw [max_eq_left h]
        exact mul_nonneg (mul_nonneg h h) h
    · change max (e 1) 0 * max (e 1) 0 * e 1 ≠ 0
      rw [max_eq_left he.le]
      exact (mul_pos (mul_pos he he) he).ne'
  have h : Continuous (fun p => scalarIntegral μ (p*p*e)) :=
    (scalarIntegral μ).continuous.comp ((continuous_id.mul continuous_id).mul continuous_const)
  have hd := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ hs b
  obtain ⟨p,hp,hp'⟩ := (mem_closure_iff_frequently.mp hd).and_eventually
    (h.continuousAt.eventually (lt_mem_nhds hb)) |>.exists
  exact ⟨p*p,(coefficients G).mul_mem hp hp,fun g => mul_self_nonneg _,hp'⟩

lemma weight_kernel [μ.IsOpenPosMeasure] (hs : (coefficients G).SeparatesPoints)
    (e : C(G,ℝ)) (he : e 1 = 0) (hn : ∀ g, 0 ≤ e g) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : C(G,ℝ), Separated p ∧ (∀ g, 0 ≤ p g) ∧
      (∫ g, p g ∂μ) = 1 ∧ (∫ g, p g * e g ∂μ) < ε := by
  obtain ⟨p,hp,hpos,hlt⟩ := positive_weight μ hs (.const G ε - e) (by simpa [he] using hε)
  have h : (∫ g, p g * e g ∂μ) < (∫ g, p g ∂μ) * ε := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply,mul_sub] at hlt
    have ci : Integrable (fun g => p g * e g) μ := cint μ (p*e)
    rw [integral_sub ((cint μ p).mul_const ε) ci, integral_mul_const] at hlt
    exact sub_pos.mp hlt
  let z := ∫ g, p g ∂μ
  have hz : 0 < z := pos_of_mul_pos_left
    (lt_of_le_of_lt (integral_nonneg (fun g => mul_nonneg (hpos g) (hn g))) h) hε.le
  refine ⟨.const G z⁻¹ * p, (coefficients G).mul_mem (sep_const _) hp,
    fun g => mul_nonneg (inv_pos.mpr hz).le (hpos g), ?_, ?_⟩
  · simp only [ContinuousMap.mul_apply,ContinuousMap.const_apply,integral_const_mul]
    exact inv_mul_cancel₀ hz.ne'
  · simp only [ContinuousMap.mul_apply,ContinuousMap.const_apply,mul_assoc,integral_const_mul]
    exact (inv_mul_lt_iff₀ hz).mpr h

theorem approximation : approximationSpec := by
  intro G E ι _ _ _ _ _ ρ hc hm hi _ _ ν _ _ _ _ R x cx ε hε
  let e : C(G,ℝ) := ⟨fun g => ‖R g x - x‖, (cx.sub continuous_const).norm⟩
  obtain ⟨p,hp,hpos,h1,hlt⟩ := weight_kernel ν (separates ρ hc hm hi) e
    (by simp [e]) (fun g => norm_nonneg (R g x - x)) hε
  refine ⟨p,hp,hpos,h1,?_⟩
  let y := ∫ g, p g • R g x ∂ν
  have ci (b : C(G,ℝ)) : Integrable (fun g => b g • R g x) ν :=
    (b.continuous.smul cx).integrable_of_hasCompactSupport (.of_compactSpace _)
  constructor
  · have eq : y - x = ∫ g, p g • (R g x - x) ∂ν := by
      simp only [smul_sub]
      rw [integral_sub (ci p) ((cint ν p).smul_const x), integral_smul_const,
        h1,one_smul]
    change ‖y - x‖ < ε
    rw [eq]
    apply lt_of_le_of_lt (norm_integral_le_integral_norm _) 
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpos _), e,
      ContinuousMap.coe_mk] using hlt
  obtain ⟨κ, _,a,b,hab⟩ := hp
  let w := fun i => ∫ g, b i g • R g x ∂ν
  let P := Submodule.span ℂ (range fun g => R g y)
  have incl : P ≤ Submodule.span ℂ (range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    have eq : R k y = ∑ i, a i k⁻¹ • w i := by
      unfold y
      rw [← (R k).integral_comp_comm (ci p)]
      calc
        _ = ∫ g, p (k⁻¹ * g) • R g x ∂ν := by
          rw [← integral_mul_left_eq_self (μ := ν) (fun g => p (k⁻¹ * g) • R g x) k]
          simp only [inv_mul_cancel_left,map_mul,mul_apply_eq_comp,
            ContinuousLinearMap.map_smul_of_tower]
        _ = _ := by
          simp only [hab,Finset.sum_smul,mul_smul]
          rw [integral_finsetSum (f := fun i g => a i k⁻¹ • b i g • R g x) Finset.univ (fun i _ => (ci (b i)).smul (a i k⁻¹))]
          simp only [integral_smul,w]
    dsimp only
    rw [eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (mem_range_self i))
  have := FiniteDimensional.span_of_finite ℂ (finite_range w)
  refine ⟨P,Submodule.finiteDimensional_of_le incl,?_,?_⟩
  · exact Submodule.subset_span ⟨1,by simp [y]⟩
  · intro g u hu
    induction hu using Submodule.span_induction with
    | mem u h =>
      obtain ⟨t,rfl⟩ := h
      exact Submodule.subset_span ⟨g*t,by simp only [map_mul]; rfl⟩
    | zero => rw [map_zero]; exact P.zero_mem
    | add u v _ _ h k => rw [map_add]; exact P.add_mem h k
    | smul z u _ h => rw [map_smul]; exact P.smul_mem z h
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open MeasureTheory Set Topology Filter
open scoped _root_.Manifold ContDiff


variable {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma orbit_span_finite {G M : Type} {κ : Type} [Fintype κ] [FiniteDimensional ℂ F]
    (T : G → M → F →L[ℂ] F) (u : κ → G → ℝ) (w : κ → M → F →L[ℂ] F)
    (eq : ∀ g x v, T g x v = ∑ i, u i g • w i x v) :
    FiniteDimensional ℂ (Submodule.span ℂ (range (fun p : G × F => fun x => T p.1 x p.2))) := by
  let L : (κ → F) →ₗ[ℂ] (M → F) := {
    toFun a x := ∑ i, w i x (a i)
    map_add' a b := by ext; simp [Finset.sum_add_distrib]
    map_smul' z a := by ext; simp [Finset.smul_sum] }
  apply Submodule.finiteDimensional_of_le (S₂ := L.range)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,v⟩,rfl⟩
  refine ⟨fun i => u i g • v, ?_⟩
  funext x
  change ∑ i, w i x (u i g • v) = T g x v
  simp only [ContinuousLinearMap.map_smul_of_tower, eq]

lemma projection_surjective [CompleteSpace F] (P B : F →L[ℂ] F)
    (hp : ∀ v, P (P v) = P v) (hb : ∀ v, P (B v) = B v) (h : ‖B-P‖ < 1)
    (w : F) (hw : P w = w) : ∃ v, B v = w := by
  have h' : ‖P-B‖ < 1 := by rwa [norm_sub_rev]
  obtain ⟨v,hv⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp
    (isUnit_one_sub_of_norm_lt_one h')).2 w
  change v - (P v - B v) = w at hv
  have e := congrArg P hv
  rw [map_sub,map_sub,hp,hb,hw,sub_sub_cancel] at e
  exact ⟨v,e⟩

set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1500000 in
theorem generators : generatorsSpec := by
  intro D H G V L M F ι _ _ _ I _ _ _ _ _ _ _ ρ hc hm hi _ _ _ _ J _ _ _ _ _ _ _ _ _ A hA law K hK ε hε
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : Measure G := Measure.haar
  let C : C(G,C(K,F →L[ℂ] F)) := ContinuousMap.curry
    ⟨fun q => A (q.1,q.2.val), hA.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let e : C(G,ℝ) := ⟨fun g => dist (C g) (C 1), C.continuous.dist continuous_const⟩
  obtain ⟨p,hp,hpos,h1,hlt⟩ := weight_kernel ν (separates ρ hc hm hi) e
    (by simp [e]) (fun g => dist_nonneg (x := C g) (y := C 1)) (lt_min hε zero_lt_one)
  let B := fun x => ∫ g, p g • A (g,x) ∂ν
  have ci (q : C(G,ℝ)) (x : M) : Integrable (fun g => q g • A (g,x)) ν :=
    (q.continuous.smul (hA.continuous.comp
      (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have close (x : M) (hx : x ∈ K) : ‖B x - A (1,x)‖ < min ε 1 := by
    have eq : B x - A (1,x) = ∫ g, p g • (A (g,x) - A (1,x)) ∂ν := by
      simp only [smul_sub]
      rw [integral_sub (ci p x) ((cint ν p).smul_const _), integral_smul_const, h1, one_smul]
    rw [eq]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le
      (g := fun g => p g * e g) (show Integrable _ ν from cint ν (p*e)) ?_) hlt
    refine ae_of_all _ fun g => ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hpos g)]
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (f := C g) (g := C 1) ⟨x,hx⟩) (hpos g)
  have smoothB : ContMDiff J 𝓘(ℝ,F →L[ℂ] F) ∞ B := by
    have := isFiniteMeasure_withDensity_ofReal (cint ν p).2
    have h := smooth_integral (ν.withDensity fun g => ENNReal.ofReal (p g)) hA
    have eq (x : M) : B x =
        ∫ g, A (g,x) ∂(ν.withDensity fun g => ENNReal.ofReal (p g)) := by
      rw [integral_withDensity_eq_integral_toReal_smul p.continuous.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hpos _),B]
    rwa [funext eq]
  let T := fun (g : G) x => (A (g,x)).comp (B (g⁻¹ • x))
  have translate (g : G) (x : M) (v : F) :
      T g x v = ∫ h, p (g⁻¹ * h) • A (h,x) v ∂ν := by
    change A (g,x) ((∫ h, p h • A (h,g⁻¹ • x) ∂ν) v) = _
    have i := ci p (g⁻¹ • x)
    rw [ContinuousLinearMap.integral_apply i, ← (A (g,x)).integral_comp_comm
      (φ := fun h => (p h • A (h,g⁻¹ • x)) v)
      ((ContinuousLinearMap.apply ℂ F v).integrable_comp i),
      ← integral_mul_left_eq_self (μ := ν) (fun h => p (g⁻¹ * h) • A (h,x) v) g]
    simp only [inv_mul_cancel_left,smul_apply,
      ContinuousLinearMap.map_smul_of_tower,law]
  have fixed (x : M) (v : F) : A (1,x) (B x v) = B x v := by
    have h := translate 1 x v
    simp only [T,inv_one,one_smul,one_mul,ContinuousLinearMap.comp_apply] at h
    rw [h]
    unfold B
    rw [ContinuousLinearMap.integral_apply (ci p x)]
    rfl
  let P := Submodule.span ℂ (range fun q : G × F => fun x => T q.1 x q.2)
  refine ⟨B,P,smoothB,fun x hx => lt_of_lt_of_le (close x hx) (min_le_left _ _),
    ?_,?_,?_,?_,?_⟩
  · obtain ⟨κ,_,a,b,h⟩ := hp
    apply orbit_span_finite T (fun i g => a i g⁻¹) (fun i x => ∫ t, b i t • A (t,x) ∂ν)
    intro g x v
    rw [translate]
    simp only [h,Finset.sum_smul,mul_smul]
    have int (i : κ) : Integrable (fun t => b i t • A (t,x) v) ν :=
      (ContinuousLinearMap.apply ℂ F v).integrable_comp (ci (b i) x)
    rw [integral_finsetSum (f := fun i t => a i g⁻¹ • b i t • A (t,x) v) _
      (fun i _ => (int i).smul _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul, ContinuousLinearMap.integral_apply (ci (b i) x)]
    rfl
  · intro v
    apply Submodule.subset_span
    refine ⟨(1,v),?_⟩
    funext x
    simp [T,fixed]
  · intro s hs
    induction hs using Submodule.span_induction with
    | mem s h =>
      obtain ⟨⟨g,v⟩,rfl⟩ := h
      constructor
      · have ac : ContMDiff (I.prod J) J ∞ (fun q : G × M => q.1 • q.2) :=
          contMDiff_smul
        have cg : ContMDiff J J ∞ (fun x : M => g⁻¹ • x) :=
          ac.comp (contMDiff_const.prodMk contMDiff_id)
        have ca : ContMDiff J 𝓘(ℝ,F →L[ℂ] F) ∞ (fun x => A (g,x)) :=
          hA.comp (contMDiff_const.prodMk contMDiff_id)
        have cb := ((ContinuousLinearMap.apply ℂ F v).restrictScalars ℝ).contMDiff.comp
          (smoothB.comp cg)
        let r : (F →L[ℂ] F) →L[ℝ] (F →L[ℝ] F) :=
          ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ
        exact (r.contMDiff.comp ca).clm_apply cb
      · intro x
        change A (1,x) (A (g,x) _) = _
        simpa [T] using law 1 g x (B (g⁻¹ • x) v)
    | zero => exact ⟨contMDiff_const,fun x => map_zero _⟩
    | add u v _ _ hu hv =>
      exact ⟨hu.1.add hv.1, fun x => by simp [hu.2,hv.2]⟩
    | smul z u _ hu =>
      exact ⟨(z • (ContinuousLinearMap.id ℂ F)).restrictScalars ℝ |>.contMDiff.comp hu.1,
        fun x => by simp [hu.2]⟩
  · intro g s hs
    induction hs using Submodule.span_induction with
    | mem s h =>
      obtain ⟨⟨t,v⟩,rfl⟩ := h
      apply Submodule.subset_span
      refine ⟨(g*t,v),?_⟩
      funext x
      simp only [T,ContinuousLinearMap.comp_apply,mul_inv_rev,mul_smul,law]
    | zero => simp only [Pi.zero_apply,map_zero]; exact P.zero_mem
    | add u v _ _ hu hv => simpa [Pi.add_def] using P.add_mem hu hv
    | smul z u _ hu => simpa [Pi.smul_def] using P.smul_mem z hu
  · intro x hx
    exact projection_surjective _ _ (fun v => by simpa using law 1 1 x v) (fixed x)
      (lt_of_lt_of_le (close x hx) (min_le_right _ _))
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open MeasureTheory Set Topology Filter
open scoped _root_.Manifold ContDiff

variable {M F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

open private samples from
  MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSeamGluing

lemma integral_section [FiniteDimensional ℂ F] (P : Submodule ℂ (M → F)) [FiniteDimensional ℂ P]
    {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (ν : Measure G) [IsFiniteMeasure ν] (f : G → M → F)
    (h : ∀ g, f g ∈ P) (c : ∀ x, Continuous (fun g => f g x)) :
    (fun x => ∫ g, f g x ∂ν) ∈ P := by
  obtain ⟨s,L,hL⟩ := samples P
  let u := fun g (i : s) => f g i
  have cu : Continuous u := continuous_pi fun i => c i
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  suffices (fun x => ∫ g, f g x ∂ν) = (L (∫ g, u g ∂ν)).val by
    rw [this]
    exact Subtype.property _
  funext x
  let D := ((LinearMap.proj x).comp (P.subtype.comp L)).toContinuousLinearMap
  change _ = D (∫ g, u g ∂ν)
  rw [← D.integral_comp_comm (cu.integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  exact ae_of_all _ fun g => congrArg (fun v : P => v.val x) (hL ⟨f g,h g⟩).symm

variable {V L : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace L]
  {J : ModelWithCorners ℝ V L} [TopologicalSpace M] [ChartedSpace L M]

lemma smooth_apply {a : M → F →L[ℂ] F} {b : M → F}
    (ha : ContMDiff J 𝓘(ℝ,F →L[ℂ] F) ∞ a) (hb : ContMDiff J 𝓘(ℝ,F) ∞ b) :
    ContMDiff J 𝓘(ℝ,F) ∞ (fun x => a x (b x)) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).contMDiff.comp ha).clm_apply hb

lemma smooth_inverse_cut [CompleteSpace F] [T2Space M]
    {a : M → F →L[ℂ] F} (ha : ContMDiff J 𝓘(ℝ,F →L[ℂ] F) ∞ a)
    {b : M → ℝ} (hb : ContMDiff J 𝓘(ℝ,ℝ) ∞ b)
    {S : Set M} (hs : IsCompact S) (hz : ∀ x ∉ S, b x = 0)
    (hu : ∀ x ∈ S, IsUnit (a x)) :
    ContMDiff J 𝓘(ℝ,F →L[ℂ] F) ∞ (fun x => b x • Ring.inverse (a x)) := by
  intro x
  by_cases hx : x ∈ S
  · have inv : ContDiffAt ℝ ∞ Ring.inverse (a x) := by
      obtain ⟨u,he⟩ := hu x hx
      rw [← he]
      exact contDiffAt_ringInverse ℝ u
    exact (hb x).smul ((contMDiffAt_iff_contDiffAt.mpr inv).comp x (ha x))
  · apply (contMDiffAt_const (c := (0 : F →L[ℂ] F))).congr_of_eventuallyEq
    filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [hz y hy]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 600000 in
theorem splitting : splittingSpec := by
  intro D H G V L M F ι _ _ _ I _ _ _ _ _ _ _ ρ hc hm hi _ _ _ _ J _ _ _ _ _ _ _ _ _ _ _ _ A hA law K hk
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let T : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let ν := Measure.haarMeasure T
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := T)⟩
  have ac : ContMDiff (I.prod J) J ∞ (fun q : G × M => q.1 • q.2) := contMDiff_smul
  obtain ⟨W,hw,hkw,_⟩ := exists_compact_between hk isOpen_univ (subset_univ _)
  let S := (fun q : G × M => q.1 • q.2) '' (univ ×ˢ W)
  have hs : IsCompact S := (isCompact_univ.prod hw).image ac.continuous
  obtain ⟨B,P,hb,hclose,fp,col,reg,stable,_⟩ :=
    generators I ρ hc hm hi J A hA law S hs 1 zero_lt_one
  let N := fun x => 1 - (A (1,x) - B x)
  have hn : ContMDiff J 𝓘(ℝ,F →L[ℂ] F) ∞ N :=
    contMDiff_const.sub ((hA.comp (contMDiff_const.prodMk contMDiff_id)).sub hb)
  let O := {x | ‖B x - A (1,x)‖ < 1}
  have ho : IsOpen O := isOpen_lt
    ((hb.continuous.sub (hA.continuous.comp (continuous_const.prodMk continuous_id))).norm)
    continuous_const
  have unit (x : M) (hx : x ∈ O) : IsUnit (N x) :=
    isUnit_one_sub_of_norm_lt_one (by rw [norm_sub_rev]; exact hx)
  obtain ⟨R,hr,hsr,hro⟩ := exists_compact_between hs ho hclose
  obtain ⟨b,h1,h0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J
    (n := ⊤) hs.isClosed hsr
  let D' := fun x => b x • Ring.inverse (N x)
  have hd : ContMDiff J 𝓘(ℝ,F →L[ℂ] F) ∞ D' :=
    smooth_inverse_cut hn b.contMDiff hr h0 fun x hx => unit x (hro hx)
  have right (x : M) (hx : x ∈ S) (v : F) (hv : A (1,x) v = v) :
      B x (D' x v) = v := by
    have e1 : b x = 1 := interior_subset (s := {x | b x = 1}) (a := x) (subset_interior_iff_mem_nhdsSet.mpr h1 hx)
    have e := DFunLike.congr_fun (Ring.mul_inverse_cancel (N x) (unit x (hclose x hx))) v
    let u := Ring.inverse (N x) v
    change u - (A (1,x) u - B x u) = v at e
    have ee := congrArg (A (1,x)) e
    have aa : A (1,x) (A (1,x) u) = A (1,x) u := by simpa using law 1 1 x u
    have ab : A (1,x) (B x u) = B x u := (reg _ (col u)).2 x
    rw [map_sub,map_sub,aa,ab,hv,sub_sub_cancel] at ee
    simpa [D',e1,u] using ee
  let Z := fun (g : G) (x : M) (v : F) (y : M) =>
    A (g,y) (B (g⁻¹ • y) (D' (g⁻¹ • x) (A (g⁻¹,g⁻¹ • x) v)))
  have sm (v : F) (y : M) : ContMDiff (I.prod J) 𝓘(ℝ,F) ∞
      (fun q : G × M => Z q.1 q.2 v y) := by
    have inv : ContMDiff (I.prod J) I ∞ (fun q : G × M => q.1⁻¹) :=
      (contMDiff_inv I ∞).comp contMDiff_fst
    have base := ac.comp (inv.prodMk contMDiff_snd)
    exact smooth_apply (hA.comp (contMDiff_fst.prodMk contMDiff_const))
      (smooth_apply (hb.comp (ac.comp (inv.prodMk contMDiff_const)))
        (smooth_apply (hd.comp base) (smooth_apply (hA.comp (inv.prodMk base)) contMDiff_const)))
  have ci (x : M) (v : F) (y : M) : Continuous (fun g => Z g x v y) :=
    (sm v y).continuous.comp (continuous_id.prodMk continuous_const)
  have ii (x : M) (v : F) (y : M) : Integrable (fun g => Z g x v y) ν :=
    (ci x v y).integrable_of_hasCompactSupport (.of_compactSpace _)
  let j (x : M) : F →ₗ[ℂ] (M → F) := {
    toFun v y := ∫ g, Z g x v y ∂ν
    map_add' v w := by
      funext y
      change _ = (∫ g, Z g x v y ∂ν) + ∫ g, Z g x w y ∂ν
      rw [← integral_add (ii x v y) (ii x w y)]
      simp [Z]
    map_smul' z v := by
      funext y
      change _ = z • ∫ g, Z g x v y ∂ν
      rw [← integral_smul]
      simp [Z] }
  let U := ⋃ g : G, (fun x : M => g⁻¹ • x) ⁻¹' interior W
  refine ⟨P,j,U,fp,reg,stable,?_,fun v y => smooth_integral ν (sm v y),?_,?_,?_,?_,?_⟩
  · intro x v
    apply integral_section P ν (fun g => Z g x v) _ (ci x v)
    exact fun g => stable g _ (col (D' (g⁻¹ • x) (A (g⁻¹,g⁻¹ • x) v)))
  · intro g x v y
    change (∫ t, Z t x (A (g,x) v) y ∂ν) = A (g,y) (∫ t, Z t (g⁻¹ • x) v (g⁻¹ • y) ∂ν)
    rw [← (A (g,y)).integral_comp_comm (ii (g⁻¹ • x) v (g⁻¹ • y)),
      ← integral_mul_left_eq_self (μ := ν) (fun t => Z t x (A (g,x) v) y) g]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    have key : A ((g*t)⁻¹,(g*t)⁻¹ • x) (A (g,x) v) =
        A (t⁻¹,t⁻¹ • g⁻¹ • x) v := by
      simpa [mul_inv_rev,mul_smul,mul_assoc] using law (g*t)⁻¹ g ((g*t)⁻¹ • x) v
    dsimp only [Z]
    rw [key,law g t]
    simp only [mul_inv_rev,mul_smul]
  · exact isOpen_iUnion fun g => isOpen_interior.preimage
      (ac.continuous.comp (continuous_const.prodMk continuous_id))
  · intro x hx
    exact mem_iUnion.mpr ⟨1,by simpa using hkw hx⟩
  · intro g x hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨g*t,?_⟩
    change (g*t)⁻¹ • g • x ∈ interior W
    rwa [mul_inv_rev,mul_smul,inv_smul_smul]
  · intro x hx v
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    have eq (g : G) : Z g x v x = A (1,x) v := by
      have hmem : g⁻¹ • x ∈ S :=
        ⟨(g⁻¹*t,t⁻¹ • x),⟨mem_univ _,interior_subset ht⟩,by simp [mul_smul]⟩
      have fixed : A (1,g⁻¹ • x) (A (g⁻¹,g⁻¹ • x) v) = A (g⁻¹,g⁻¹ • x) v :=
        by simpa using law 1 g⁻¹ (g⁻¹ • x) v
      unfold Z
      rw [right _ hmem _ fixed,law,mul_inv_cancel]
    change (∫ g, Z g x v x ∂ν) = _
    simp [eq]
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm MeasureTheory Filter Topology ExpandedFA.Compactness
theorem strongAverage : strongAverageSpec := by
  intro G E F _ _ _ _ _ _ ν _ _ _ _ _ _ _ _ A B ha hb
  have ci (T : E →L[ℂ] F) (x : E) : Integrable (fun g => orbit A B T g x) ν := by
    have c : Continuous (fun g : G => B g (T (A g⁻¹ x))) :=
      hb.comp (continuous_id.prodMk (T.continuous.comp
        (ha.comp (continuous_inv.prodMk continuous_const))))
    exact c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have bound (T : E →L[ℂ] F) (x : E) (g : G) : ‖orbit A B T g x‖ ≤ ‖T‖ * ‖x‖ := by
    change ‖B g (T (A g⁻¹ x))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa using T.le_opNorm (A g⁻¹ x)
  let r (T : E →L[ℂ] F) : E →ₗ[ℂ] F := {
    toFun x := ∫ g, orbit A B T g x ∂ν
    map_add' x y := by simp only [map_add,integral_add (ci T x) (ci T y)]
    map_smul' t x := by simp only [map_smul,integral_smul,RingHom.id_apply] }
  have le (T : E →L[ℂ] F) (x : E) : ‖r T x‖ ≤ ‖T‖ * ‖x‖ := by
    change ‖∫ g, orbit A B T g x ∂ν‖ ≤ _
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ (bound T x))
  let R : (E →L[ℂ] F) →ₗ[ℂ] (E →L[ℂ] F) := {
    toFun T := (r T).mkContinuous _ (le T)
    map_add' T S := by
      ext x
      change (∫ g, orbit A B (T + S) g x ∂ν) =
        (∫ g, orbit A B T g x ∂ν) + (∫ g, orbit A B S g x ∂ν)
      rw [← integral_add (ci T x) (ci S x)]
      simp [orbit]
    map_smul' t T := by
      ext x
      change (∫ g, orbit A B (t • T) g x ∂ν) = t • ∫ g, orbit A B T g x ∂ν
      rw [← integral_smul]
      simp [orbit] }
  have nr (T) : ‖R T‖ ≤ 1 * ‖T‖ := by
    rw [one_mul]
    exact (r T).mkContinuous_norm_le (norm_nonneg _) (le T)
  refine ⟨R.mkContinuous 1 nr,R.mkContinuous_norm_le zero_le_one nr,?_⟩
  intro T
  refine ⟨fun x => rfl,?_,?_,?_⟩
  · intro g x
    let L := (B g).toContinuousLinearEquiv.toContinuousLinearMap
    change (∫ k, orbit A B T k (A g x) ∂ν) = L (∫ k, orbit A B T k x ∂ν)
    rw [← L.integral_comp_comm (ci T x),
        ← integral_mul_left_eq_self (μ := ν) (fun k => orbit A B T k (A g x)) g]
    apply integral_congr_ae
    filter_upwards with k
    change B (g*k) (T (A (g*k)⁻¹ (A g x))) = B g (B k (T (A k⁻¹ x)))
    rw [mul_inv_rev, map_mul, map_mul]
    change B g (B k (T (A k⁻¹ (A g⁻¹ (A g x))))) = _
    have eq : A g⁻¹ (A g x) = x := by
      change (A g⁻¹ * A g) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [eq]
  · intro ht
    ext x
    have eq (g : G) : orbit A B T g x = T x := by
      change B g (T (A g⁻¹ x)) = _
      rw [ht]
      change (B g * B g⁻¹) (T x) = _
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    change (∫ g, orbit A B T g x ∂ν) = _
    simp [eq]
  · intro hk
    have comp : IsCompactLinearMap (R T - T).toLinearMap := by
      apply (CompleteContinuity.reflexive_equivalence ℂ E F
        (ExpandedFA.P1.C14ReflexiveExamples.hilbert_reflexive ℂ E) (R T - T)).mp
      intro s x hs
      have hw := (weak_convergence_iff_tests s x).mpr hs
      obtain ⟨C,_,hC⟩ := ExpandedFA.P1.C12BoundedSequences.weak_sequence_bounded ℂ E s x hw
      let K := fun g => orbit A B T g - T
      have eq (v : E) : (R T - T) v = ∫ g, K g v ∂ν := by
        simp only [K,sub_apply,integral_sub (ci T v) (integrable_const _),
          integral_const,probReal_univ,one_smul]
        rfl
      simp only [eq]
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖T‖ * C + ‖T‖ * C)
        ?_ (integrable_const _) ?_ ?_
      · exact fun n => ((ci T (s n)).sub (integrable_const (T (s n)))).aestronglyMeasurable
      · intro n
        apply ae_of_all
        intro g
        exact (norm_sub_le _ _).trans (add_le_add
          ((bound T _ g).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)))
          ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))))
      · exact ae_of_all _ fun g =>
          CompactWeakSequences.compact_completelyContinuous ℂ E F (K g) (hk g) s x hs
    refine ⟨comp, fun ht => ?_⟩
    simpa using ht.add_compact (K := R T - T) comp

theorem liftPath : liftPathSpec := by
  intro G E F X _ _ _ _ _ _ ν _ _ _ _ _ _ _ _ _ _ A B ha hb T ct ht hk
  obtain ⟨R,_,hr⟩ := strongAverage ν A B ha hb
  let S := fun x => R (T x)
  have cs : Continuous S := R.continuous.comp ct
  have fs (x) : IsFredholm (S x) := ((hr (T x)).2.2.2 (hk x)).2 (ht x)
  have es (x) : Intertwines A B (S x) := (hr (T x)).2.1
  have ks (x) : IsCompactLinearMap (S x - T x).toLinearMap :=
    ((hr (T x)).2.2.2 (hk x)).1
  refine ⟨S,cs,fun x => ⟨fs x,es x,ks x⟩,?_⟩
  have same (x) (U : E →L[ℂ] F) (hu : IsFredholm U) (eu : Intertwines A B U)
      (ku : IsCompactLinearMap (U - T x).toLinearMap) :
      index A B U hu eu = index A B (S x) (fs x) (es x) := by
    have ek : Intertwines A B (U - S x) := by
      intro g v
      simp [eu g v,es x g v]
    obtain ⟨W,_,hw⟩ := compact_maps_form_closed_subspace (𝕂 := ℂ) (E := E) (F := F)
    have k : U - S x ∈ W := by
      simpa using W.sub_mem ((hw _).mpr ku) ((hw _).mpr (ks x))
    obtain ⟨_,_,h⟩ := perturbation G E F A B _ _ (fs x) (es x) ek ((hw _).mp k)
    unfold index at h ⊢
    rw [add_sub_cancel] at h
    exact h
  intro x y U V hu hv eu ev ku kv
  exact (same x U hu eu ku).trans ((path G E F A B S cs fs es x y).trans (same y V hv ev kv).symm)
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open Filter Topology Set
open scoped _root_.Manifold ContDiff

variable {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M]
variable {I : ModelWithCorners ℝ D H} {E : SmoothBundle M ℂ}
  [IsTopologicalGroup G] [LieGroup I ∞ G] [ContMDiffSMul I M.model ∞ G M]

open Relative.Neighborhood (project frameNear)

/- Restrict the finite chart construction to the identity summand.
This presentation does not require a faithful matrix realization of the group. -/
omit [IsTopologicalGroup G] in
set_option maxHeartbeats 1600000 in
lemma present (hm : Closed M) (a : BundleAction (G := G) I E) :
    ∃ s : Finset M, Nonempty (Presentation a (s → Fin E.rank → ℂ)) := by
  classical
  have := hm.1
  obtain ⟨e,hp,hi,_,he,b,hb⟩ := fullAction a
  let A : Psi.Summand M := ⟨E,e,hp,hi⟩
  have proj (x : M) (v : E.fiber x) : (A.project x v).val = v :=
    DFunLike.congr_fun (he x) v
  have fixed (x : M) (v : A.fiber x) : A.project x v.val = v := Subtype.ext (proj x _)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover E.patch E.opened
    (fun x _ => mem_iUnion.mpr ⟨x,E.covers x⟩)
  let W : TopologicalSpace.Opens M := ⊤
  let j : M → W := fun x => ⟨x,mem_univ _⟩
  have hj : ContMDiff M.model M.model ∞ j :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_id
  obtain ⟨p⟩ := project b W (fun _ _ _ => mem_univ _) s (fun x => by
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (hs x.property)
    exact ⟨⟨y,hy⟩,h⟩)
  let i (x : M) := (p.i (j x)).comp (A.project x)
  let r (x : M) := (A.fiber x).subtype.comp (p.r (j x))
  refine ⟨s,⟨i,r,?_,?_,?_,?_⟩⟩
  · intro x v
    exact (congrArg Subtype.val (p.left (j x) (A.project x v))).trans (proj x v)
  · intro u w x hx
    exact (p.embed u w (j x) hx).comp x (hj x)
  · intro u w x hx
    exact (p.retract u w (j x) hx).comp x (hj x)
  · intro v
    have h := (p.smooth v).comp
      (show ContMDiff (I.prod M.model) (I.prod M.model) ∞
        (fun t : G × M => (t.1,j t.2)) from contMDiff_fst.prodMk (hj.comp contMDiff_snd))
    apply h.congr
    rintro ⟨g,x⟩
    apply congrArg (p.i (j x))
    change A.project x (a.act g x (p.r (j (g⁻¹ • x)) v).val) =
      b.act g x (p.r (j (g⁻¹ • x)) v)
    rw [← hb,fixed]

/- The neighborhood stabilization for projected bundles, applied on the
entire compact base to the identity projection. -/
set_option maxHeartbeats 1500000 in
theorem bundle : bundleSpec := by
  intro D H G ι _ _ _ I _ _ _ _ _ _ _ ρ hc hm hi M hM _ _ E a
  have := hM.1
  have : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  obtain ⟨e,hp,he,_,one,b,hb⟩ := fullAction a
  let A : Psi.Summand M := ⟨E,e,hp,he⟩
  obtain ⟨V,_,sub,_,_,⟨f⟩⟩ :=
    frameNear cutoff splitting ρ hc hm hi b (show IsCompact (univ : Set M) from isCompact_univ)
  have allV (x : M) : x ∈ V := sub (mem_univ _)
  let i (x : M) := (f.i x).comp (A.project x)
  let r (x : M) := (A.fiber x).subtype.comp (f.r x)
  have proj (x : M) (v : E.fiber x) : (A.project x v).val = v :=
    DFunLike.congr_fun (one x) v
  refine ⟨f.n,f.R,i,r,?_,?_,?_,f.smooth,?_,?_⟩
  · intro x v
    exact (congrArg Subtype.val (f.left x (allV x) (A.project x v))).trans (proj x v)
  · intro g x v
    refine Eq.trans (congrArg (f.i x) (show A.project x (a.act g x v) =
      b.act g x (A.project _ v) from ?_)) (f.embed g x (allV x) _)
    apply Subtype.ext
    rw [hb,proj,proj]
  · intro g x v
    exact (congrArg Subtype.val (f.retract g x (allV x) v)).trans (hb g x _)
  · exact fun u w x hx => f.incl u w x (allV x) hx
  · exact fun u w x hx => f.proj u w x (allV x) hx
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open MeasureTheory Filter Topology Set ExpandedFA.Fredholm
open scoped InnerProductSpace

set_option maxHeartbeats 1200000 in
theorem unitarize : unitarizeSpec := by
  intro G E _ _ _ _ _ _ _ _ R h
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure K
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  let f : C(E × G,E) := ⟨fun p => R p.2⁻¹ p.1,
    h.comp (continuous_snd.inv.prodMk continuous_fst)⟩
  let b : E →L[ℂ] C(G,E) := {
    toFun := f.curry
    map_add' x y := ContinuousMap.ext fun g => map_add (R g⁻¹) x y
    map_smul' t x := ContinuousMap.ext fun g => map_smul (R g⁻¹) t x
    cont := f.curry.continuous }
  let J := (ContinuousMap.toLp 2 μ ℂ).comp b
  have innerJ (x y : E) : ⟪J x,J y⟫_ℂ = ∫ g, ⟪R g⁻¹ x,R g⁻¹ y⟫_ℂ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (b x),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (b y)] with g hx hy
    exact congrArg₂ (inner ℂ) hx hy
  have sq (x : E) : ‖J x‖ ^ 2 = ∫ g, ‖R g⁻¹ x‖ ^ 2 ∂μ := by
    have c : Continuous (fun g : G => ⟪R g⁻¹ x,R g⁻¹ x⟫_ℂ) :=
      (b x).continuous.inner (b x).continuous
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ),innerJ,
      integral_re (c.integrable_of_hasCompactSupport (.of_compactSpace _))]
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun g => R g) (fun x => by
    have c : Continuous (fun g => R g x) := h.comp (continuous_id.prodMk continuous_const)
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
    exact ⟨B,fun g => hB g (mem_univ _)⟩)
  have h0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 1)
  have bound (x : E) : ‖x‖ ≤ C * ‖J x‖ := by
    have hf : Integrable (fun g : G => ‖R g⁻¹ x‖ ^ 2) μ :=
      ((b x).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    apply le_of_sq_le_sq _ (mul_nonneg h0 (norm_nonneg _))
    rw [mul_pow,sq,← integral_const_mul]
    have hx : (∫ _g : G, ‖x‖ ^ 2 ∂μ) = ‖x‖ ^ 2 := by simp
    refine hx ▸ ?_
    apply integral_mono (integrable_const _) (hf.const_mul _)
    intro g
    have e : R g (R g⁻¹ x) = x := by
      change (R g * R g⁻¹) x = x
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    dsimp only
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [e] using (R g).le_of_opNorm_le (hC g) (R g⁻¹ x)) 2
  have hJ := J.antilipschitz_of_bound (K := ⟨C,h0⟩) bound
  have closed := hJ.isClosed_range J.uniformContinuous
  have : CompleteSpace J.range := closed.completeSpace_coe
  let e : E ≃L[ℂ] J.range := ContinuousLinearMap.equivRange hJ.injective closed
  let t (g : G) := fun z : J.range => e (R g (e.symm z))
  have cancel (g k : G) (z : J.range) : t g (t k z) = t (g*k) z := by
    simp [t,map_mul]
  have t1 (z : J.range) : t 1 z = z := by simp [t]
  let l (g : G) : J.range ≃ₗ[ℂ] J.range := {
    toFun := t g
    invFun := t g⁻¹
    left_inv z := by rw [cancel,inv_mul_cancel,t1]
    right_inv z := by rw [cancel,mul_inv_cancel,t1]
    map_add' x y := by simp [t]
    map_smul' a x := by simp [t] }
  have inv (g : G) (z w : J.range) : ⟪l g z,l g w⟫_ℂ = ⟪z,w⟫_ℂ := by
    obtain ⟨x,rfl⟩ := e.surjective z
    obtain ⟨y,rfl⟩ := e.surjective w
    change ⟪t g (e x),t g (e y)⟫_ℂ = _
    simp only [t,e.symm_apply_apply]
    change ⟪J (R g x),J (R g y)⟫_ℂ = ⟪J x,J y⟫_ℂ
    rw [innerJ,innerJ,← integral_mul_left_eq_self (μ := μ)
      (fun k => ⟪R k⁻¹ (R g x),R k⁻¹ (R g y)⟫_ℂ) g]
    apply integral_congr_ae
    filter_upwards with k
    have q (v : E) : R (g*k)⁻¹ (R g v) = R k⁻¹ v := by
      change (R (g*k)⁻¹ * R g) v = _
      rw [← map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    rw [q,q]
  let u : Action G J.range := {
    toFun g := (l g).isometryOfInner (inv g)
    map_one' := LinearIsometryEquiv.ext t1
    map_mul' g k := LinearIsometryEquiv.ext fun z => (cancel g k z).symm }
  refine ⟨J.range, e, u, ?_, ?_⟩
  · exact e.continuous.comp (h.comp (continuous_fst.prodMk
      (e.symm.continuous.comp continuous_snd)))
  · intro g x
    change t g (e x) = _
    simp [t]
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open MeasureTheory Filter Topology Set ExpandedFA.Fredholm
open scoped InnerProductSpace _root_.Manifold ContDiff

variable {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ D H}
    {E : SmoothBundle M ℂ}
section
variable {Y W : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (μ : Measure Y) [IsFiniteMeasure μ]

lemma innerLP (f h : C(Y,W)) :
    ⟪ContinuousMap.toLp 2 μ ℂ f,ContinuousMap.toLp 2 μ ℂ h⟫_ℂ =
      ∫ y, ⟪f y,h y⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ f,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ h] with y hf hh
  exact congrArg₂ (inner ℂ) hf hh

end

variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
  [SecondCountableTopology G] [ContMDiffSMul I M.model ∞ G M]

omit [CompactSpace G] [SecondCountableTopology G] in
lemma translate_section (a : BundleAction (G := G) I E) (s : E.sections) (g : G) :
    ∃ t : E.sections, ∀ x, t.val x = a.act g x (s.val _) := by
  obtain ⟨e,hp,hi,he,hs,b,hb⟩ := fullAction a
  let A : Psi.Summand M := ⟨E,e,hp,hi⟩
  have hr : (A.proj s).val = s := DFunLike.congr_fun he s
  refine ⟨(b.translate g (A.proj s)).val,fun x => ?_⟩
  change (b.act g x (A.project _ ((A.proj s).val.val _))).val = _
  rw [hb,hr]
  exact congrArg (a.act g x) (DFunLike.congr_fun (hs _) _)

open Relative.Neighborhood (applyFamily)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {a : BundleAction (G := G) I E}

omit [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G] [ContMDiffSMul I M.model ∞ G M] in
lemma smooth_section (d : Presentation a F) (s : E.sections) :
    ContMDiff M.model 𝓘(ℝ,F) ∞ (fun x => d.i x (s.val x)) := by
  intro x
  have h : ContMDiffAt M.model 𝓘(ℝ,Fin E.rank → ℂ) ∞
      (fun y => E.coord x y (s.val y)) x :=
    contMDiffAt_pi_module_iff.mpr fun j => (s.property x j).contMDiffAt
      ((isOpen_univ.inter (E.opened x)).mem_nhds ⟨mem_univ _,E.covers _⟩)
  apply (applyFamily (fun y => (d.i y).comp (E.coord x y).symm.toLinearMap)
    (fun w => d.embed _ w _ (E.covers x)) h).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => congrArg (d.i y) ((E.coord x y).symm_apply_apply _).symm

omit [CompactSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] in
lemma smooth_section_orbit (d : Presentation a F) (s : E.sections) :
    ContMDiff (I.prod M.model) 𝓘(ℝ,F) ∞
      (fun p : G × M => d.i p.2 (a.act p.1⁻¹ p.2 (s.val _))) := by
  have inv : ContMDiff (I.prod M.model) (I.prod M.model) ∞
      (fun p : G × M => (p.1⁻¹,p.2)) :=
    ((contMDiff_inv I ∞).comp contMDiff_fst).prodMk contMDiff_snd
  have base : ContMDiff (I.prod M.model) M.model ∞
      (fun p : G × M => (p.1⁻¹)⁻¹ • p.2) :=
    (contMDiff_smul (G := G) (I := I) (I' := M.model)).comp
      (((contMDiff_inv I ∞).comp ((contMDiff_inv I ∞).comp contMDiff_fst)).prodMk contMDiff_snd)
  intro p
  let A := fun q : G × M => (d.i q.2).comp ((a.act q.1⁻¹ q.2).comp (d.r _))
  apply (applyFamily A (fun w => (d.smooth w).comp inv p)
    ((smooth_section d s).comp base p)).congr_of_eventuallyEq
  exact Eventually.of_forall fun q => congrArg (fun v => d.i q.2 (a.act q.1⁻¹ q.2 v))
    (d.left _ (s.val _)).symm

set_option maxHeartbeats 1800000 in
lemma buildModel [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]
    [IsProbabilityMeasure ν] [ν.InnerRegularCompactLTTop]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (b : E.sections →ₗ[ℂ] C(G,W)) (hb : Function.Injective b)
    (he : ∀ (g : G) (s t : E.sections), (∀ x, t.val x = a.act g x (s.val _)) →
      ∀ k, b t k = b s (g⁻¹*k)) :
    ∃ X : SectionModel a, ∀ s t, ⟪X.inc s, X.inc t⟫_ℂ = ∫ g, ⟪b s g,b t g⟫_ℂ ∂ν := by
  let J := (ContinuousMap.toLp 2 ν ℂ).toLinearMap.comp b
  let P := J.range.topologicalClosure
  have : CompleteSpace P := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let inc := J.codRestrict P fun s => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ s)
  have hd : DenseRange inc := by
    intro z
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,← Set.range_comp]
    exact z.property
  let L (g : G) : Lp W 2 ν →ₗᵢ[ℂ] Lp W 2 ν :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left ν g⁻¹)
  have leq (g : G) (s t : E.sections) (ht : ∀ x, t.val x = a.act g x (s.val _)) :
      L g (J s) = J t := by
    have hp := measurePreserving_mul_left ν g⁻¹
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving (J s) hp).trans
      ((hp.quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (b s))).trans
        ((EventuallyEq.of_eq (show (b s : G → W) ∘ (fun k => g⁻¹ * k) = (b t : G → W) from funext fun k => (he g s t ht k).symm)).trans
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (b t)).symm))
  have stable (g : G) (z : P) : L g z.val ∈ P := by
    apply closure_minimal (s := Set.range J) (t := L g ⁻¹' (P : Set _)) _
      ((Submodule.isClosed_topologicalClosure _).preimage (L g).continuous) z.property
    rintro _ ⟨s,rfl⟩
    obtain ⟨t,ht⟩ := translate_section a s g
    change L g (J s) ∈ P
    rw [leq g s t ht]
    exact (inc t).property
  let T (g : G) : P →ₗᵢ[ℂ] P := {
    toFun z := ⟨L g z.val,stable g z⟩
    map_add' x y := Subtype.ext (map_add (L g) x.val y.val)
    map_smul' c x := Subtype.ext (map_smul (L g) c x.val)
    norm_map' z := (L g).norm_map z.val }
  have one (z : P) : T 1 z = z := by
    apply Subtype.ext
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left ν (1 : G)⁻¹) z.val = z.val
    simp only [inv_one,one_mul]
    exact Lp.compMeasurePreserving_id_apply z.val
  have mul (g h : G) (z : P) : T g (T h z) = T (g*h) z := by
    apply Subtype.ext
    change L g (L h z.val) = L (g*h) z.val
    have e := Lp.compMeasurePreserving_comp_apply z.val
      (measurePreserving_mul_left ν h⁻¹) (measurePreserving_mul_left ν g⁻¹)
    simp [L, Function.comp_def,mul_assoc] at e ⊢
    exact e.symm
  let u : Action G P := {
    toFun g := LinearIsometryEquiv.ofSurjective (T g) fun z =>
      ⟨T g⁻¹ z,by rw [mul,mul_inv_cancel,one]⟩
    map_one' := LinearIsometryEquiv.ext one
    map_mul' g h := LinearIsometryEquiv.ext fun z => (mul g h z).symm }
  refine ⟨⟨P,inc,?_,hd,u,?_,?_⟩,fun s t => innerLP ν (b s) (b t)⟩
  · exact fun _ _ e => hb (ContinuousMap.toLp_injective ν (congrArg Subtype.val e))
  · let q : C(G × G,G) := ⟨fun p => p.1⁻¹ * p.2,continuous_fst.inv.mul continuous_snd⟩
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact (continuous_subtype_val.comp continuous_snd).compMeasurePreservingLp
      (q.curry.continuous.comp continuous_fst) (fun p => measurePreserving_mul_left ν p.1⁻¹)
      (by norm_num)
  · intro g s
    obtain ⟨t,ht⟩ := translate_section a s g
    exact ⟨t,ht,Subtype.ext (leq g s t ht)⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem completion : completionSpec := by
  intro D H G _ _ _ I _ _ _ _ _ _ _ _ _ ν _ _ _ M hM _ _ _ _ μ _ _ E a
  classical
  have := hM.1
  obtain ⟨r,⟨d⟩⟩ := present hM a
  let F := r → Fin E.rank → ℂ
  let n := Module.finrank ℂ F
  let Z := EuclideanSpace ℂ (Fin n)
  let l : F ≃ₗ[ℂ] Z := LinearEquiv.ofFinrankEq F Z (by simp [Z,n])
  let i (x : M) := l.toLinearMap.comp (d.i x)
  have hi (x : M) : Function.Injective (i x) :=
    l.injective.comp (Function.LeftInverse.injective (d.left x))
  let φ (s : E.sections) : C(G × M,Z) := ⟨fun p =>
    i p.2 (a.act p.1⁻¹ p.2 (s.val _)),
    l.toLinearMap.toContinuousLinearMap.continuous.comp (smooth_section_orbit d s).continuous⟩
  let ψ : E.sections →ₗ[ℂ] C(G,C(M,Z)) := {
    toFun s := (φ s).curry
    map_add' s t := by
      apply ContinuousMap.ext
      intro g
      apply ContinuousMap.ext
      intro x
      change i x (a.act g⁻¹ x (s.val _ + t.val _)) = _ + _
      rw [map_add,map_add]
      rfl
    map_smul' c s := by
      apply ContinuousMap.ext
      intro g
      apply ContinuousMap.ext
      intro x
      change i x (a.act g⁻¹ x (c • s.val _)) = c • _
      rw [map_smul,map_smul]
      rfl }
  let j : C(M,Z) →L[ℂ] Lp Z 2 μ := ContinuousMap.toLp 2 μ ℂ
  let b := (j.compLeftContinuous ℂ G).toLinearMap.comp ψ
  have hb : Function.Injective b := by
    intro s t e
    have e' : j (ψ s 1) = j (ψ t 1) := DFunLike.congr_fun e 1
    have u : ψ s 1 = ψ t 1 := ContinuousMap.toLp_injective μ e'
    apply Subtype.ext
    funext x
    apply hi x
    have v := DFunLike.congr_fun u x
    change i x (a.act (1 : G)⁻¹ x (s.val _)) = i x (a.act (1 : G)⁻¹ x (t.val _)) at v
    have w (s : E.sections) : i x (a.act (1 : G)⁻¹ x (s.val _)) = i x (s.val x) :=
      (congrArg (fun g => i x (a.act g x (s.val _))) inv_one).trans (congrArg (i x) (a.unit s.val x))
    exact (w s).symm.trans (v.trans (w t))
  have he (g : G) (s t : E.sections) (ht : ∀ x, t.val x = a.act g x (s.val _)) (k : G) :
      b t k = b s (g⁻¹*k) := by
    apply congrArg j
    apply ContinuousMap.ext
    intro x
    change i x (a.act k⁻¹ x (t.val _)) = i x (a.act (g⁻¹*k)⁻¹ x (s.val _))
    rw [ht,a.mul s.val]
    exact congrArg (fun h => i x (a.act h x (s.val _))) (by simp)
  obtain ⟨X,hX⟩ := buildModel (a := a) ν b hb he
  refine ⟨X,n,i,hi,?_,?_⟩
  · intro y v x hx
    exact ((l.toLinearMap.toContinuousLinearMap.restrictScalars ℝ).contMDiff).contMDiffAt.comp x
      (d.embed y v x hx)
  · intro s t
    rw [hX]
    exact integral_congr_ae (Eventually.of_forall fun g => innerLP μ (ψ s g) (ψ t g))
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open MeasureTheory Filter Topology Set ExpandedFA.Fredholm
open scoped InnerProductSpace _root_.Manifold ContDiff

variable {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ D H}
    {E : SmoothBundle M ℂ}
variable {F : SmoothBundle M ℂ} {a : BundleAction (G := G) I E}
    {b : BundleAction (G := G) I F}

variable {X X' : SectionModel a} {Y Y' : SectionModel b} {P : E.sections →ₗ[ℂ] F.sections}

lemma onSections (T : X.V →L[ℂ] Y.V) (h : ∀ s, T (X.inc s) = Y.inc (P s))
    (e : Commutes a b P) : Intertwines X.u Y.u T := by
  intro g
  refine X.dense.induction ?_ ?_
  · rintro _ ⟨s,rfl⟩
    obtain ⟨t,ht,et⟩ := X.carries g s
    obtain ⟨v,hv,ev⟩ := Y.carries g (P s)
    have eq : P t = v := Subtype.ext (funext fun x => (e g s t ht x).trans (hv x).symm)
    rw [et,h,h,ev,eq]
  · exact isClosed_eq (T.continuous.comp (X.u g).continuous)
      ((Y.u g).continuous.comp T.continuous)

lemma compareSections (h : Dominates X X') :
    ∃ T : X.V →L[ℂ] X'.V, (∀ s, T (X.inc s) = X'.inc s) ∧ Intertwines X.u X'.u T := by
  let T := X'.inc.extendOfNorm X.inc
  have ht : ∀ s, T (X.inc s) = X'.inc s := LinearMap.extendOfNorm_eq X.dense h
  exact ⟨T,ht,onSections (P := LinearMap.id) T ht (fun _ _ _ e => e)⟩

lemma compareComp (R : Realization X Y P) (S : Realization X' Y' P)
    (i : X.V →L[ℂ] X'.V) (j : Y.V →L[ℂ] Y'.V)
    (hi : ∀ s, i (X.inc s) = X'.inc s) (hj : ∀ s, j (Y.inc s) = Y'.inc s) :
    S.T.comp i = j.comp R.T := by
  apply DFunLike.coe_injective
  refine X.dense.equalizer (S.T.comp i).continuous (j.comp R.T).continuous ?_
  funext s
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,hi,S.agrees,R.agrees,hj]

lemma compareInv (i : X.V →L[ℂ] X'.V) (j : X'.V →L[ℂ] X.V)
    (hi : ∀ s, i (X.inc s) = X'.inc s) (hj : ∀ s, j (X'.inc s) = X.inc s) :
    ∀ z, j (i z) = z := by
  refine X.dense.induction ?_ ?_
  · rintro _ ⟨s,rfl⟩
    rw [hi,hj]
  · exact isClosed_eq (j.continuous.comp i.continuous) continuous_id

theorem realization : realizationSpec := by
  intro D H G _ _ _ I _ _ _ M _ E F a b X X' Y Y' P hx hx' hy hy' e R S
  obtain ⟨i,hi,ei⟩ := compareSections hx
  obtain ⟨j,hj,ej⟩ := compareSections hx'
  obtain ⟨k,hk,ek⟩ := compareSections hy
  obtain ⟨l,hl,el⟩ := compareSections hy'
  have er := onSections (X := X) (Y := Y) R.T R.agrees e
  have es := onSections (X := X') (Y := Y') S.T S.agrees e
  refine ⟨er,es,transfer_index X.u Y.u X'.u Y'.u R.T S.T R.fredholm S.fredholm er es
    i j k l ei ej ek el (compareComp R S i k hi hk) (compareComp S R j l hj hl)
    (fun x _ => compareInv i j hi hj x) (fun x _ => compareInv j i hj hi x) ?_ ?_⟩
  · intro x
    rw [compareInv k l hk hl,sub_self]
    exact Submodule.zero_mem _
  · intro y
    rw [compareInv l k hl hk,sub_self]
    exact Submodule.zero_mem _
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm
theorem excision : excisionSpec := by
  intro G _ E F _ _ _ _ _ _ H K _ _ _ _ _ _ A B C D T h u v
  let a := sumMap (ContinuousLinearMap.id ℂ E) (0 : H →L[ℂ] K)
  let b := sumMap (ContinuousLinearMap.id ℂ E) (0 : K →L[ℂ] H)
  let c := sumMap (ContinuousLinearMap.id ℂ F) (0 : H →L[ℂ] K)
  let d := sumMap (ContinuousLinearMap.id ℂ F) (0 : K →L[ℂ] H)
  have e : Intertwines (sumAction A C) (sumAction B C)
      (sumMap T (ContinuousLinearMap.id ℂ H)) := by
    intro g x
    exact congrArg (fun y => WithLp.toLp 2 (y,C g x.ofLp.2)) (h g x.ofLp.1)
  have f : Intertwines (sumAction A D) (sumAction B D)
      (sumMap T (ContinuousLinearMap.id ℂ K)) := by
    intro g x
    exact congrArg (fun y => WithLp.toLp 2 (y,D g x.ofLp.2)) (h g x.ofLp.1)
  refine ⟨e,f,transfer_index _ _ _ _ _ _ u v e f a b c d ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_⟩
  · intro g x
    exact congrArg (fun y => WithLp.toLp 2 (A g x.ofLp.1,y)) (map_zero (D g)).symm
  · intro g x
    exact congrArg (fun y => WithLp.toLp 2 (A g x.ofLp.1,y)) (map_zero (C g)).symm
  · intro g x
    exact congrArg (fun y => WithLp.toLp 2 (B g x.ofLp.1,y)) (map_zero (D g)).symm
  · intro g x
    exact congrArg (fun y => WithLp.toLp 2 (B g x.ofLp.1,y)) (map_zero (C g)).symm
  · intro x hx
    have h₂ : x.ofLp.2 = 0 := congrArg (fun y => y.ofLp.2) hx
    exact congrArg (fun y => WithLp.toLp 2 (x.ofLp.1,y)) h₂.symm
  · intro x hx
    have h₂ : x.ofLp.2 = 0 := congrArg (fun y => y.ofLp.2) hx
    exact congrArg (fun y => WithLp.toLp 2 (x.ofLp.1,y)) h₂.symm
  · intro x
    refine ⟨WithLp.toLp 2 (0,x.ofLp.2),?_⟩
    change WithLp.toLp 2 (T 0,x.ofLp.2) =
      WithLp.toLp 2 (x.ofLp.1 - x.ofLp.1,x.ofLp.2 - 0)
    simp
  · intro x
    refine ⟨WithLp.toLp 2 (0,x.ofLp.2),?_⟩
    change WithLp.toLp 2 (T 0,x.ofLp.2) =
      WithLp.toLp 2 (x.ofLp.1 - x.ofLp.1,x.ofLp.2 - 0)
    simp
end IndexGeometry.GEO12.Equivariant

namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm
open scoped InnerProductSpace

/-! ### Faithfulness of the virtual representation coordinates

For finite-dimensional unitary actions, equality of traces gives an actual
equivariant isomorphism. We use the simultaneous orbit of a basis of each
space. If there were no nonzero intertwiner, its span would split as a direct
sum by equivariance of the orthogonal projection. The two trace functionals
agree on the span, which rules out such a splitting in positive dimension.
-/
namespace UnitaryCharacter
open Module

variable {G E F : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def op (A : Action G E) (g : G) : End ℂ E := (A g).toLinearEquiv.toLinearMap

private abbrev Copies (n : ℕ) (E : Type) := PiLp 2 (fun _ : Fin n => E)

private def diagonal (n : ℕ) (A : Action G E) : Action G (Copies n E) where
  toFun g := LinearIsometryEquiv.piLpCongrRight 2 (fun _ => A g)
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

private def place {n : ℕ} (i : Fin n) : E →ₗ[ℂ] Copies n E :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.single ℂ (fun _ => E) i)

private lemma place_sum {n : ℕ} (v : Copies n E) : ∑ i, place i (v i) = v := by
  unfold place
  simp only [LinearMap.comp_apply, ← map_sum, LinearMap.single_apply, Finset.univ_sum_single]
  rfl

private lemma offDiagonal {A : Action G E} {B : Action G F}
    (h : ∀ f : E →ₗ[ℂ] F, (∀ g x, f (A g x) = B g (f x)) → f = 0)
    {n m : ℕ} (T : Copies n E →ₗ[ℂ] Copies m F)
    (e : ∀ g x, T (diagonal n A g x) = diagonal m B g (T x)) (v : Copies n E) :
    T v = 0 := by
  rw [← place_sum v,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply PiLp.ext
  intro j
  let p : Copies m F →ₗ[ℂ] F :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin m => F) j).comp (WithLp.linearEquiv 2 ℂ _).toLinearMap
  have hp : p.comp (T.comp (place i)) = 0 := by
    apply h
    intro g x
    have eq : diagonal n A g (place i x) = place i (A g x) :=
      LinearIsometryEquiv.piLpCongrRight_single (p := 2) (fun _ => A g) i x
    change p (T (place i (A g x))) = _
    rw [← eq,e]
    rfl
  exact LinearMap.congr_fun hp (v i)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

private lemma orbitProject (A : Action G E) (x : E) :
    let K := Submodule.span ℂ (Set.range fun g => A g x)
    Intertwines A A K.starProjection := by
  intro K g y
  have h : K.map (op A g) = K := by
    rw [show K = _ from (rfl : K = Submodule.span ℂ (Set.range fun g => A g x)),
      Submodule.map_span, ← Set.range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨g*t,by change A (g*t) x = _; rw [map_mul]; rfl⟩
    · rintro ⟨t,rfl⟩
      refine ⟨g⁻¹*t,?_⟩
      change (A g * A (g⁻¹*t)) x = _
      rw [← map_mul,mul_inv_cancel_left]
  have s := Submodule.starProjection_map_apply (A g) K (A g y)
  change (K.map (op A g)).starProjection (A g y) = _ at s
  simp only [h,LinearIsometryEquiv.symm_apply_apply] at s
  exact s

private def diagonalTrace (b : Basis (Fin (finrank ℂ E)) ℂ E) :
    Copies (finrank ℂ E) E →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ E).comp
    ((b.constr ℂ).toLinearMap.comp (WithLp.linearEquiv 2 ℂ _).toLinearMap)

omit [FiniteDimensional ℂ E] in
private lemma diagonalTrace_apply (b : Basis (Fin (finrank ℂ E)) ℂ E)
    (f : End ℂ E) :
    diagonalTrace b (WithLp.toLp 2 fun i => f (b i)) = LinearMap.trace ℂ E f := by
  change LinearMap.trace ℂ E (b.constr ℂ fun i => f (b i)) = _
  exact congrArg _ (b.ext fun i => b.constr_basis ℂ _ _)

private lemma orbitSplit {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (R : Action G X) (S : Action G Y)
    (hn : ∀ f : X →ₗ[ℂ] Y, (∀ g x, f (R g x) = S g (f x)) → ∀ x, f x = 0)
    (rev : ∀ f : Y →ₗ[ℂ] X, (∀ g x, f (S g x) = R g (f x)) → ∀ x, f x = 0)
    (v : X) (w : Y) (a : X →ₗ[ℂ] ℂ) (b : Y →ₗ[ℂ] ℂ)
    (h : ∀ g, a (R g v) = b (S g w)) : a v = 0 := by
  let W := WithLp 2 (X × Y)
  let D := sumAction R S
  let z : W := WithLp.toLp 2 (v,w)
  let K := Submodule.span ℂ (Set.range fun g => D g z)
  let P := K.starProjection.toLinearMap
  have pe (g : G) (t : W) : P (D g t) = D g (P t) := orbitProject D z g t
  let i : X →ₗ[ℂ] W := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.inl ℂ X Y)
  let j : Y →ₗ[ℂ] W := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.inr ℂ X Y)
  let p : W →ₗ[ℂ] X := (LinearMap.fst ℂ X Y).comp (WithLp.linearEquiv 2 ℂ _).toLinearMap
  let q : W →ₗ[ℂ] Y := (LinearMap.snd ℂ X Y).comp (WithLp.linearEquiv 2 ℂ _).toLinearMap
  have h1 : q (P (i v)) = 0 := by
    refine hn (q.comp (P.comp i)) ?_ v
    intro g u
    have e : D g (i u) = i (R g u) :=
      congrArg (WithLp.toLp 2) (Prod.ext rfl (map_zero (S g)))
    exact congrArg q ((congrArg P e.symm).trans (pe g (i u)))
  have h2 : p (P (j w)) = 0 := by
    refine rev (p.comp (P.comp j)) ?_ w
    intro g u
    have e : D g (j u) = j (S g u) :=
      congrArg (WithLp.toLp 2) (Prod.ext (map_zero (R g)) rfl)
    exact congrArg p ((congrArg P e.symm).trans (pe g (j u)))
  have fix : P z = z :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨1, by change D 1 z = z; rw [map_one]; rfl⟩)
  have hv : i v ∈ K := by
    have e : i v + j w = z :=
      congrArg (WithLp.toLp 2) (Prod.ext (add_zero v) (zero_add w))
    rw [← e,map_add] at fix
    have he := congrArg p fix
    rw [map_add,map_add,h2,add_zero,show p (j w) = 0 from rfl,add_zero] at he
    exact Submodule.starProjection_eq_self_iff.mp
      (show P (i v) = i v from congrArg (WithLp.toLp 2) (Prod.ext he h1))
  let t := a.comp p - b.comp q
  have zero : K ≤ LinearMap.ker t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact sub_eq_zero.mpr (h g)
  have he : a v = b 0 := sub_eq_zero.mp (show a v - b 0 = 0 from zero hv)
  exact he.trans (map_zero _)

set_option maxHeartbeats 1200000 in
private lemma nonzeroMap [Nontrivial E] (A : Action G E) (B : Action G F)
    (ht : ∀ g, LinearMap.trace ℂ E (op A g) = LinearMap.trace ℂ F (op B g)) :
    ∃ f : E →ₗ[ℂ] F, (∀ g x, f (A g x) = B g (f x)) ∧ f ≠ 0 := by
  classical
  by_contra! hn
  have rev (f : F →ₗ[ℂ] E) (h : ∀ g x, f (B g x) = A g (f x)) : f = 0 := by
    have h' : Intertwines B A f.toContinuousLinearMap := h
    have e := hn f.toContinuousLinearMap.adjoint.toLinearMap h'.adjoint
    have e' : f.toContinuousLinearMap.adjoint = 0 := ContinuousLinearMap.ext (LinearMap.congr_fun e)
    have he := congrArg (ContinuousLinearMap.adjoint (𝕜 := ℂ)) e'
    rw [ContinuousLinearMap.adjoint_adjoint,map_zero] at he
    exact LinearMap.ext fun x => DFunLike.congr_fun he x
  let b := finBasis ℂ E
  let c := finBasis ℂ F
  let X := Copies (finrank ℂ E) E
  let Y := Copies (finrank ℂ F) F
  let R := diagonal (finrank ℂ E) A
  let S := diagonal (finrank ℂ F) B
  let v : X := WithLp.toLp 2 fun i => b i
  let w : Y := WithLp.toLp 2 fun i => c i
  have he : diagonalTrace b v = 0 :=
    orbitSplit R S (fun _ => offDiagonal hn _) (fun _ => offDiagonal rev _)
      v w (diagonalTrace b) (diagonalTrace c) (fun g =>
        (diagonalTrace_apply b (op A g)).trans ((ht g).trans (diagonalTrace_apply c (op B g)).symm))
  rw [show diagonalTrace b v = _ from diagonalTrace_apply b LinearMap.id,
    LinearMap.trace_id] at he
  exact (Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := E)).ne') he

def Stable (A : Action G E) (U : Submodule ℂ E) := ∀ g, ∀ x ∈ U, A g x ∈ U

variable {A : Action G E} {U : Submodule ℂ E}

omit [FiniteDimensional ℂ E] in
lemma Stable.back (h : Stable A U) (g : G) (x : E) (hx : x ∈ U) :
    ∃ y ∈ U, A g y = x := by
  refine ⟨A g⁻¹ x,h _ x hx,?_⟩
  change (A g * A g⁻¹) x = _
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

omit [FiniteDimensional ℂ E] in
lemma Stable.orth (h : Stable A U) : Stable A Uᗮ := by
  intro g x hx
  apply (U.mem_orthogonal _).mpr
  intro y hy
  obtain ⟨z,hz,rfl⟩ := h.back g y hy
  rw [(A g).inner_map_map]
  exact (U.mem_orthogonal _).mp hx z hz

def Stable.action (h : Stable A U) : Action G U where
  toFun g := {
    toLinearEquiv := (A g).toLinearEquiv.ofSubmodules U U (by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact h g y hy
      · exact h.back g x)
    norm_map' x := (A g).norm_map x }
  map_one' := by
    ext x
    change A 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g k := by
    ext x
    change A (g*k) x.val = A g (A k x.val)
    rw [map_mul]
    rfl

private lemma trace_congr {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (e : X ≃ₗ[ℂ] Y) (s : End ℂ X) (t : End ℂ Y)
    (he : ∀ x, e (s x) = t (e x)) :
    LinearMap.trace ℂ X s = LinearMap.trace ℂ Y t := by
  have h : e.conj s = t := by
    apply LinearMap.ext
    intro y
    change e (s (e.symm y)) = _
    rw [he,e.apply_symm_apply]
  exact (LinearMap.trace_conj' s e).symm.trans (congrArg _ h)

lemma trace_parts (h : Stable A U) (g : G) :
    LinearMap.trace ℂ E (op A g) = LinearMap.trace ℂ U (op h.action g) +
      LinearMap.trace ℂ Uᗮ (op h.orth.action g) := by
  rw [← LinearMap.trace_prodMap']
  symm
  apply trace_congr (U.prodEquivOfIsCompl _ U.isCompl_orthogonal)
  rintro ⟨x,y⟩
  exact (map_add (A g) x.val y.val).symm

omit [FiniteDimensional ℂ F] in
private lemma complementEquiv (f : E →ₗ[ℂ] F) :
    ∃ e : ↥(LinearMap.ker f)ᗮ ≃ₗ[ℂ] LinearMap.range f, ∀ x, (e x).val = f x.val := by
  let K := LinearMap.ker f
  let d := f.rangeRestrict.comp Kᗮ.subtype
  have hi : Function.Injective d := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have he : f x.val = 0 := congrArg Subtype.val (show d x = 0 from hx)
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext
      (Submodule.disjoint_def.mp K.isCompl_orthogonal.disjoint x.val he x.property))
  have hs : Function.Surjective d := by
    rintro ⟨_,x,rfl⟩
    obtain ⟨⟨u,v⟩,rfl⟩ := (K.prodEquivOfIsCompl _ K.isCompl_orthogonal).surjective x
    refine ⟨v,Subtype.ext ?_⟩
    change f v.val = f (u.val + v.val)
    rw [map_add,show f u.val = 0 from u.property,zero_add]
  exact ⟨LinearEquiv.ofBijective d ⟨hi,hs⟩,fun _ => rfl⟩

/-- A character determines a finite-dimensional unitary representation,
without any finiteness or topological hypothesis on the group. -/
theorem isomorphic (A : Action G E) (B : Action G F)
    (ht : ∀ g, LinearMap.trace ℂ E (op A g) = LinearMap.trace ℂ F (op B g)) :
    ∃ e : E ≃ₗ[ℂ] F, ∀ g x, e (A g x) = B g (e x) := by
  induction hnrank : finrank ℂ E using Nat.strong_induction_on generalizing E F with
  | h n ih =>
    cases subsingleton_or_nontrivial E with
    | inl sub =>
      have he := ht 1
      simp only [op,map_one] at he
      change LinearMap.trace ℂ E LinearMap.id = LinearMap.trace ℂ F LinearMap.id at he
      rw [LinearMap.trace_id,LinearMap.trace_id] at he
      let e : E ≃ₗ[ℂ] F := LinearEquiv.ofFinrankEq E F (by exact_mod_cast he)
      have : Subsingleton F := e.symm.injective.subsingleton
      exact ⟨e,fun _ _ => Subsingleton.elim _ _⟩
    | inr ne =>
      obtain ⟨f,hf,hn⟩ := nonzeroMap A B ht
      have hk : Stable A (LinearMap.ker f) := by
        intro g x hx
        change f (A g x) = 0
        rw [hf,show f x = 0 from hx,map_zero]
      have hr : Stable B (LinearMap.range f) := by
        rintro g _ ⟨x,rfl⟩
        exact ⟨_,hf g x⟩
      obtain ⟨d,hd⟩ := complementEquiv f
      have hd' (g : G) (x) : d (hk.orth.action g x) = hr.action g (d x) := by
        apply Subtype.ext
        rw [hd]
        change f (A g x.val) = B g (d x).val
        rw [hf,hd]
      have hsmall : finrank ℂ (LinearMap.ker f) < n := hnrank ▸
        Submodule.finrank_lt (fun he => hn (LinearMap.ker_eq_top.mp he))
      have ht' (g : G) : LinearMap.trace ℂ _ (op hk.action g) =
          LinearMap.trace ℂ _ (op hr.orth.action g) := by
        have h := ht g
        rw [trace_parts hk,trace_parts hr,trace_congr d (op hk.orth.action g) (op hr.action g) (hd' g),add_comm] at h
        exact add_left_cancel h
      obtain ⟨e,he⟩ := ih _ hsmall hk.action hr.orth.action ht' rfl
      let a := (LinearMap.ker f).prodEquivOfIsCompl _ (LinearMap.ker f).isCompl_orthogonal
      let b := (LinearMap.range f)ᗮ.prodEquivOfIsCompl _ (LinearMap.range f).isCompl_orthogonal.symm
      refine ⟨a.symm.trans ((e.prodCongr d).trans b),?_⟩
      intro g x
      obtain ⟨⟨u,v⟩,rfl⟩ := a.surjective x
      have ha : A g (a (u,v)) = a (hk.action g u, hk.orth.action g v) :=
        map_add (A g) u.val v.val
      rw [ha]
      simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply,
        he,hd']
      exact (map_add (B g) (e u).val (d v).val).symm


lemma trace_sum (A : Action G E) (B : Action G F) (g : G) :
    LinearMap.trace ℂ _ (op (sumAction A B) g) =
      LinearMap.trace ℂ _ (op A g) + LinearMap.trace ℂ _ (op B g) := by
  rw [← LinearMap.trace_prodMap']
  exact trace_congr (WithLp.linearEquiv 2 ℂ (E × F)) _ _ (fun _ => rfl)

private lemma eig_prod (s : End ℂ E) (t : End ℂ F) (z : ℂ) :
    finrank ℂ (End.eigenspace (s.prodMap t) z) =
      finrank ℂ (End.eigenspace s z) + finrank ℂ (End.eigenspace t z) := by
  let e : End.eigenspace (s.prodMap t) z ≃ₗ[ℂ] (End.eigenspace s z × End.eigenspace t z) := {
    toFun x := (⟨x.val.1,End.mem_eigenspace_iff.mpr
      (congrArg Prod.fst (End.mem_eigenspace_iff.mp x.property))⟩,
      ⟨x.val.2,End.mem_eigenspace_iff.mpr
      (congrArg Prod.snd (End.mem_eigenspace_iff.mp x.property))⟩)
    invFun x := ⟨(x.1.val,x.2.val),End.mem_eigenspace_iff.mpr
      (Prod.ext (End.mem_eigenspace_iff.mp x.1.property) (End.mem_eigenspace_iff.mp x.2.property))⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [e.finrank_eq,finrank_prod]

end UnitaryCharacter

open UnitaryCharacter
open private eigDim kernelDim from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSmoothTransfer

variable {G E F H K : Type} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : Action G E} {B : Action G F} {C : Action G H} {D : Action G K}
  {T : E →L[ℂ] F} {S : H →L[ℂ] K}

omit [CompleteSpace E] [CompleteSpace F] in
private lemma stableKer (h : Intertwines A B T) : Stable A T.ker := by
  intro g x hx
  change T (A g x) = 0
  rw [h,show T x = 0 from hx,map_zero]

/-- Equality in the signed multiplicity model is exactly equality of
virtual representations. The positive kernel of each operator plus the
negative kernel of the other are equivariantly isomorphic. -/
theorem index_eq_iff (ht : IsFredholm T) (et : Intertwines A B T)
    (hs : IsFredholm S) (es : Intertwines C D S) :
    index A B T ht et = index C D S hs es ↔
    ∃ e : (T.ker × S.adjoint.ker) ≃ₗ[ℂ] (S.ker × T.adjoint.ker), ∀ g x,
      e ((kernelRep et g).prodMap (kernelRep es.adjoint g) x) =
        (kernelRep es g).prodMap (kernelRep et.adjoint g) (e x) := by
  have : FiniteDimensional ℂ T.ker := ht.2.1
  have : FiniteDimensional ℂ T.adjoint.ker := ht.adjoint.2.1
  have : FiniteDimensional ℂ S.ker := hs.2.1
  have : FiniteDimensional ℂ S.adjoint.ker := hs.adjoint.2.1
  constructor
  · intro h
    let R := sumAction (stableKer et).action (stableKer es.adjoint).action
    let Q := sumAction (stableKer es).action (stableKer et.adjoint).action
    have htq (g : G) : LinearMap.trace ℂ _ (op R g) = LinearMap.trace ℂ _ (op Q g) := by
      have eq := character A B T ht et g
      rw [h,character C D S hs es g] at eq
      rw [trace_sum,trace_sum]
      exact (sub_eq_sub_iff_add_eq_add.mp eq.symm)
    obtain ⟨d,hd⟩ := isomorphic R Q htq
    exact ⟨((WithLp.linearEquiv 2 ℂ _).symm.trans d).trans (WithLp.linearEquiv 2 ℂ _),
      fun g x => congrArg (WithLp.ofLp) (hd g (WithLp.toLp 2 x))⟩
  · rintro ⟨e,he⟩
    funext g z
    have h := eigDim e ((kernelRep et g).prodMap (kernelRep es.adjoint g))
      ((kernelRep es g).prodMap (kernelRep et.adjoint g)) (he g) z
    rw [eig_prod,eig_prod] at h
    unfold index
    rw [← kernelDim et,← kernelDim et.adjoint,← kernelDim es,← kernelDim es.adjoint]
    omega

end IndexGeometry.GEO12.Equivariant

namespace IndexGeometry.GEO12.Equivariant
variable {G : Type} [TopologicalSpace G] [CompactSpace G]

/-- The countability used to form invariant Hilbert realizations follows
from the continuous faithful matrix presentation of the compact group. -/
theorem secondCountableOfMatrix {ι : Type} [Fintype ι] (ρ : G → Matrix ι ι ℝ)
    (hc : ∀ i j, Continuous (fun g => ρ g i j)) (inj : Function.Injective ρ) :
    SecondCountableTopology G := by
  let f : G → (ι × ι) → ℝ := fun g i => ρ g i.1 i.2
  have cf : Continuous f := continuous_pi fun i => hc i.1 i.2
  have hf : Function.Injective f := by
    intro x y h
    apply inj
    ext i j
    exact congrFun h (i,j)
  exact (cf.isClosedEmbedding hf).isEmbedding.secondCountableTopology
end IndexGeometry.GEO12.Equivariant

/-! ### The index of a geometric symbol

All the analytic and geometric inputs to the relative construction are now
available. The following statements discharge those inputs. In particular the
Sobolev spaces below are available for any pair of equivariant summands.
Their original chart norms need not be invariant.
-/

namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm MeasureTheory Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    {I : ModelWithCorners ℝ L H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} {d : PositiveDensity U} {ν : Sobolev.DensityMeasure d}

theorem kernel_continuous {G E F : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {A : Action G E} {B : Action G F} {T : E →L[ℂ] F} (h : Intertwines A B T)
    (ha : Continuous fun p : G × E => A p.1 p.2) :
    Continuous fun p : G × T.ker => kernelRep h p.1 p.2 :=
  (ha.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The original order-zero completion of each summand admits an equivalent
invariant Hilbert norm with jointly continuous action. -/
theorem invariantSobolev (hu : Closed U) (a : SummandAction (G := G) I D)
    (ν : Sobolev.DensityMeasure d) (P : Sobolev.Partition D.B univ) (Z : Sobolev.Scale.Model d P 0) :
    ∃ X : InvariantSpace ν a, X.partition = P ∧ HEq X.model Z :=
  invariantSpace unitarize I hu a ν P Z

/-- A simultaneous choice of density and invariant realizations, for arbitrary
smooth equivariant summands, including the identity summands of full bundles. -/
theorem invariantModels (I : ModelWithCorners ℝ L H) [LieGroup I ∞ G]
    [ContMDiffSMul I U.model ∞ G U] (hu : Closed U) :
    ∃ (d : PositiveDensity U) (ν : Sobolev.DensityMeasure d),
      ∀ (D : Psi.Summand U) (a : SummandAction (G := G) I D), Nonempty (InvariantSpace ν a) :=
  commonDensity unitarize hu I

section Haar
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (X : InvariantSpace ν a) (Y : InvariantSpace ν b)
include μ

/-- The vectorwise Haar integral of any lift is a classical equivariant
quantization, compactly close to the given lift. It also preserves two-sided
support in any invariant compact set. -/
theorem haarQuantization (hu : Closed U) (σ : D.Symb T) (hi : InvariantSymbol a b σ)
    (hs : Psi.HomogeneousSymbol 0 (extendSym σ)) :
    (∃ A, Quantization X Y σ A) ∧
    (∀ (P : D.Op T) (A : HilbOp X Y), Principal 0 P σ → Realizes X Y P A →
      ∃ B, Averaged X Y μ P A σ B ∧ IsCompactOperator (B-A) ∧
        (SymbolInvertible σ → IsFredholm B)) ∧
    ∀ K : Set U, IsCompact K → (∀ g : G, ∀ x ∈ K, g • x ∈ K) →
    ∀ f : U → ℂ, ScalarOn U univ f → tsupport f ⊆ K →
    (∀ x ξ, ξ ≠ 0 → σ x ξ ≠ 0 → f x = 1) →
    ∃ P A B, Principal 0 P σ ∧ Realizes X Y P A ∧ SupportedIn P K ∧ Averaged X Y μ P A σ B :=
  averageQuantization strongAverage path perturbation I μ hu X Y σ hi hs

/-- A smooth invariant symbol path has a norm-continuous averaged lift.
For elliptic paths all choices of equivariant endpoint operators agree in index. -/
theorem haarHomotopy (hu : Closed U) (σ : ℝ → D.Symb T)
    (hs : Psi.SmoothPath 0 (fun t => extendSym (σ t)))
    (hi : ∀ t ∈ Icc (0:ℝ) 1, InvariantSymbol a b (σ t)) :
    ∃ P : ℝ → D.Op T, ∃ A B : ℝ → HilbOp X Y,
      ContinuousOn A (Icc 0 1) ∧ ContinuousOn B (Icc 0 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Principal 0 (P t) (σ t) ∧ Realizes X Y (P t) (A t) ∧
        Averaged X Y μ (P t) (A t) (σ t) (B t) ∧
        (SymbolInvertible (σ t) → IsFredholm (B t))) ∧
      ((∀ t ∈ Icc (0:ℝ) 1, SymbolInvertible (σ t)) →
        ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ V W : HilbOp X Y,
        Quantization X Y (σ x) V → Quantization X Y (σ y) W →
        ∀ (ev : Intertwines X.unitary.u Y.unitary.u V) (ew : Intertwines X.unitary.u Y.unitary.u W),
        ∃ (hv : IsFredholm V) (hw : IsFredholm W),
          index X.unitary.u Y.unitary.u V hv ev = index X.unitary.u Y.unitary.u W hw ew) :=
  averageHomotopy strongAverage path perturbation I μ hu X Y σ hs hi

end Haar

namespace Relative
/-- The two finite-dimensional representations can equivalently be computed
on the algebraic kernel and cokernel of the smooth operator. -/
def KernelComparison {G V W E F : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {P : V →ₗ[ℂ] W} {A : E →L[ℂ] F} (R : RegularModel G P A) : Prop :=
  (∃ e : LinearMap.ker P ≃ₗ[ℂ] A.ker,
    ∀ g x, e (R.onKer g x) = kernelRep R.inter g (e x)) ∧
  (∃ e : (W ⧸ LinearMap.range P) ≃ₗ[ℂ] A.adjoint.ker,
    ∀ g y, e (R.onCoker g y) = kernelRep R.inter.adjoint g (e y))

variable {p : Seam a b} {k : G → ℂ → ℤ}

/-- A continuous closed relative symbol has a unique value, computed by every
smooth representative in its relative homotopy class, in all invariant models. -/
theorem closedValue (hu : Closed U) (p : Seam a b) :
    ∃! k, ClosedValue p k :=
  closedValueUnique cutoff unitarize strongAverage path perturbation hu p

theorem computesOfPath (hu : Closed U) (hk : ClosedValue p k)
    {q : Seam a b} (h : Path p q) (hq : Psi.HomogeneousSymbol 0 (extendSym (q.s 1))) :
    Computes q k :=
  (closedValueComputes cutoff unitarize strongAverage path perturbation hu q hq k).mp
    ((closedValuePath h k).mp hk)

/-- One can use an actual equivariant classical lift on any pair of invariant
Sobolev realizations. Both smooth kernel and smooth cokernel compare
equivariantly with the Hilbert kernel and adjoint kernel. -/
theorem classicalIndex (hu : Closed U) (hk : ClosedValue p k)
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b) :
    ∃ q : Seam a b, Path p q ∧ ∃ l : Lift X Y q,
      l.value = k ∧ l.model.smoothIndex = k ∧
      KernelComparison l.model ∧
      FiniteDimensional ℂ l.A.ker ∧ FiniteDimensional ℂ l.A.adjoint.ker ∧
      (Continuous fun z : G × l.A.ker => kernelRep l.model.inter z.1 z.2) ∧
      (Continuous fun z : G × l.A.adjoint.ker => kernelRep l.model.inter.adjoint z.1 z.2) ∧
      ∀ g, (∑ᶠ z : ℂ, (k g z : ℂ) * z) =
        LinearMap.trace ℂ l.A.ker (kernelRep l.model.inter g) -
        LinearMap.trace ℂ l.A.adjoint.ker (kernelRep l.model.inter.adjoint g) := by
  obtain ⟨q,h,hq,c⟩ := hk
  obtain ⟨l⟩ := liftExists X Y strongAverage path perturbation hu hq
  have e := computesUnique X Y (l.computes perturbation hu) c
  obtain ⟨i,j,eq⟩ := smoothComparison l.model
  refine ⟨q,h,l,e,eq.trans e,⟨i,j⟩,l.model.fred.2.1,l.model.fred.adjoint.2.1,?_,?_,?_⟩
  · apply kernel_continuous
    rw [l.left]
    exact X.unitary.continuous
  · apply kernel_continuous
    rw [l.right]
    exact Y.unitary.continuous
  rw [← e]
  exact character _ _ _ l.model.fred l.model.inter

end Relative
open Relative

omit [SecondCountableTopology G] in
/-- Equivariant excision. Each compactly supported relative symbol has an
index independent of the closed extension, the homotopy, the stabilization,
the choice of equivariant quantization and the invariant Hilbert realization.
The last clause constructs such an extension for every equivariant inclusion. -/
theorem analyticIndex {ι : Type} [Fintype ι] (I : ModelWithCorners ℝ L H)
    [LieGroup I ∞ G] (ρ : G → Matrix ι ι ℝ) (hc : ∀ i j, Continuous (fun g => ρ g i j))
    (hm : ∀ g h, ρ (g*h) = ρ g * ρ h) (inj : Function.Injective ρ) :
    ∃ ind : Assignment I G, ∀ {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
      {D T : Psi.Summand U} {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
      (p : Seam a b),
    (∀ q : Seam a b, Path p q → ind p = ind q) ∧
    (Closed U → ClosedValue p (ind p) ∧
      (Psi.HomogeneousSymbol 0 (extendSym (p.s 1)) → Computes p (ind p))) ∧
    ∀ {M : Manifold} [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
      (i : D01_02.Inclusion U M), Closed M → (∀ (g : G) x, i.f (g • x) = g • i.f x) →
    (∀ {S R : Psi.Summand M} {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
      (q : Seam c e), Nonempty (Extension i p q) → ind p = ind q) ∧
    (∃ (p' : Seam a b) (S R : Psi.Summand M)
      (c : SummandAction (G := G) I S) (e : SummandAction (G := G) I R) (q : Seam c e),
      Path p p' ∧ Flat p' ∧ Nonempty (Extension i p' q) ∧ Flat q ∧
      Psi.HomogeneousSymbol 0 (extendSym (q.s 1)) ∧
      (∃ (d : PositiveDensity M) (ν : Sobolev.DensityMeasure d),
        Nonempty (InvariantSpace ν c) ∧ Nonempty (InvariantSpace ν e)) ∧ Computes q (ind p)) := by
  let := secondCountableOfMatrix ρ hc inj
  obtain ⟨ind,h⟩ := geometricExcision cutoff splitting bundle (@sum_index)
    unitarize strongAverage path perturbation I ρ hc hm inj
  refine ⟨ind,?_⟩
  intro U _ _ D T a b p
  refine ⟨(h p).1,fun hu => ⟨?_,(h p).2.1 hu⟩,(h p).2.2⟩
  obtain ⟨_,⟨q,hq,sq,_⟩,_⟩ := closedValue hu p
  refine ⟨q,hq,sq,?_⟩
  change Computes q (ind p)
  rw [(h p).1 q hq]
  exact (h q).2.1 hu sq

namespace Relative
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    {I : ModelWithCorners ℝ L H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
open private ambientValues closed_mem from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantExcision

/-- A value witnessed by a closed extension of a representative of the
relative homotopy class. This formulation only uses indices on closed models. -/
def Value (p : Seam a b) (k : G → ℂ → ℤ) : Prop := k ∈ ambientValues p

lemma ClosedValue.value {p : Seam a b} {k : G → ℂ → ℤ} (h : ClosedValue p k) (hu : Closed U) :
    Value p k := closed_mem hu h

lemma Value.ofPath {p q : Seam a b} {k : G → ℂ → ℤ} (h : Value p k) (hp : Path p q) :
    Value q k := by
  obtain ⟨s,ps,w⟩ := h
  exact ⟨s,hp.symm.trans ps,w⟩

section Matrix
variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    {ι : Type} [Fintype ι] (ρ : G → Matrix ι ι ℝ)
    (hc : ∀ i j, Continuous (fun g => ρ g i j))
    (hm : ∀ g h, ρ (g*h) = ρ g * ρ h) (hi : Function.Injective ρ)
include ρ hc hm hi

theorem Value.unique {p : Seam a b} {k j : G → ℂ → ℤ} (v : Value p k) (w : Value p j) : k = j := by
  let := secondCountableOfMatrix ρ hc hi
  obtain ⟨s,ps,M,_,_,hM,i,ei,S,R,c,e,q,⟨m⟩,vq⟩ := v
  obtain ⟨t,pt,N,_,_,hN,l,el,B,C,f,g,r,⟨n⟩,vr⟩ := w
  exact extensionComparison cutoff splitting bundle (@sum_index) unitarize strongAverage
    path perturbation I ρ hc hm hi s t (ps.symm.trans pt) hM hN i l ei el q r m n k j vq vr

theorem valueExistsUnique (p : Seam a b)
    {M : Manifold} [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    (i : D01_02.Inclusion U M) (hM : Closed M) (ei : ∀ (g : G) x, i.f (g • x) = g • i.f x) :
    ∃! k, Value p k := by
  obtain ⟨ind,h⟩ := analyticIndex I ρ hc hm hi
  obtain ⟨s,S,R,c,e,q,ps,_,m,_,hq,_,cq⟩ := ((h p).2.2 i hM ei).2
  have v : Value p (ind p) :=
    ⟨s,ps,M,inferInstance,inferInstance,hM,i,ei,S,R,c,e,q,m,q,Path.refl q,hq,cq⟩
  exact ⟨ind p,v,fun _ w => Value.unique ρ hc hm hi w v⟩

end Matrix
end Relative

end IndexGeometry.GEO12.Equivariant

/-! ### Additivity for geometric symbols -/

namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm
namespace RegularModel
variable {G X Y U V W Z E F H K L N : Type} [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup N] [InnerProductSpace ℂ N] [CompleteSpace N]
  {P : X →ₗ[ℂ] Y} {Q : U →ₗ[ℂ] V} {R : W →ₗ[ℂ] Z}
  {A : E →L[ℂ] F} {B : H →L[ℂ] K} {C : L →L[ℂ] N}

/-- Direct sum on smooth cores, with arbitrary invariant realizations of
the component and total operators. No boundedness of the smooth comparison
maps between the chosen completions is required. -/
theorem sum (l : RegularModel G P A) (m : RegularModel G Q B) (r : RegularModel G R C)
    (u : (X × U) ≃ₗ[ℂ] W) (v : (Y × V) ≃ₗ[ℂ] Z)
    (eu : ∀ g x y, u (l.src g x,m.src g y) = r.src g (u (x,y)))
    (ev : ∀ g x y, v (l.dst g x,m.dst g y) = r.dst g (v (x,y)))
    (block : ∀ x y, R (u (x,y)) = v (P x,Q y)) :
    index r.A r.B C r.fred r.inter =
      index l.A l.B A l.fred l.inter + index m.A m.B B m.fred m.inter := by
  obtain ⟨hf,he,hs⟩ := sum_index l.A l.B m.A m.B A B l.fred m.fred l.inter m.inter
  let i := (WithLp.prodContinuousLinearEquiv 2 ℂ E H).symm
  let j := (WithLp.prodContinuousLinearEquiv 2 ℂ F K).symm
  let s : RegularModel G (P.prodMap Q) (sumMap A B) := {
    src := l.src.prod m.src
    dst := l.dst.prod m.dst
    A := sumAction l.A m.A
    B := sumAction l.B m.B
    i := i.toLinearEquiv.toLinearMap.comp (l.i.prodMap m.i)
    j := j.toLinearEquiv.toLinearMap.comp (l.j.prodMap m.j)
    injI := i.injective.comp (l.injI.prodMap m.injI)
    injJ := j.injective.comp (l.injJ.prodMap m.injJ)
    denseI := i.surjective.denseRange.comp (l.denseI.prodMap m.denseI) i.continuous
    denseJ := j.surjective.denseRange.comp (l.denseJ.prodMap m.denseJ) j.continuous
    equivI := fun g x => congrArg i (Prod.ext (l.equivI g x.1) (m.equivI g x.2))
    equivJ := fun g y => congrArg j (Prod.ext (l.equivJ g y.1) (m.equivJ g y.2))
    extend := fun x => congrArg j (Prod.ext (l.extend x.1) (m.extend x.2))
    fred := hf
    inter := he
    regular := by
      rintro x ⟨y,hy⟩
      obtain ⟨a,ha⟩ := l.regular x.fst ⟨y.1,congrArg WithLp.fst hy⟩
      obtain ⟨b,hb⟩ := m.regular x.snd ⟨y.2,congrArg WithLp.snd hy⟩
      exact ⟨(a,b),congrArg i (Prod.ext ha hb)⟩ }
  refine Eq.trans ?_ hs
  symm
  apply smoothTransferUnbundled s r u.toLinearMap v.toLinearMap u.symm.toLinearMap v.symm.toLinearMap
  · exact fun x => block x.1 x.2
  · intro w
    obtain ⟨⟨x,y⟩,rfl⟩ := u.surjective w
    change P.prodMap Q (u.symm (u (x,y))) = v.symm (R (u (x,y)))
    rw [block,u.symm_apply_apply,v.symm_apply_apply]
    rfl
  · exact fun g x => eu g x.1 x.2
  · exact fun g x => ev g x.1 x.2
  · exact fun x _ => u.symm_apply_apply x
  · intro y
    change y - v.symm (v y) ∈ _
    rw [v.symm_apply_apply,sub_self]
    exact Submodule.zero_mem _
  · exact fun x _ => u.apply_symm_apply x
  · intro y
    change y - v (v.symm y) ∈ _
    rw [v.apply_symm_apply,sub_self]
    exact Submodule.zero_mem _
end RegularModel

namespace Relative
open Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    {I : ModelWithCorners ℝ L H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T F B S R : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} {c : SummandAction (G := G) I F}
    {d : SummandAction (G := G) I B} {e : SummandAction (G := G) I S}
    {f : SummandAction (G := G) I R}

namespace DirectSum
variable (u : SumIdentification a c e) (v : SumIdentification b d f)

def symbol (σ : D.Symb T) (τ : F.Symb B) : S.Symb R := fun x ξ =>
  (v.inl.f x).comp ((σ x ξ).comp (u.fst.f x)) +
    (v.inr.f x).comp ((τ x ξ).comp (u.snd.f x))

omit [ContMDiffSMul I U.model ∞ G U] in
lemma apply (σ : D.Symb T) (τ : F.Symb B) (x : U) (ξ : Cotangent U x) (z : S.fiber x) :
    symbol u v σ τ x ξ z =
      v.inl.f x (σ x ξ (u.fst.f x z)) + v.inr.f x (τ x ξ (u.snd.f x z)) := rfl

omit [ContMDiffSMul I U.model ∞ G U] in
lemma pair (σ : D.Symb T) (τ : F.Symb B) (x : U) (ξ : Cotangent U x)
    (z : D.fiber x) (w : F.fiber x) :
    symbol u v σ τ x ξ (u.inl.f x z + u.inr.f x w) =
      v.inl.f x (σ x ξ z) + v.inr.f x (τ x ξ w) := by
  rw [apply,u.first,u.second]

def fibers (x : U) : (D.fiber x × F.fiber x) ≃ₗ[ℂ] S.fiber x where
  toLinearMap := (u.inl.f x).coprod (u.inr.f x)
  invFun z := (u.fst.f x z,u.snd.f x z)
  left_inv z := Prod.ext (u.first x z.1 z.2) (u.second x z.1 z.2)
  right_inv z := u.total x z

lemma continuous_mono {K W : Set U} (h : K ⊆ W) {p : ℝ → ℝ → D.Symb T}
    (hp : ContinuousSeam K p) : ContinuousSeam W p :=
  fun i w => (hp i w).mono fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.mono h⟩

open Stabilize Exterior LocalApprox in
lemma continuous {K : Set U} (p : ℝ → ℝ → D.Symb T) (q : ℝ → ℝ → F.Symb B)
    (hp : ContinuousSeam K p) (hq : ContinuousSeam K q) :
    ContinuousSeam K (fun t r => symbol u v (p t r) (q t r)) := by
  intro i w z hz
  let y := z.2.1
  have cx : ContinuousAt (fun t : Params U => t.2.1) z := continuous_snd.fst.continuousAt
  have l := ((arrowCont u.fst i y y hz.2.1.1.2 (D.B.covers y)).comp cx).clm_apply
    (continuousAt_const (y := w))
  have r := ((arrowCont u.snd i y y hz.2.1.1.2 (F.B.covers y)).comp cx).clm_apply
    (continuousAt_const (y := w))
  have cl := (symCont (S := S) (R := R) p hp i z hz).clm_apply l.continuousWithinAt
  have cr := (symCont (S := S) (R := R) q hq i z hz).clm_apply r.continuousWithinAt
  have H₁ := ((arrowCont v.inl y i y (T.B.covers y) hz.2.1.2).comp cx).continuousWithinAt.clm_apply cl
  have H₂ := ((arrowCont v.inr y i y (B.B.covers y) hz.2.1.2).comp cx).continuousWithinAt.clm_apply cr
  have eq (t : Params U) (x : U) (η : Cotangent U x) (z' : S.fiber x) :
      incl R i x (symbol u v (p t.1 t.2.2.1) (q t.1 t.2.2.1) x η z') =
      incl R i x (v.inl.f x (proj T y x (incl T y x
        (p t.1 t.2.2.1 x η (proj D y x (incl D y x (u.fst.f x z'))))))) +
      incl R i x (v.inr.f x (proj B y x (incl B y x
        (q t.1 t.2.2.1 x η (proj F y x (incl F y x (u.snd.f x z'))))))) := by
    rw [apply,map_add,retract,retract,retract,retract]
  exact (H₁.add H₂).congr
    (fun t _ => eq t _ (cov i t.2.1 t.2.2.2) (proj S i t.2.1 w))
    (eq z _ (cov i z.2.1 z.2.2.2) (proj S i z.2.1 w))

/-- The diagonal direct sum of relative symbols on the union of their supports. -/
def seam (p : Seam a b) (q : Seam c d) : Seam e f where
  K := p.K ∪ q.K
  compact := p.compact.union q.compact
  stable g x hx := hx.imp (p.stable g x) (q.stable g x)
  s r := symbol u v (p.s r) (q.s r)
  continuous := continuous u v _ _ (continuous_mono subset_union_left p.continuous)
    (continuous_mono subset_union_right q.continuous)
  iso x r ξ hx := by
    let m := LinearEquiv.ofBijective (p.s r x ξ) (p.iso x r ξ (hx.mono subset_union_left))
    let n := LinearEquiv.ofBijective (q.s r x ξ) (q.iso x r ξ (hx.mono subset_union_right))
    exact (((fibers u x).symm.trans (m.prodCongr n)).trans (fibers v x)).bijective
  rays x r ξ hx t ht := by
    apply LinearMap.ext
    intro z
    rw [apply,apply,p.rays x r ξ (hx.mono subset_union_left) t ht,
      q.rays x r ξ (hx.mono subset_union_right) t ht]
  center x hx ξ := by
    apply LinearMap.ext
    intro z
    rw [apply,apply,p.center x (fun h => hx (.inl h)),q.center x (fun h => hx (.inr h))]
  invariant g x r ξ hx := by
    apply LinearMap.ext
    intro z
    change f.act g x (symbol u v (p.s r) (q.s r) (g⁻¹ • x)
      (Excision.push (backMap I g) x ξ) (inverseAct e g x z)) = _
    erw [apply,map_add,← v.inl.equiv,← v.inr.equiv,Stabilize.inverse_arrow,
      Stabilize.inverse_arrow,apply]
    exact congrArg₂ (fun z w => v.inl.f x z + v.inr.f x w)
      (LinearMap.congr_fun (p.invariant g x r ξ (hx.mono subset_union_left)) (u.fst.f x z))
      (LinearMap.congr_fun (q.invariant g x r ξ (hx.mono subset_union_right)) (u.snd.f x z))

lemma homotopy {p p' : Seam a b} {q q' : Seam c d} (h : Path p p') (j : Path q q') :
    Path (seam u v p q) (seam u v p' q') := by
  obtain ⟨K,hK,sK,k,k',l,hl,sl,el⟩ := h
  obtain ⟨W,hW,sW,w,w',m,hm,sm,em⟩ := j
  refine ⟨K ∪ W,hK.union hW,fun g x hx => hx.imp (sK g x) (sW g x),
    union_subset_union k w,union_subset_union k' w',fun t => seam u v (l t) (m t),
    continuous u v _ _ (continuous_mono subset_union_left hl) (continuous_mono subset_union_right hm),
    fun t ht => union_subset_union (sl t ht) (sm t ht),?_⟩
  intro x r ξ hx
  obtain ⟨hl₀,hl₁⟩ := el x r ξ (hx.mono subset_union_left)
  obtain ⟨hm₀,hm₁⟩ := em x r ξ (hx.mono subset_union_right)
  constructor <;> apply LinearMap.ext <;> intro z <;>
    simp only [seam,apply,hl₀,hl₁,hm₀,hm₁]

variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]

def operator (P : D.Op T) (Q : F.Op B) : S.Op R :=
  v.inl.op.comp (P.comp u.fst.op) + v.inr.op.comp (Q.comp u.snd.op)

lemma operator_pair (P : D.Op T) (Q : F.Op B) (x : D.sections) (y : F.sections) :
    operator u v P Q (u.sections (x,y)) = v.sections (P x,Q y) := by
  have h := u.sections.symm_apply_apply (x,y)
  have hl : u.fst.op (u.sections (x,y)) = x := congrArg Prod.fst h
  have hr : u.snd.op (u.sections (x,y)) = y := congrArg Prod.snd h
  change v.inl.op (P (u.fst.op (u.sections (x,y)))) +
      v.inr.op (Q (u.snd.op (u.sections (x,y)))) = _
  rw [hl,hr]
  rfl

lemma equiv_sections {δ : PositiveDensity U} {ν : Sobolev.DensityMeasure δ}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν c) (Z : InvariantSpace ν e)
    (g : G) (x : D.sections) (y : F.sections) :
    u.sections (X.rep g x,Y.rep g y) = Z.rep g (u.sections (x,y)) := by
  change u.inl.op (X.rep g x) + u.inr.op (Y.rep g y) = Z.rep g (u.inl.op x + u.inr.op y)
  rw [map_add,u.inl.op_equiv X Z,u.inr.op_equiv Y Z]


/-- The sum of arbitrary continuous closed symbols is evaluated by the sum
of their virtual representations. The smooth maps used to identify the
direct sums can be chosen independently in source and target. -/
theorem add (hu : Closed U) {p : Seam a b} {q : Seam c d} {k j : G → ℂ → ℤ}
    (hp : ClosedValue p k) (hq : ClosedValue q j) :
    ClosedValue (seam u v p q) (k + j) := by
  obtain ⟨p',pp,hp',cp⟩ := hp
  obtain ⟨q',qq,hq',cq⟩ := hq
  obtain ⟨δ,ν,spaces⟩ := invariantModels (G := G) I hu
  obtain ⟨X⟩ := spaces D a
  obtain ⟨Y⟩ := spaces T b
  obtain ⟨Z⟩ := spaces F c
  obtain ⟨W⟩ := spaces B d
  obtain ⟨M⟩ := spaces S e
  obtain ⟨N⟩ := spaces R f
  obtain ⟨l⟩ := liftExists X Y strongAverage path perturbation hu hp'
  obtain ⟨m⟩ := liftExists Z W strongAverage path perturbation hu hq'
  have kl : l.value = k := computesUnique X Y (l.computes perturbation hu) cp
  have jm : m.value = j := computesUnique Z W (m.computes perturbation hu) cq
  have hs : Principal 0 (operator u v l.P m.P) ((seam u v p' q').s 1) :=
    principal_add hu
      (principal_comp hu (principal_comp hu (u.fst.principal hu) l.principal) (v.inl.principal hu))
      (principal_comp hu (principal_comp hu (u.snd.principal hu) m.principal) (v.inr.principal hu))
  have he (g : G) (s : S.sections) :
      operator u v l.P m.P (M.rep g s) = N.rep g (operator u v l.P m.P s) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := u.sections.surjective s
    rw [← equiv_sections u X Z M,operator_pair,operator_pair,← equiv_sections v Y W N,
      ← l.src,← l.dst,← m.src,← m.dst,l.model.commutes,m.model.commutes]
  obtain ⟨r,hr⟩ := liftSpecified M N hu (p := seam u v p' q') hs he
  have eq : r.value = l.value + m.value := by
    apply RegularModel.sum l.model m.model r.model u.sections v.sections
    · rw [l.src,m.src,r.src]
      exact equiv_sections u X Z M
    · rw [l.dst,m.dst,r.dst]
      exact equiv_sections v Y W N
    · rw [hr]
      exact operator_pair u v l.P m.P
  refine ⟨seam u v p' q',homotopy u v pp qq,LocalTriple.Construction.principal_hom hs,?_⟩
  rw [← kl,← jm,← eq]
  exact r.computes perturbation hu

omit [SecondCountableTopology G] in
/-- Both smooth sum presentations exist for compact matrix groups. -/
theorem exists_sum {ι : Type} [Fintype ι] (ρ : G → Matrix ι ι ℝ)
    (hc : ∀ i j, Continuous (fun g => ρ g i j)) (hm : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hi : Function.Injective ρ) (hu : Closed U) (p : Seam a b) (q : Seam c d) :
    ∃ (S R : Psi.Summand U) (e : SummandAction (G := G) I S) (f : SummandAction (G := G) I R)
      (u : SumIdentification a c e) (v : SumIdentification b d f),
      ∀ k j, ClosedValue p k → ClosedValue q j → ClosedValue (seam u v p q) (k + j) := by
  let := secondCountableOfMatrix ρ hc hi
  obtain ⟨S,e,⟨u⟩⟩ := Stabilize.sumExists cutoff splitting ρ hc hm hi hu a c
  obtain ⟨R,f,⟨v⟩⟩ := Stabilize.sumExists cutoff splitting ρ hc hm hi hu b d
  exact ⟨S,R,e,f,u,v,fun _ _ => add u v hu⟩
end DirectSum
end Relative
end IndexGeometry.GEO12.Equivariant

/-! ### Restriction for geometric symbols -/

namespace IndexGeometry.GEO12.Equivariant.Relative.ChangeGroup
open Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
variable {L H G L' H' Γ : Type}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    {I : ModelWithCorners ℝ L H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [NormedAddCommGroup L'] [NormedSpace ℝ L'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ L' H'} [TopologicalSpace Γ] [ChartedSpace H' Γ] [Group Γ]
    {U : Manifold} [MulAction G U] [MulAction Γ U]
    (φ : Γ →* G) (hφ : ContMDiff J I ∞ φ)
    (base : ∀ (g : Γ) (x : U), g • x = φ g • x)
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}

def act (a : SummandAction (G := G) I D) (g : Γ) (x : U) :
    D.fiber (g⁻¹ • x) →ₗ[ℂ] D.fiber x :=
  (a.act (φ g) x).comp (moveFiber D (by rw [base,map_inv]))

omit [TopologicalSpace Γ] in
lemma actField (a : SummandAction (G := G) I D) (g : Γ) (x : U) (s : ∀ y, D.fiber y) :
    act φ base a g x (s _) = a.act (φ g) x (s _) := by
  have mv {y z : U} (h : y = z) : moveFiber D h (s y) = s z := by subst z; rfl
  simp only [act,LinearMap.comp_apply,mv]

/-- Restrict a smooth action on a bundle summand along a smooth homomorphism.
The base action can in particular be taken to be `MulAction.compHom U φ`. -/
def pull (a : SummandAction (G := G) I D) : SummandAction (G := Γ) J D where
  act := act φ base a
  unit s x := by rw [actField φ base a 1 x s,map_one]; exact a.unit s x
  mul s g h x := by
    rw [actField φ base a g x (fun y => act φ base a h y (s _)),
      actField φ base a h _ s, actField φ base a (g*h) x s,map_mul]
    exact a.mul s _ _ _
  regular u v w g x hu hv := by
    have hc : ContMDiff (J.prod U.model) (I.prod U.model) ∞ (fun p : Γ × U => (φ p.1,p.2)) :=
      (hφ.comp contMDiff_fst).prodMk contMDiff_snd
    rw [base,map_inv] at hv
    apply ((a.regular u v w (φ g) x hu hv).comp (g,x) (hc _)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t =>
      congrArg (fun z : D.fiber t.2 => D.B.coord u t.2 z.val)
        (actField φ base a t.1 t.2 (fun y => D.project y ((D.B.coord v y).symm w)))

variable [ContMDiffSMul I U.model ∞ G U] [ContMDiffSMul J U.model ∞ Γ U]

include base in
lemma back (g : Γ) : backMap (M := U) J g = backMap I (φ g) := by
  have ext : ∀ i j : D01_02.Inclusion U U, i.f = j.f → i = j := by
    rintro ⟨i,_,_,_⟩ ⟨j,_,_,_⟩ (h : i = j)
    subst j
    rfl
  apply ext
  funext x
  change g⁻¹ • x = (φ g)⁻¹ • x
  rw [base,map_inv]

lemma invariant {σ : D.Symb T} (g : Γ) (x : U) (ξ : Cotangent U x)
    (h : symbolOrbit a b σ (φ g) x ξ = σ x ξ) :
    symbolOrbit (pull φ hφ base a) (pull φ hφ base b) σ g x ξ = σ x ξ := by
  have aux : ∀ i : D01_02.Inclusion U U, i = backMap I (φ g) →
      ∀ he : i.f x = (φ g)⁻¹ • x, ∀ v : D.fiber (i.f x),
        b.act (φ g) x (moveFiber T he (σ _ (Excision.push i x ξ) v)) =
          σ x ξ (a.act (φ g) x (moveFiber D he v)) := by
    intro i hi
    subst i
    intro he v
    have hh := LinearMap.congr_fun h (a.act (φ g) x v)
    change b.act (φ g) x (σ _ (Excision.push (backMap I (φ g)) x ξ)
      (inverseAct a (φ g) x (a.act (φ g) x v))) = _ at hh
    erw [inverseAct_act a (φ g) x v] at hh
    exact hh
  apply LinearMap.ext
  intro z
  have e := aux (backMap J g) (back φ base g)
    (show g⁻¹ • x = (φ g)⁻¹ • x by rw [base,map_inv]) (inverseAct (pull φ hφ base a) g x z)
  exact e.trans (congrArg (σ x ξ) (Control.act_inverseAct (pull φ hφ base a) g x z))

def seam (p : Seam a b) : Seam (pull φ hφ base a) (pull φ hφ base b) where
  K := p.K
  compact := p.compact
  stable g x hx := by rw [base]; exact p.stable _ x hx
  s := p.s
  continuous := p.continuous
  iso := p.iso
  rays := p.rays
  center := p.center
  invariant g x r ξ hx := invariant φ hφ base g x ξ (p.invariant (φ g) x r ξ hx)

lemma homotopy {p q : Seam a b} (h : Path p q) :
    Path (seam φ hφ base p) (seam φ hφ base q) := by
  obtain ⟨K,hK,sK,l,r,w,hw,sw,ew⟩ := h
  exact ⟨K,hK,fun g x hx => by rw [base]; exact sK _ x hx,l,r,
    fun t => seam φ hφ base (w t),hw,sw,ew⟩

/-- Reuse the same Sobolev realization for the restricted action. -/
def space {δ : PositiveDensity U} {ν : Sobolev.DensityMeasure δ}
    (X : InvariantSpace ν a) : InvariantSpace ν (pull φ hφ base a) where
  toZeroSpace := X.toZeroSpace
  rep := X.rep.comp φ
  translates g s x := (X.translates (φ g) s x).trans
    (congrArg Subtype.val (actField φ base a g x (fun y => D.project y (s.val.val y)))).symm
  R := X.R.comp φ
  continuous := X.continuous.comp ((hφ.continuous.comp continuous_fst).prodMk continuous_snd)
  carries g := X.carries (φ g)
  unitary := {
    V := X.unitary.V
    e := X.unitary.e
    u := X.unitary.u.comp φ
    continuous := X.unitary.continuous.comp ((hφ.continuous.comp continuous_fst).prodMk continuous_snd)
    eq := fun g => X.unitary.eq (φ g) }

variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [CompactSpace Γ] [IsTopologicalGroup Γ] [LieGroup J ∞ Γ] [SecondCountableTopology Γ]

/-- Restriction of the closed index for a continuous relative symbol, including
restriction to compact subgroups. No injectivity of the homomorphism is needed. -/
theorem closed (hu : Closed U) {p : Seam a b} {k : G → ℂ → ℤ} (hp : ClosedValue p k) :
    ClosedValue (seam φ hφ base p) (k ∘ φ) := by
  obtain ⟨q,h,hq,hc⟩ := hp
  refine ⟨seam φ hφ base q,homotopy φ hφ base h,hq,?_⟩
  obtain ⟨j,cj,_⟩ := closedIndex unitarize strongAverage path perturbation hu (seam φ hφ base q) hq
  obtain ⟨δ,ν,spaces⟩ := invariantModels (G := G) I hu
  obtain ⟨X⟩ := spaces D a
  obtain ⟨Y⟩ := spaces T b
  obtain ⟨⟨A,ha,ea⟩,all⟩ := hc X Y
  obtain ⟨hf,eq⟩ := all A ha ea
  obtain ⟨e',he'⟩ := Equivariant.restrict G _ _ X.unitary.u Y.unitary.u A hf ea Γ φ
  obtain ⟨_,e⟩ := (cj (space φ hφ base X) (space φ hφ base Y)).2 A ha e'
  have hkj : k ∘ φ = j := (congrArg (fun t : G → ℂ → ℤ => t ∘ φ) eq.symm).trans (he'.symm.trans e)
  rw [hkj]
  exact @cj

variable {M : Manifold} [MulAction G M] [MulAction Γ M]
    (other : ∀ (g : Γ) (x : M), g • x = φ g • x)
    {S R : Psi.Summand M} {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
    {i : D01_02.Inclusion U M}

def along {W : Set U} (u : Along i W a c) :
    Along i W (pull φ hφ base a) (pull φ hφ other c) where
  f := u.f
  continuous := u.continuous
  equiv g x hx s t eq := by
    change u.f x (act φ base a g x (s _)) = act φ other c g _ (t _)
    rw [actField φ base a g x s,actField φ other c g _ t]
    exact u.equiv (φ g) x hx s t eq

variable [ContMDiffSMul I M.model ∞ G M] [ContMDiffSMul J M.model ∞ Γ M]

def extension {p : Seam a b} {q : Seam c e} (u : Extension i p q) :
    Extension i (seam φ hφ base p) (seam φ hφ other q) where
  W := u.W
  opened := u.opened
  stable g x hx := by rw [base]; exact u.stable _ x hx
  core := u.core
  image := u.image
  src := along φ hφ base other u.src
  dst := along φ hφ base other u.dst
  back := u.back
  retract := u.retract
  continuous := u.continuous
  equiv g x hx t s eq := by
    change u.back x (act φ other c g _ (t _)) = act φ base a g x (s _)
    rw [actField φ other c g _ t,actField φ base a g x s]
    exact u.equiv (φ g) x hx t s eq
  extra := u.extra
  regular := u.regular
  intertwine g x hx t s eq := by
    change u.extra x (act φ other c g _ (t _)) = act φ other e g _ (s _)
    rw [actField φ other c g _ t,actField φ other e g _ s]
    exact u.intertwine (φ g) x hx t s eq
  target := u.target
  block := u.block

/-- Restriction commutes with passage to a closed extension. -/
theorem value {p : Seam a b} {k : G → ℂ → ℤ} (h : Value p k) :
    Value (seam φ hφ base p) (k ∘ φ) := by
  obtain ⟨s,ps,N,_,_,hN,l,el,A,B,f,h,q,⟨m⟩,vq⟩ := h
  let : MulAction Γ N := MulAction.compHom N φ
  let : ContMDiffSMul J N.model ∞ Γ N := MulAction.contMDiffSMul_compHom hφ
  have actN : ∀ (g : Γ) (x : N), g • x = φ g • x := fun _ _ => rfl
  refine ⟨seam φ hφ base s,homotopy φ hφ base ps,N,inferInstance,inferInstance,hN,l,?_,
    A,B,pull φ hφ actN f,pull φ hφ actN h,seam φ hφ actN q,
    ⟨extension φ hφ base actN m⟩,closed φ hφ actN hN vq⟩
  intro g x
  rw [base,actN,el]

end IndexGeometry.GEO12.Equivariant.Relative.ChangeGroup

/-! ### Direct sums of closed extensions -/

namespace IndexGeometry.GEO12.Equivariant.Relative.DirectSum
open Psi.Summand Set D01_02 Exterior Conjugation
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    {I : ModelWithCorners ℝ L H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {U M N : Manifold} [MulAction G U] [MulAction G M] [MulAction G N]
    {A B C : Psi.Summand M} {D E F : Psi.Summand N}
    {a : SummandAction (G := G) I A} {b : SummandAction (G := G) I B}
    {c : SummandAction (G := G) I C} {d : SummandAction (G := G) I D}
    {e : SummandAction (G := G) I E} {f : SummandAction (G := G) I F}
    (u : SumIdentification a b c) (v : SumIdentification d e f)

def diagonal (x : M) (y : N)
    (r : A.fiber x →ₗ[ℂ] D.fiber y) (s : B.fiber x →ₗ[ℂ] E.fiber y) :
    C.fiber x →ₗ[ℂ] F.fiber y :=
  (v.inl.f y).comp (r.comp (u.fst.f x)) + (v.inr.f y).comp (s.comp (u.snd.f x))

lemma onPair (x : M) (y : N) (r : A.fiber x →ₗ[ℂ] D.fiber y) (s : B.fiber x →ₗ[ℂ] E.fiber y)
    (z : A.fiber x) (w : B.fiber x) :
    diagonal u v x y r s (u.inl.f x z + u.inr.f x w) =
      v.inl.f y (r z) + v.inr.f y (s w) := by
  simp only [diagonal,LinearMap.add_apply,LinearMap.comp_apply,u.first,u.second]

lemma components (x : M) (y : N) (r : A.fiber x →ₗ[ℂ] D.fiber y) (s : B.fiber x →ₗ[ℂ] E.fiber y)
    (z : LinearMap.ker (diagonal u v x y r s)) :
    ∃ a : LinearMap.ker r, ∃ b : LinearMap.ker s, z.val = u.inl.f x a.val + u.inr.f x b.val := by
  have hz := z.property
  change v.inl.f y (r (u.fst.f x z.val)) + v.inr.f y (s (u.snd.f x z.val)) = 0 at hz
  have h₁ := v.first y (r (u.fst.f x z.val)) (s (u.snd.f x z.val))
  have h₂ := v.second y (r (u.fst.f x z.val)) (s (u.snd.f x z.val))
  rw [hz,map_zero] at h₁ h₂
  exact ⟨⟨_,h₁.symm⟩,⟨_,h₂.symm⟩,(u.total x _).symm⟩

variable [ContMDiffSMul I U.model ∞ G U] [ContMDiffSMul I M.model ∞ G M]
    [ContMDiffSMul I N.model ∞ G N] {i : Inclusion U M} {j : Inclusion U N}
    {W V : Set U}
open Stabilize

omit [MulAction G U] [ContMDiffSMul I U.model ∞ G U] in
lemma componentCont (m : PatchMap i j W a d) (ho : IsOpen W)
    (l : SmoothArrow c a) (r : SmoothArrow d f) (y : M) (z : N) w x
    (hx : x ∈ W) (hy : i.f x ∈ C.B.patch y) (hz : j.f x ∈ F.B.patch z) :
    ContinuousAt (fun t => incl F z (j.f t) (r.f _ (m.f t
      (l.f _ (Exterior.proj C y (i.f t) w))))) x := by
  let p := i.f x
  let q := j.f x
  let P (t : U) := ((incl D q (j.f t)).comp
    ((m.f t).comp (Exterior.proj A p (i.f t)))).toContinuousLinearMap
  have cp : ContinuousAt P x := by
    apply continuousAt_clm_apply.mpr
    intro b
    exact (m.continuous p q b).continuousAt ((ho.inter
      (((A.B.opened p).preimage i.embedding.continuous).inter
        ((D.B.opened q).preimage j.embedding.continuous))).mem_nhds ⟨hx,A.B.covers p,D.B.covers q⟩)
  have h := ((arrowCont l y p p hy (A.B.covers p)).comp i.embedding.continuous.continuousAt).clm_apply
    (continuousAt_const (y := w))
  have k := ((arrowCont r q z q (D.B.covers q) hz).comp j.embedding.continuous.continuousAt).clm_apply
    (cp.clm_apply h)
  apply k.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  change _ = incl F z _ (r.f _ (Exterior.proj D q _ (incl D q _ (m.f t
    (Exterior.proj A p _ (incl A p _ (l.f _ (Exterior.proj C y _ w))))))))
  rw [retract,retract]

def patch (m : PatchMap i j W a d) (n : PatchMap i j V b e) (ho : IsOpen W) (hv : IsOpen V)
    (st : ∀ g : G, ∀ x ∈ W ∩ V, g • x ∈ W ∩ V) (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x) :
    PatchMap i j (W ∩ V) c f where
  f x := diagonal u v _ _ (m.f x) (n.f x)
  continuous y z w x hx := by
    have l := componentCont m ho u.fst v.inl y z w x hx.1.1 hx.2.1 hx.2.2
    have r := componentCont n hv u.snd v.inr y z w x hx.1.2 hx.2.1 hx.2.2
    simp only [diagonal,LinearMap.add_apply,LinearMap.comp_apply,Submodule.coe_add,map_add]
    exact (l.add r).continuousWithinAt
  equiv g x hx s t eq := by
    obtain ⟨l,hl⟩ := Generators.sectionAt j (A := D) (fun y => m.f y (u.fst.f _ (s _)))
    obtain ⟨r,hr⟩ := Generators.sectionAt j (A := E) (fun y => n.f y (u.snd.f _ (s _)))
    have el := m.equiv g x hx.1 (fun y => u.fst.f y (s y)) l (fun y _ => hl y)
    have er := n.equiv g x hx.2 (fun y => u.snd.f y (s y)) r (fun y _ => hr y)
    simp only [diagonal,LinearMap.add_apply,LinearMap.comp_apply,u.fst.equiv,u.snd.equiv,
      el,er,v.inl.equiv,v.inr.equiv,← map_add]
    apply congrArg
    rw [← hj,hl,hr,eq _ (st _ _ hx)]
    rfl

end IndexGeometry.GEO12.Equivariant.Relative.DirectSum

namespace IndexGeometry.GEO12.Equivariant.Relative.DirectSum
open Psi.Summand Set D01_02 Conjugation
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    {I : ModelWithCorners ℝ L H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {U M : Manifold} [MulAction G U] [MulAction G M]
    {A B C A' B' C' : Psi.Summand U} {D E F D' E' F' : Psi.Summand M}
    {a : SummandAction (G := G) I A} {b : SummandAction (G := G) I B}
    {c : SummandAction (G := G) I C} {d : SummandAction (G := G) I D}
    {e : SummandAction (G := G) I E} {f : SummandAction (G := G) I F}
    {a' : SummandAction (G := G) I A'} {b' : SummandAction (G := G) I B'}
    {c' : SummandAction (G := G) I C'} {d' : SummandAction (G := G) I D'}
    {e' : SummandAction (G := G) I E'} {f' : SummandAction (G := G) I F'}
    (u : SumIdentification a b c) (u' : SumIdentification a' b' c')
    (v : SumIdentification d e f) (v' : SumIdentification d' e' f')

lemma targetPair (x : U) (y : M) (l : D.fiber y →ₗ[ℂ] A.fiber x)
    (r : E.fiber y →ₗ[ℂ] B.fiber x) (m : A'.fiber x →ₗ[ℂ] D'.fiber y)
    (n : B'.fiber x →ₗ[ℂ] E'.fiber y) (h : D.fiber y →ₗ[ℂ] D'.fiber y)
    (k : E.fiber y →ₗ[ℂ] E'.fiber y)
    (hm : Function.Bijective (fun z : A'.fiber x × LinearMap.ker l => m z.1 + h z.2.val))
    (hn : Function.Bijective (fun z : B'.fiber x × LinearMap.ker r => n z.1 + k z.2.val)) :
    Function.Bijective (fun z : C'.fiber x × LinearMap.ker (diagonal v u y x l r) =>
      diagonal u' v' x y m n z.1 + diagonal v v' y y h k z.2.val) := by
  let K := LinearMap.ker (diagonal v u y x l r)
  let pairKer : LinearMap.ker l × LinearMap.ker r → K := fun w =>
    ⟨v.inl.f y w.1.val + v.inr.f y w.2.val,by
      rw [LinearMap.mem_ker,onPair,LinearMap.mem_ker.mp w.1.property,
        LinearMap.mem_ker.mp w.2.property,map_zero,map_zero,add_zero]⟩
  have bij : Function.Bijective pairKer := by
    constructor
    · intro z w eq
      have eq' := congrArg Subtype.val eq
      change v.inl.f y z.1.val + v.inr.f y z.2.val = v.inl.f y w.1.val + v.inr.f y w.2.val at eq'
      have p := congrArg (v.fst.f y) eq'
      have q := congrArg (v.snd.f y) eq'
      rw [v.first,v.first] at p
      rw [v.second,v.second] at q
      exact Prod.ext (Subtype.ext p) (Subtype.ext q)
    · intro z
      obtain ⟨a,b,e⟩ := components v u y x l r z
      exact ⟨(a,b),Subtype.ext e.symm⟩
  let t := ((fibers u' x).toEquiv.prodCongr (Equiv.ofBijective pairKer bij))
  apply (Function.Bijective.of_comp_iff _ t.bijective).mp
  let perm := Equiv.prodProdProdComm (A'.fiber x) (B'.fiber x) (↥(LinearMap.ker l)) (↥(LinearMap.ker r))
  have H := (fibers v' y).bijective.comp ((hm.prodMap hn).comp perm.bijective)
  convert H using 1
  funext z
  change diagonal u' v' x y m n (u'.inl.f x z.1.1 + u'.inr.f x z.1.2) +
    diagonal v v' y y h k (v.inl.f y z.2.1.val + v.inr.f y z.2.2.val) =
    v'.inl.f y (m z.1.1 + h z.2.1.val) + v'.inr.f y (n z.1.2 + k z.2.2.val)
  rw [onPair,onPair,map_add,map_add,add_add_add_comm]

variable [ContMDiffSMul I U.model ∞ G U] [ContMDiffSMul I M.model ∞ G M]
    {i : Inclusion U M} (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    {p : Seam a a'} {q : Seam b b'} {s : Seam d d'} {t : Seam e e'}

/-- With the same support in the two local problems, the common open
neighborhood and the direct sums give an extension of the block symbol. -/
def extension (m : Extension i p s) (n : Extension i q t) (eq : p.K = q.K) :
    Extension i (seam u u' p q) (seam v v' s t) := by
  have st (g : G) (x : U) (hx : x ∈ m.W ∩ n.W) : g • x ∈ m.W ∩ n.W :=
    ⟨m.stable _ x hx.1,n.stable _ x hx.2⟩
  let l := patch u v (i := identityBase U) (j := i)
    ⟨m.src.f,m.src.continuous,m.src.equiv⟩ ⟨n.src.f,n.src.continuous,n.src.equiv⟩
    m.opened n.opened st hi
  let r := patch u' v' (i := identityBase U) (j := i)
    ⟨m.dst.f,m.dst.continuous,m.dst.equiv⟩ ⟨n.dst.f,n.dst.continuous,n.dst.equiv⟩
    m.opened n.opened st hi
  let z := patch v u (i := i) (j := identityBase U)
    ⟨m.back,m.continuous,m.equiv⟩ ⟨n.back,n.continuous,n.equiv⟩
    m.opened n.opened st (fun _ _ => rfl)
  let w := patch v v' (i := i) (j := i)
    ⟨m.extra,m.regular,m.intertwine⟩ ⟨n.extra,n.regular,n.intertwine⟩
    m.opened n.opened st hi
  refine {
    W := m.W ∩ n.W
    opened := m.opened.inter n.opened
    stable := st
    core := ?_
    image := ?_
    src := ⟨l.f,l.continuous,l.equiv⟩
    dst := ⟨r.f,r.continuous,r.equiv⟩
    back := z.f
    retract := ?_
    continuous := z.continuous
    equiv := z.equiv
    extra := w.f
    regular := w.continuous
    intertwine := w.equiv
    target := ?_
    block := ?_ }
  · change p.K ∪ q.K ⊆ _
    rw [eq,union_self]
    exact subset_inter (eq ▸ m.core) n.core
  · change s.K ∪ t.K = i.f '' (p.K ∪ q.K)
    rw [m.image,n.image,image_union]
  · intro x hx y
    obtain ⟨⟨a,b⟩,rfl⟩ := (fibers u x).surjective y
    change diagonal v u _ _ (m.back x) (n.back x)
      (diagonal u v _ _ (m.src.f x) (n.src.f x) (u.inl.f x a + u.inr.f x b)) = _
    rw [onPair,onPair,m.retract x hx.1 a,n.retract x hx.2 b]
    rfl
  · intro x hx
    exact targetPair u u' v v' x (i.f x) (m.back x) (n.back x) (m.dst.f x) (n.dst.f x)
      (m.extra x) (n.extra x) (m.target x hx.1) (n.target x hx.2)
  · intro x hx ρ ξ he y z₀
    obtain ⟨⟨a,b⟩,rfl⟩ := (fibers u x).surjective y
    obtain ⟨c,d,hw⟩ := components v u (i.f x) x (m.back x) (n.back x) z₀
    change symbol v v' (s.s ρ) (t.s ρ) _ (Excision.push i x ξ)
      (diagonal u v x _ (m.src.f x) (n.src.f x) (u.inl.f x a + u.inr.f x b) + z₀.val) =
      diagonal u' v' x _ (m.dst.f x) (n.dst.f x)
        (symbol u u' (p.s ρ) (q.s ρ) x ξ (u.inl.f x a + u.inr.f x b)) +
      diagonal v v' _ _ (m.extra x) (n.extra x) z₀.val
    rw [hw,onPair,pair,onPair,onPair,add_add_add_comm (v.inl.f _ _),← map_add,← map_add,pair,
      m.block x hx.1 ρ ξ (he.mono subset_union_left),n.block x hx.2 ρ ξ (he.mono subset_union_right),
      map_add,map_add,add_add_add_comm]

variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] {ι : Type} [Fintype ι]
    (ρ : G → Matrix ι ι ℝ) (hc : ∀ i j, Continuous (fun g => ρ g i j))
    (hm : ∀ g h, ρ (g*h) = ρ g * ρ h) (hinj : Function.Injective ρ) (hM : Closed M)
include ρ hc hm hinj hM hi

/-- A relative symbol can be extended without changing its support or
passing to a different representative, if continuity alone is required. -/
theorem extendValue {k : G → ℂ → ℤ} (hk : Value p k) :
    ∃ (D D' : Psi.Summand M) (d : SummandAction (G := G) I D)
      (d' : SummandAction (G := G) I D') (s : Seam d d'),
      Nonempty (Extension i p s) ∧ ClosedValue s k := by
  let := secondCountableOfMatrix ρ hc hinj
  obtain ⟨q,hq,sq⟩ := smoothApprox cutoff p i hM hi
  obtain ⟨D,D',d,d',s,_,ex,_⟩ := Collar.closedPair cutoff splitting ρ hc hm hinj hM i hi hq sq
  obtain ⟨l,hl,_⟩ := closedValue hM s
  have v : Value p l := ⟨p,Path.refl p,M,inferInstance,inferInstance,hM,i,hi,D,D',d,d',s,ex,hl⟩
  rw [Value.unique ρ hc hm hinj hk v]
  exact ⟨D,D',d,d',s,ex,hl⟩

/-- Additivity on the open model. The two initial values may have been
computed on different extensions with unrelated choices of stabilization.
Only an equivariant open inclusion into one closed model is needed here. -/
theorem addValue {k j : G → ℂ → ℤ} (hk : Value p k) (hj : Value q j) :
    Value (seam u u' p q) (k+j) := by
  have st (g : G) (x : U) (hx : x ∈ p.K ∪ q.K) : g • x ∈ p.K ∪ q.K :=
    hx.imp (p.stable g x) (q.stable g x)
  obtain ⟨p',pp,kp,_⟩ := p.enlarge (p.compact.union q.compact) st subset_union_left
  obtain ⟨q',qq,kq,_⟩ := q.enlarge (p.compact.union q.compact) st subset_union_right
  obtain ⟨D,D',d,d',s,⟨m⟩,hs⟩ := extendValue hi ρ hc hm hinj hM (hk.ofPath pp)
  obtain ⟨E,E',e,e',t,⟨n⟩,ht⟩ := extendValue hi ρ hc hm hinj hM (hj.ofPath qq)
  obtain ⟨F,F',f,f',v,v',hv⟩ := exists_sum ρ hc hm hinj hM s t
  exact ⟨seam u u' p' q',homotopy u u' pp qq,M,inferInstance,inferInstance,hM,i,hi,F,F',f,f',
    seam v v' s t,⟨extension u u' v v' hi m n (kp.trans kq.symm)⟩,hv k j hs ht⟩

end IndexGeometry.GEO12.Equivariant.Relative.DirectSum
