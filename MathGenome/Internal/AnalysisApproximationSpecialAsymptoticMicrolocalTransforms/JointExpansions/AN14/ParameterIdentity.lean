import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ParameterIdentity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Module

open Set Filter Topology
open scoped Convex
namespace JointExpansions.AN14

private theorem badCountable {s : Set ℂ} (hs : s.Countable) (c x y : ℂ)
    (hi : LinearIndependent ℝ ![x, y]) (hx : c + x ∉ s) :
    {t : ℝ | ([c + x -[ℝ] c + t • y] ∩ s).Nonempty}.Countable := by
  apply countable_ofPred_nonempty_of_disjoint _ (fun _ => inter_subset_right) hs
  intro t u htu
  apply Set.disjoint_left.mpr
  intro z hz hu
  have he : z ∈ ({c + x} : Set ℂ) := by
    rw [← segment_inter_eq_endpoint_of_linearIndependent_of_ne hi htu.symm c]
    exact ⟨hz.1, hu.1⟩
  exact hx ((mem_singleton_iff.mp he) ▸ hz.2)

-- Localize the two-segment construction of
-- Set.Countable.isPathConnected_compl_of_one_lt_rank to an open convex set.
private theorem planeJoin {U s : Set ℂ} (ho : IsOpen U) (hc : Convex ℝ U)
    (hs : s.Countable) (a b : ℂ) (ha : a ∈ U \ s) (hb : b ∈ U \ s) :
    JoinedIn (U \ s) a b := by
  rcases eq_or_ne a b with rfl | hab
  · exact JoinedIn.refl ha
  let c := (2 : ℝ)⁻¹ • (a + b)
  let x := (2 : ℝ)⁻¹ • (b - a)
  have A : c + -x = a := by unfold c x; module
  have B : c + x = b := by unfold c x; module
  have hdim : 1 < Module.rank ℝ ℂ :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide)
  have hn : x ≠ 0 := by simpa [x] using sub_ne_zero.2 hab.symm
  obtain ⟨y, hi⟩ := exists_linearIndependent_pair_of_one_lt_rank hdim hn
  have hi' : LinearIndependent ℝ ![-x, y] := by
    convert hi.units_smul ![-1, 1]
    simp [← List.ofFn_inj]
  have hA := badCountable hs c (-x) y hi' (A.symm ▸ ha.2)
  have hB := badCountable hs c x y hi (B.symm ▸ hb.2)
  rw [A] at hA
  rw [B] at hB
  have hmem : c ∈ U := by
    simpa [midpoint_eq_smul_add, invOf_eq_inv, c] using hc.midpoint_mem ha.1 hb.1
  obtain ⟨t, ht, ht'⟩ := ((hA.union hB).dense_compl ℝ).inter_open_nonempty
    ((fun t : ℝ => c + t • y) ⁻¹' U) (ho.preimage (by fun_prop))
    ⟨0, by simpa using hmem⟩
  change c + t • y ∈ U at ht
  apply JoinedIn.trans (y := c + t • y)
  · apply JoinedIn.of_segment_subset
    exact fun z hz => ⟨hc.segment_subset ha.1 ht hz, fun h => ht' (.inl ⟨z, hz, h⟩)⟩
  · apply JoinedIn.symm
    apply JoinedIn.of_segment_subset
    exact fun z hz => ⟨hc.segment_subset hb.1 ht hz, fun h => ht' (.inr ⟨z, hz, h⟩)⟩

private theorem countableUnion {ι : Type*} {S : ι → Set ℂ} (hl : LocallyFinite S)
    (hs : ∀ i, (S i).Subsingleton) : (⋃ i, S i).Countable := by
  have h : {i | (S i).Nonempty}.Countable := by
    refine (countable_iUnion fun n =>
      (hl.finite_nonempty_inter_compact (isCompact_compactCovering ℂ n)).countable).mono ?_
    rintro i ⟨z,hz⟩
    obtain ⟨n,hn⟩ := exists_mem_compactCovering z
    exact mem_iUnion.mpr ⟨n,z,hz,hn⟩
  refine (h.biUnion (t := fun i _ => S i) fun i _ => (hs i).countable).mono ?_
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  exact mem_iUnion₂.mpr ⟨i, ⟨z,hi⟩, hi⟩

theorem parameterIdentity {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (L : ι → E →L[ℂ] ℂ) (b : ι → ℂ)
    (ho : IsOpen U) (hc : Convex ℝ U) (hl : LocallyFinite (fun i => {x | L i x = b i})) :
    (∀ x ∈ parameterRegion U L b, ∀ y ∈ parameterRegion U L b,
      JoinedIn (parameterRegion U L b) x y) ∧
    ∀ (f g : E → ℂ), DifferentiableOn ℂ f (parameterRegion U L b) →
      DifferentiableOn ℂ g (parameterRegion U L b) →
      ∀ V : Set E, IsOpen V → V.Nonempty → V ⊆ parameterRegion U L b →
        EqOn f g V → EqOn f g (parameterRegion U L b) := by
  let D := parameterRegion U L b
  have hD : IsOpen D := by
    have hclosed := hl.isClosed_iUnion fun i => isClosed_eq (L i).continuous continuous_const
    have he : D = U \ ⋃ i, {x | L i x = b i} := by ext z; simp [D, parameterRegion]
    rw [he]
    exact ho.sdiff hclosed
  let p (x y : E) (z : ℂ) := z • (y - x) + x
  have pd (x y : E) : Differentiable ℂ (p x y) := by unfold p; fun_prop
  have p0 (x y : E) : p x y 0 = x := by simp [p]
  have p1 (x y : E) : p x y 1 = y := by simp [p]
  have line (x : E) (hx : x ∈ D) (y : E) (hy : y ∈ D) :
      IsPathConnected (p x y ⁻¹' D) := by
    let S (i : ι) := p x y ⁻¹' {w | L i w = b i}
    have hS : (⋃ i, S i).Countable := by
      apply countableUnion (hl.preimage_continuous (pd x y).continuous)
      intro i z hz w hw
      change L i (p x y z) = b i at hz
      change L i (p x y w) = b i at hw
      simp only [p, map_add, map_smul, smul_eq_mul] at hz hw
      have hn : L i (y - x) ≠ 0 := by
        intro he
        apply hx.2 i
        simpa [he] using hz
      exact mul_right_cancel₀ hn (add_right_cancel (hz.trans hw.symm))
    have cv : Convex ℝ (p x y ⁻¹' U) :=
      (hc.translate_preimage_left x).linear_preimage
        ((LinearMap.toSpanSingleton ℂ E (y - x)).restrictScalars ℝ)
    have zero : (0 : ℂ) ∈ p x y ⁻¹' D := by simpa only [mem_preimage, p0] using hx
    refine ⟨0, zero, fun z hz => ?_⟩
    have heq : p x y ⁻¹' D = (p x y ⁻¹' U) \ ⋃ i, S i := by
      ext u
      simp [S, D, parameterRegion]
    rw [heq] at zero hz ⊢
    exact planeJoin (ho.preimage (pd x y).continuous) cv hS 0 z zero hz
  constructor
  · intro x hx y hy
    have h := (line x hx y hy).joinedIn 0
      (show (0 : ℂ) ∈ p x y ⁻¹' D by simpa only [mem_preimage, p0] using hx) 1
      (show (1 : ℂ) ∈ p x y ⁻¹' D by simpa only [mem_preimage, p1] using hy)
    have hj := (h.map (pd x y).continuous.continuousOn).mono (image_preimage_subset _ _)
    simpa only [p0, p1] using hj
  · rintro f g hf hg V hv ⟨x,hx⟩ hsub heq y hy
    have op := hD.preimage (pd x y).continuous
    have maps : MapsTo (p x y) (p x y ⁻¹' D) D := fun _ h => h
    have af := (hf.comp (pd x y).differentiableOn maps).analyticOnNhd op
    have ag := (hg.comp (pd x y).differentiableOn maps).analyticOnNhd op
    have ev : f ∘ p x y =ᶠ[𝓝 0] g ∘ p x y := by
      have hv0 := (hv.preimage (pd x y).continuous).mem_nhds
        (show (0 : ℂ) ∈ p x y ⁻¹' V by simpa only [mem_preimage, p0] using hx)
      exact Filter.eventually_of_mem hv0 fun _ h => heq h
    have eq := af.eqOn_of_preconnected_of_eventuallyEq ag
      (line x (hsub hx) y hy).isConnected.isPreconnected
      (show (0 : ℂ) ∈ p x y ⁻¹' D by simpa only [mem_preimage, p0] using hsub hx) ev
    simpa only [Function.comp_apply, p1] using eq
      (show (1 : ℂ) ∈ p x y ⁻¹' D by simpa only [mem_preimage, p1] using hy)

end JointExpansions.AN14
