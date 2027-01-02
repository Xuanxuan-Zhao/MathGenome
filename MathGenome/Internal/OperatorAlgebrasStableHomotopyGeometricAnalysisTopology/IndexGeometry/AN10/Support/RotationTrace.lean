import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RotationTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RotationPresentation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Expectation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Group.Integral
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.Rotation
open MeasureTheory Covariance.Spec FullNorm.Spec Spec C03.States.Spec
open scoped ComplexOrder CStarAlgebra
universe u
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩
set_option maxHeartbeats 900000

variable {α : System A G} {h : Haar.Spec.LeftHaar counting}
  {B : Type u} [CStarAlgebra B] {j : D →ₗ[ℂ] B}
  {θ : ℝ}

theorem phase_ne (hi : Irrational θ) {k : ℤ} (hk : k ≠ 0) :
    ((phase θ ^ k : Circle) : ℂ) ≠ 1 := by
  intro e
  have he : phase θ ^ k = 1 := Subtype.ext e
  rw [phase, ← Circle.exp_zsmul, Circle.exp_eq_one, zsmul_eq_mul] at he
  obtain ⟨n, hn⟩ := he
  apply (hi.intCast_mul hk).ne_int n
  apply mul_right_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  rw [← hn]
  ring

def character (k : ℤ) : A := ⟨fun z => ↑(z ^ k : Circle), continuous_subtype_val.comp (continuous_id.zpow k)⟩

theorem character_dense :
    (Submodule.span ℂ (Set.range character)).topologicalClosure = ⊤ := by
  let S : StarSubalgebra ℂ A :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range character)
      star_mem' := by
        change Algebra.adjoin ℂ (Set.range character) ≤
          star (Algebra.adjoin ℂ (Set.range character))
        apply Algebra.adjoin_le
        rintro _ ⟨n,rfl⟩
        apply Algebra.subset_adjoin
        refine ⟨-n, ?_⟩
        ext1 z
        change ((z ^ (-n) : Circle) : ℂ) = star ((z ^ n : Circle) : ℂ)
        rw [zpow_neg, Circle.coe_inv_eq_conj]
        rfl }
  have hs : S.SeparatesPoints := by
    intro x y hxy
    refine ⟨_, ⟨character 1, Algebra.subset_adjoin ⟨1,rfl⟩, rfl⟩, ?_⟩
    change ((x ^ (1:ℤ) : Circle) : ℂ) ≠ ((y ^ (1:ℤ) : Circle) : ℂ)
    simpa using (show (x : ℂ) ≠ (y : ℂ) from fun e => hxy (Subtype.ext e))
  have he : S.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range character) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_ hx
    · ext1 z
      simp [character]
    · rintro _ _ _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
      refine ⟨m+n, ?_⟩
      ext1 z
      simp [character, zpow_add]
  rw [← he]
  exact congrArg (fun T : StarSubalgebra ℂ A => T.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hs)

variable (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

private lemma mean_bound (a : A) : ‖∫ z, a z ∂μ‖ ≤ ‖a‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall a.norm_coe_le_norm)

private def mean : A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => ∫ z, a z ∂μ
      map_add' := fun a b => integral_add
        (a.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (b.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c a => integral_smul c a } 1
    (fun a => by simpa using mean_bound μ a)

private lemma mean_square (a : A) :
    0 ≤ mean μ (star a * a) ∧ (mean μ (star a * a) = 0 → star a * a = 0) := by
  let g := fun z => ‖a z‖ ^ 2
  have hg : Continuous g := by unfold g; fun_prop
  have hp : 0 ≤ g := fun z => sq_nonneg _
  have e (z) : (star a * a) z = (g z : ℂ) := by
    change star (a z) * a z = ↑(‖a z‖ ^ 2)
    rw [mul_comm, ← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _
  have he : mean μ (star a * a) = ↑(∫ z, g z ∂μ) := by
    change (∫ z, (star a * a) z ∂μ) = _
    simp_rw [e, integral_complex_ofReal]
  rw [he]
  constructor
  · exact Complex.le_def.mpr ⟨integral_nonneg hp, rfl⟩
  intro h0
  have h1 := (integral_eq_zero_iff_of_nonneg hp
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _) (μ := μ))).mp
      (Complex.ofReal_eq_zero.mp h0)
  have h2 := (hg.ae_eq_iff_eq μ continuous_zero).mp h1
  ext1 z
  rw [e, h2]
  simp

private lemma atom_mul (hj : IsFull α counting h j) (n m : G) (a b : A) :
    j (single n a) * j (single m b) = j (single (n*m) (a * α.val n b)) := by
  symm
  apply hj.2.2.1
  funext s
  unfold Twist.Spec.convolution counting
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {n}) (by
    intro t ht
    simp [show t ≠ n from ht]), integral_singleton]
  simp [Measure.real, inv_mul_eq_iff_eq_mul]
  split <;> simp

private lemma trace_atom (ha : Rotates (phase θ) α) (hj : IsFull α counting h j)
    (τ : B →L[ℂ] ℂ) (ht : ∀ f, τ (j f) = ∫ z, f 1 z ∂μ)
    (n m : G) (a b : A) :
    τ (j (single n a) * j (single m b)) = τ (j (single m b) * j (single n a)) := by
  rw [atom_mul hj, atom_mul hj, ht, ht, single_apply, single_apply, mul_comm m n]
  split
  · rename_i eq
    have hm : m = n⁻¹ := by rw [← inv_mul_cancel_left n m, ← eq, mul_one]
    subst m
    rw [← integral_mul_left_eq_self (μ := μ) (⇑(a * α.val n b)) (phase θ ^ (n⁻¹).toAdd)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [ContinuousMap.mul_apply, ha _ _ _, show (n⁻¹).toAdd = -n.toAdd from rfl, zpow_neg, mul_inv_cancel_left]
    exact mul_comm _ _
  · rfl

private lemma cyclic (ha : Rotates (phase θ) α) (hj : IsFull α counting h j)
    (τ : B →L[ℂ] ℂ) (ht : ∀ f, τ (j f) = ∫ z, f 1 z ∂μ) (x y : B) :
    τ (x*y) = τ (y*x) := by
  refine hj.2.1.induction_on (p := fun t => τ (t*y) = τ (y*t)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  refine hj.2.1.induction_on (p := fun t => τ (j f*t) = τ (t*j f)) y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun g => ?_
  obtain ⟨s,hs⟩ := finiteSum f
  obtain ⟨t,ht'⟩ := finiteSum g
  rw [hs, ht', map_sum, map_sum, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.mul_sum, Finset.sum_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => trace_atom μ ha hj τ ht n m _ _

private lemma force_zero {c x : ℂ} (hc : c ≠ 1) (he : c * x = x) : x = 0 :=
  (mul_eq_zero.mp (show (c-1)*x = 0 by rw [sub_mul, he, one_mul, sub_self])).resolve_left
    (sub_ne_zero.mpr hc)

private lemma vanish (hi : Irrational θ) (ha : Rotates (phase θ) α)
    (hj : IsFull α counting h j) (σ : B →L[ℂ] ℂ) (hs : ∀ x y, σ (x*y) = σ (y*x))
    (h0 : σ 1 = 0) (n : G) (a : A) : σ (j (single n a)) = 0 := by
  obtain ⟨i,V,hj',_⟩ := generators ha hj
  by_cases hn : n = 1
  · subst n
    have he (k : ℤ) : σ (i (character k)) = 0 := by
      by_cases hk : k = 0
      · subst k
        rw [show character 0 = 1 by ext1 z; simp [character], map_one, h0]
      have hh := hs (j (single gen 1)) (j (single gen⁻¹ (character k)))
      have rot : α.val gen (character k) = ((phase θ ^ k : Circle) : ℂ) • character k := by
        ext1 z
        rw [ha]
        change (((phase θ ^ (1:ℤ) * z) ^ k : Circle) : ℂ) = _ * ((z ^ k : Circle) : ℂ)
        rw [zpow_one, mul_zpow, Circle.coe_mul]
      rw [atom_mul hj, atom_mul hj, mul_inv_cancel, inv_mul_cancel, one_mul,
        rot, map_one, mul_one, hj', hj', map_one, show ((1 : unitary B) : B) = 1 from rfl, mul_one, mul_one,
        map_smul, map_smul, smul_eq_mul] at hh
      exact force_zero (phase_ne hi hk) hh
    rw [hj', map_one, show ((1 : unitary B) : B) = 1 from rfl, mul_one]
    have hm : a ∈ (Submodule.span ℂ (Set.range character)).topologicalClosure := by
      rw [character_dense]; trivial
    refine closure_minimal (s := (Submodule.span ℂ (Set.range character) : Set A))
      (t := {b | σ (i b) = 0}) ?_ (isClosed_eq (by fun_prop) continuous_const) hm
    intro b hb
    change σ (i b) = 0
    induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨k,rfl⟩ := hx; exact he k
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul c x _ hx => simp [hx]
  · have hk : n.toAdd ≠ 0 := hn
    let b := a * star coord
    have hb : b * coord = a := by
      ext1 z
      change a z * star (z : ℂ) * (z : ℂ) = a z
      rw [mul_assoc, Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
        inv_mul_cancel, Circle.coe_one, mul_one]
    have rot : α.val n coord = ((phase θ ^ n.toAdd : Circle) : ℂ) • coord := by
      ext1 z
      rw [ha]
      exact Circle.coe_mul _ _
    have hh := hs (j (single n b)) (j (single 1 coord))
    rw [atom_mul hj, atom_mul hj, mul_one, one_mul, rot, mul_smul_comm,
      map_one, show (1 : A ≃⋆ₐ[ℂ] A) b = b from rfl, mul_comm coord, hb,
      hj', hj', map_smul, smul_mul_assoc, map_smul, smul_eq_mul] at hh
    rw [hj']
    exact force_zero (phase_ne hi hk) hh

private lemma unique_state (hi : Irrational θ) (ha : Rotates (phase θ) α)
    (hj : IsFull α counting h j) (τ : B →L[ℂ] ℂ) (ht : ‖τ‖ = 1)
    (ht1 : τ 1 = 1) (hc : ∀ x y, τ (x*y) = τ (y*x))
    (σ : B →L[ℂ] ℂ) (hs : IsState B σ) (hc' : ∀ x y, σ (x*y) = σ (y*x)) : σ = τ := by
  let δ := σ - σ 1 • τ
  have hd : ∀ x y, δ (x*y) = δ (y*x) := by
    intro x y
    simp only [δ, sub_apply, smul_apply, hc' x y, hc x y]
  have h0 : δ 1 = 0 := by simp [δ, ht1]
  have he : δ = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change δ x = 0
    refine hj.2.1.induction_on (p := fun t => δ t = 0) x
      (isClosed_eq δ.continuous continuous_const) fun f => ?_
    obtain ⟨s,hs'⟩ := finiteSum f
    rw [hs', map_sum, map_sum]
    exact Finset.sum_eq_zero fun n _ => vanish hi ha hj δ hd h0 n _
  have e : σ = σ 1 • τ := sub_eq_zero.mp he
  have hn := congrArg norm e
  rw [hs.2, norm_smul, ht, mul_one] at hn
  have hp : 0 ≤ σ 1 := by simpa using hs.1 1
  have h1 := Complex.eq_coe_norm_of_nonneg hp
  rw [← hn, Complex.ofReal_one] at h1
  exact e.trans (by rw [h1, one_smul])

open private reflectPositive from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Expectation
open ExpandedFA.CStar.OrderNormMonotonicity

private lemma getExpectation (hi : Irrational θ) (ha : Rotates (phase θ) α)
    (hj : IsFull α counting h j) :
    ∃ E : B →L[ℂ] A, (∀ f, E (j f) = f 1) ∧ (∀ x, ‖E x‖ ≤ ‖x‖) ∧
      ∀ x : B, (∃ a : A, E (star x * x) = star a * a) ∧
        (E (star x * x) = 0 → x = 0) := by
  obtain ⟨_,_,_,_,_,H,N,I,L,π,hd,hπ,C,K,q,_,hq,hr⟩ :=
    (presentation.{u,0} θ hi).2 α h ha j hj
  have hn : ∀ f T, RegularComparison.Spec.Regular α counting h π f T → ‖j f‖ = ‖T‖ := by
    intro f T ht
    rw [← (hr f).2 T ht, ← dist_zero_right, ← dist_zero_right (q _), ← map_zero q, hq.dist_eq]
  obtain ⟨i,E,P,hi',_,_,he,hp,hc,hf,_⟩ :=
    D02.Expectation.discrete α h π hd hπ j hj.2.1 hj.2.2.1 hj.2.2.2.1 hn
  have hb (x) : ‖E x‖ ≤ ‖x‖ := by
    have hx := hc.2.2 x
    rw [hp, ← dist_zero_right, ← map_zero i, hi'.dist_eq, dist_zero_right] at hx
    exact hx
  refine ⟨E.mkContinuous 1 (by simpa using hb), he, hb, fun x => ?_⟩
  have hx := (star_square_characterization B (star x * x)).mpr ⟨x,rfl⟩
  constructor
  · have hpos := hc.2.1 _ hx
    rw [hp] at hpos
    exact (star_square_characterization A _).mp (reflectPositive i hi'.injective hpos)
  · change E (star x * x) = 0 → _
    intro hz
    have hx0 := hf _ hx (by rw [hp,hz,map_zero])
    exact star_mul_self_eq_zero.mp hx0

theorem rotationTrace : Spec.rotationTrace.{u} := by
  intro θ hi α h ha B _ j hj
  let K : TopologicalSpace.PositiveCompacts Circle :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  obtain ⟨E,he,hb,hf⟩ := getExpectation hi ha hj
  let τ := (mean μ).comp E
  have ht (f : D) : τ (j f) = ∫ z, f 1 z ∂μ := by
    change mean μ (E (j f)) = _
    rw [he]
    rfl
  have h1 : τ 1 = 1 := by
    rw [← ((presentation.{u,0} θ hi).2 α h ha j hj).1, ht]
    simp
  have hn : ‖τ‖ = 1 := by
    apply le_antisymm
    · exact τ.opNorm_le_bound zero_le_one fun x => by
        rw [one_mul]
        exact (mean_bound μ (E x)).trans (hb x)
    · haveI : Nontrivial B := ⟨0,1,fun e => zero_ne_one
        (show (0:ℂ) = 1 by rw [← h1, ← e, map_zero])⟩
      simpa [h1] using τ.le_opNorm (1:B)
  have hp : IsFaithful B τ := by
    have hh (x : B) : 0 ≤ τ (star x * x) ∧ (τ (star x * x) = 0 → x = 0) := by
      obtain ⟨⟨a,heq⟩,hz⟩ := hf x
      change 0 ≤ mean μ (E (star x * x)) ∧ (mean μ (E (star x * x)) = 0 → x = 0)
      rw [heq] at hz ⊢
      exact ⟨(mean_square μ a).1, hz ∘ (mean_square μ a).2⟩
    exact ⟨fun x => (hh x).1, fun x => (hh x).2⟩
  have hc := cyclic μ ha hj τ ht
  exact ⟨μ, inferInstance, inferInstance, E, τ, he, fun _ => rfl,
    ⟨hp.1, hn⟩, hp, hc, unique_state hi ha hj τ hn h1 hc⟩

end IndexGeometry.AN10.Rotation
