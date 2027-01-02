import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.Domination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.StrongUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.ApproximateIdentity
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
namespace IndexGeometry.AN10.C03.Domination
open Filter Topology States.Spec
open scoped ComplexOrder InnerProductSpace CStarAlgebra
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (φ : A →L[ℂ] ℂ)

private abbrev Effects :=
  {D : H →L[ℂ] H // 0 ≤ D ∧ D ≤ 1 ∧ D ∈ Star.Spec.commutant H (Set.range π)}

private abbrev Interval :=
  {ψ : A →L[ℂ] ℂ // IsPositiveFunctional A ψ ∧ IsPositiveFunctional A (φ - ψ)}

private def orbit : A →ₗ[ℂ] H where
  toFun a := π a ξ
  map_add' a b := by simp
  map_smul' c a := by simp

private def coeff (D : H →L[ℂ] H) : A →L[ℂ] ℂ where
  toFun a := ⟪ξ, D (π a ξ)⟫_ℂ
  map_add' a b := by simp [inner_add_right]
  map_smul' c a := by simp [inner_smul_right]
  cont := by fun_prop

private lemma move (a : A) (x y : H) :
    ⟪x, π (star a) y⟫_ℂ = ⟪π a x, y⟫_ℂ := by
  rw [map_star]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

private lemma matrix (D : Effects π) (x y : A) :
    coeff π ξ D.val (star x * y) = ⟪π x ξ, D.val (π y ξ)⟫_ℂ := by
  change ⟪ξ, (D.val * π (star x * y)) ξ⟫_ℂ = _
  rw [map_mul, ← mul_assoc, D.property.2.2 _ ⟨star x, rfl⟩, mul_assoc]
  exact move π x ξ _

private def forward (hφ : ∀ a, φ a = ⟪ξ, π a ξ⟫_ℂ) (D : Effects π) : Interval φ := by
  refine ⟨coeff π ξ D.val, fun a => ?_, fun a => ?_⟩
  · rw [matrix π ξ D]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp D.property.1).inner_nonneg_right _
  · rw [sub_apply, matrix π ξ D, hφ, map_mul, mul_apply_eq_comp,
      move, ← inner_sub_right]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (sub_nonneg.mpr D.property.2.1)).inner_nonneg_right (π a ξ)

private lemma sqrt_formula (D : Effects π) (a : A) :
    coeff π ξ D.val a = ⟪CFC.sqrt D.val ξ, π a (CFC.sqrt D.val ξ)⟫_ℂ := by
  have hc : Commute D.val (π a) := D.property.2.2 _ ⟨a, rfl⟩
  have hs : Commute (CFC.sqrt D.val) (π a) := by
    rw [CFC.sqrt_eq_cfc]
    exact hc.cfc_nnreal _
  have he : star (CFC.sqrt D.val) = CFC.sqrt D.val :=
    (CFC.sqrt_nonneg D.val).star_eq
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change _ = ⟪ξ, (star (CFC.sqrt D.val) * (π a * CFC.sqrt D.val)) ξ⟫_ℂ
  rw [he, ← hs.eq, ← mul_assoc, CFC.sqrt_mul_sqrt_self _ D.property.1]
  rfl

private lemma determined (hd : DenseRange (fun a => π a ξ)) (D E : H →L[ℂ] H)
    (h : ∀ x y : A, ⟪π x ξ, D (π y ξ)⟫_ℂ = ⟪π x ξ, E (π y ξ)⟫_ℂ) :
    D = E := by
  ext v
  refine hd.induction_on v (p := fun z => D z = E z)
    (isClosed_eq D.continuous E.continuous) fun y => ?_
  apply ext_inner_left ℂ
  intro w
  exact hd.induction_on w (p := fun z => ⟪z, D (π y ξ)⟫_ℂ = ⟪z, E (π y ξ)⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x => h x y

private lemma represent (hd : DenseRange (fun a => π a ξ))
    (hφ : ∀ a, φ a = ⟪ξ, π a ξ⟫_ℂ) (ψ : Interval φ) :
    ∃ D : H →L[ℂ] H, 0 ≤ D ∧ D ≤ 1 ∧
      ∀ x y : A, ⟪π x ξ, D (π y ξ)⟫_ℂ = ψ.val (star x * y) := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let g : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ψ.val.toLinearMap (fun x hx => by
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    exact ψ.property.1 b)
  let f : A →ₗ[ℂ] g.GNS :=
    UniformSpace.Completion.toComplₗᵢ.toLinearMap.comp g.toPreGNS.toLinearMap
  have hf (x y : A) : ⟪f x, f y⟫_ℂ = ψ.val (star x * y) := by
    change ⟪(g.toPreGNS x : g.GNS), (g.toPreGNS y : g.GNS)⟫_ℂ = _
    rw [UniformSpace.Completion.inner_coe]
    rfl
  have he : DenseRange (orbit π ξ) := hd
  have hb (x : A) : ‖f x‖ ≤ 1 * ‖orbit π ξ x‖ := by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hf]
    have h : ψ.val (star x * x) ≤ φ (star x * x) :=
      sub_nonneg.mp (ψ.property.2 x)
    rw [hφ, map_mul π, mul_apply_eq_comp, move] at h
    exact (Complex.le_def.mp h).1
  let T := f.extendOfNorm (orbit π ξ)
  have ht : ‖T‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le he zero_le_one hb
  have ht' (x : A) : T (π x ξ) = f x := LinearMap.extendOfNorm_eq he ⟨1, hb⟩ x
  let D := (ContinuousLinearMap.adjoint T).comp T
  have hp : 0 ≤ D := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self T)
  refine ⟨D, hp, (CStarAlgebra.norm_le_one_iff_of_nonneg D hp).mp ?_, fun x y => ?_⟩
  · apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans ht
  · unfold D
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ht', ht', hf]

private lemma commutes (hd : DenseRange (fun a => π a ξ))
    (ψ : A →L[ℂ] ℂ) (D : H →L[ℂ] H)
    (h : ∀ x y : A, ⟪π x ξ, D (π y ξ)⟫_ℂ = ψ (star x * y)) :
    D ∈ Star.Spec.commutant H (Set.range π) := by
  rintro _ ⟨a, rfl⟩
  apply determined π ξ hd
  intro x y
  change ⟪π x ξ, D (π a (π y ξ))⟫_ℂ = ⟪π x ξ, π a (D (π y ξ))⟫_ℂ
  have hm := move π (star a) (π x ξ) (D (π y ξ))
  rw [star_star] at hm
  have prod (b c : A) : π b (π c ξ) = π (b * c) ξ := by
    rw [map_mul, mul_apply_eq_comp]
  rw [hm, prod, prod, h, h, star_mul, star_star, mul_assoc]

private lemma recover (hd : DenseRange (fun a => π a ξ))
    (ψ : A →L[ℂ] ℂ) (D : H →L[ℂ] H)
    (h : ∀ x y : A, ⟪π x ξ, D (π y ξ)⟫_ℂ = ψ (star x * y)) :
    coeff π ξ D = ψ := by
  let I : Star.Spec.ClosedTwoSidedIdeal A :=
    ⟨⊤, isClosed_univ, ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩
  obtain ⟨ι, po, ne, di, e, he⟩ := (C02.ideals_and_approximate_identities A I).2
  have hn : Star.Spec.Nondegenerate A H π := by
    intro z
    apply closure_mono _ (hd z)
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, ξ, rfl⟩
  have ht := StrongUnit.strongConvergence A H π hn ι e he ξ
  ext a
  have ha : Tendsto (fun i => star (e i) * a) atTop (𝓝 a) := by
    simpa only [star_mul, star_star] using ((he.2 (star a) trivial).2.star)
  have hl : Tendsto (fun i => ⟪π (e i) ξ, D (π a ξ)⟫_ℂ) atTop
      (𝓝 ⟪ξ, D (π a ξ)⟫_ℂ) := ht.inner tendsto_const_nhds
  simp only [h] at hl
  exact tendsto_nhds_unique hl ((ψ.continuous.tendsto a).comp ha)

theorem correspondence : Spec.Correspondence.{u,v} := by
  intro A _ H _ _ _ π ξ φ hd hφ
  have bij : Function.Bijective (forward π ξ φ hφ) := by
    constructor
    · intro D E he
      apply Subtype.ext
      apply determined π ξ hd
      intro x y
      rw [← matrix π ξ D, ← matrix π ξ E]
      exact congrArg (fun ψ : Interval φ => ψ.val (star x * y)) he
    · intro ψ
      obtain ⟨D, hp, hl, h⟩ := represent π ξ φ hd hφ ψ
      refine ⟨⟨D, hp, hl, commutes π ξ hd ψ.val D h⟩, Subtype.ext ?_⟩
      exact recover π ξ hd ψ.val D h
  exact ⟨Equiv.ofBijective _ bij, fun D a => ⟨rfl, sqrt_formula π ξ D a⟩⟩

end IndexGeometry.AN10.C03.Domination
