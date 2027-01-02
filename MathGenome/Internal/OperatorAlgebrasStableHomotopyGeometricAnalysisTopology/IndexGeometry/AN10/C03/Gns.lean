import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.Gns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.PositiveExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.ApproximateIdentity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.StrongUnit
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C03.Gns
open IndexGeometry.AN10.Star.Spec States.Spec Filter Topology
open scoped InnerProductSpace CStarAlgebra ComplexOrder
universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma units (A : Type u) [NonUnitalCStarAlgebra A] :
    ∃ (ι : Type u) (_ : Preorder ι) (_ : Nonempty ι) (_ : IsDirectedOrder ι)
      (e : ι → A), ApproximateUnit A ι e := by
  let I : ClosedTwoSidedIdeal A :=
    ⟨⊤, isClosed_univ, ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩
  exact (C02.ideals_and_approximate_identities A I).2

private lemma nondeg (π : Representation A H) (ξ : H) (hc : Cyclic A H π ξ) :
    Nondegenerate A H π := by
  apply Dense.mono _ hc
  rintro _ ⟨a, rfl⟩
  exact Submodule.subset_span ⟨a, ξ, rfl⟩

private lemma classes (π : Representation A H) (ξ : H) (f : A →L[ℂ] ℂ)
    (hf : ∀ a, f a = ⟪ξ, π a ξ⟫_ℂ) (a b : A) :
    ⟪π a ξ, π b ξ⟫_ℂ = f (star a * b) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hf, map_mul, map_star]
  rfl

private def orbit (π : Representation A H) (ξ : H) : A →ₗ[ℂ] H where
  toFun a := π a ξ
  map_add' a b := by simp
  map_smul' z a := by simp

theorem uniqueness : Spec.Uniqueness.{u,v,w} := by
  intro A _ f H K _ _ _ _ _ _ π ρ ξ η hπ hρ hf hg
  have hn (a : A) : ‖orbit ρ η a‖ = ‖orbit π ξ a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖ρ a η‖ ^ 2 = ‖π a ξ‖ ^ 2
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      classes ρ η f hg, classes π ξ f hf]
  let U := (LinearEquiv.refl ℂ A).extendOfIsometry (orbit π ξ) (orbit ρ η) hπ hρ hn
  have hu (a : A) : U (π a ξ) = ρ a η :=
    LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ A) (orbit π ξ) (orbit ρ η) hπ hρ hn a
  obtain ⟨ι, _, _, _, e, he⟩ := units A
  have h₁ := StrongUnit.strongConvergence A H π (nondeg π ξ hπ) ι e he ξ
  have h₂ := StrongUnit.strongConvergence A K ρ (nondeg ρ η hρ) ι e he η
  refine ⟨U, ⟨tendsto_nhds_unique ((U.continuous.tendsto ξ).comp h₁) ?_, ?_⟩, ?_⟩
  · simpa only [Function.comp_def, hu] using
      (show Tendsto (fun i => U (π (e i) ξ)) atTop (𝓝 η) by simp only [hu]; exact h₂)
  · intro a x
    change DenseRange (fun b => π b ξ) at hπ
    apply congrFun (hπ.equalizer (U.continuous.comp (π a).continuous)
      ((ρ a).continuous.comp U.continuous) ?_) x
    funext b
    change U (π a (π b ξ)) = ρ a (U (π b ξ))
    rw [hu]
    simpa only [map_mul, mul_apply_eq_comp] using hu (a * b)
  · intro V hV
    change DenseRange (fun b => π b ξ) at hπ
    apply LinearIsometryEquiv.ext
    apply congrFun (hπ.equalizer V.continuous U.continuous ?_)
    funext a
    change V (π a ξ) = U (π a ξ)
    rw [hu, hV.2, hV.1]


private lemma vectorLimit (π : Representation A H) (ξ : H) (f : A →L[ℂ] ℂ)
    (hp : IsPositiveFunctional A f) (hf : ∀ a, f a = ⟪ξ, π a ξ⟫_ℂ)
    (hn : ‖ξ‖ ^ 2 = ‖f‖)
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (e : ι → A) (he : ApproximateUnit A ι e) :
    Tendsto (fun i => π (e i) ξ) atTop (𝓝 ξ) := by
  obtain ⟨h₂,h₁⟩ := PositiveExtension.limits A f hp ι e he
  have hs (i : ι) : star (e i) = e i := by
    let := CStarAlgebra.spectralOrder A
    let := CStarAlgebra.spectralOrderedRing A
    exact ((ExpandedFA.CStar.PositiveConeSquareRoots.positive_iff_nonneg _).mp
      (he.1 i).2.1).star_eq
  have ht : Tendsto (fun i => ‖ξ - π (e i) ξ‖ ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ‖f‖) |>.sub
      ((Complex.continuous_re.continuousAt.tendsto.comp h₁).const_mul (2 : ℝ))).add
        (Complex.continuous_re.continuousAt.tendsto.comp h₂)
    have hz : ‖f‖ - 2 * ‖f‖ + ‖f‖ = 0 := by ring
    simp only [Function.comp_def, Complex.ofReal_re, hz] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [norm_sub_sq (𝕜 := ℂ), hn, norm_sq_eq_re_inner (𝕜 := ℂ) (π (e i) ξ), classes π ξ f hf,
      hs, ← hf]
    rfl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, norm_sub_rev ξ] using ht.sqrt

private lemma restrictCyclic (π : Representation A H) (ξ : H)
    (q : Unitization ℂ A →ₗ[ℂ] H) (hd : DenseRange q)
    (h1 : q 1 = ξ) (ha : ∀ a : A, q (a : Unitization ℂ A) = π a ξ)
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (e : ι → A) (ht : Tendsto (fun i => π (e i) ξ) atTop (𝓝 ξ)) :
    Cyclic A H π ξ := by
  intro y
  refine hd.induction_on y isClosed_closure ?_
  intro x
  have hx : q x = π x.snd ξ + x.fst • ξ := by
    have h : x = (x.snd : Unitization ℂ A) + x.fst • (1 : Unitization ℂ A) := by
      apply Unitization.ext <;> simp
    conv_lhs => rw [h, map_add, map_smul, h1, ha]
  rw [hx]
  apply mem_closure_of_tendsto (tendsto_const_nhds.add (ht.const_smul x.fst))
  exact Eventually.of_forall fun i => ⟨x.snd + x.fst • e i, by simp⟩

open ExpandedFA.CStar.CyclicGNS
open private classMap classMap_inner classMap_dense classMap_action from
  MathGenome.Internal.FunctionalAnalysis.ExpandedFA.CStar.CyclicGNS

open private positiveMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.PositiveExtension

/-- Using the unnormalized extension also covers the zero functional. -/
theorem existence : Spec.Existence.{u} := by
  intro A _ f hp
  obtain ⟨F, hF, hnF, hext⟩ := PositiveExtension.extension A f hp
  let := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  let p : Unitization ℂ A →ₚ[ℂ] ℂ := (positiveMap F hF).toPositiveLinearMap
  let q := classMap p
  let ξ := q 1
  let π : Representation A p.GNS := p.gnsNonUnitalStarAlgHom.comp (inclusion A)
  have ha (a : A) : q (a : Unitization ℂ A) = π a ξ := by
    have h := classMap_action p (a : Unitization ℂ A) 1
    rw [mul_one] at h
    exact h.symm
  have hi (x : Unitization ℂ A) : ⟪ξ, q x⟫_ℂ = F x := by
    have h := classMap_inner p 1 x
    rw [star_one, one_mul] at h
    exact h
  have hf (a : A) : f a = ⟪ξ, π a ξ⟫_ℂ := by
    rw [← ha, hi, hext]
    simp
  have hn : ‖ξ‖ ^ 2 = ‖f‖ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (⟪ξ, q 1⟫_ℂ).re = _
    rw [hi, ← PositiveExtension.normOneValue _ F hF, hnF, Complex.ofReal_re]
  obtain ⟨ι, _, _, _, e, he⟩ := units A
  have hc := restrictCyclic π ξ q (classMap_dense p) rfl ha e
    (vectorLimit π ξ f hp hf hn e he)
  refine ⟨p.GNS, inferInstance, inferInstance, inferInstance, π, ξ, nondeg π ξ hc, hc,
    hf, hn, classes π ξ f hf, ?_⟩
  intro x a
  rw [map_mul]
  rfl

end IndexGeometry.AN10.C03.Gns
