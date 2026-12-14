import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ChainMetric
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.DerivedLowerSeries
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Manifold

namespace LocalUniformity.ChainMetric

universe u v

noncomputable section

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  (B : AdaptedIntegralBasis X d)

private theorem basis_respectsFiltration :
    ChartSpec.RespectsFiltration B.basis X.toFilteredLieGroup := by
  intro j
  obtain ⟨l, _, hl⟩ := B.adapted_tail j
  exact ⟨{i | l ≤ (i : ℕ)}, hl⟩

private theorem orderedChart_apply_orderedExponential (x : Fin d → ℝ) :
    B.orderedChart (orderedExponential (fun i => B.basis i) x) = x :=
  B.orderedChart.apply_symm_apply x

private theorem orderedChart_one : B.orderedChart 1 = 0 := by
  have h : orderedExponential (fun i => B.basis i) 0 = 1 := by
    unfold orderedExponential
    induction d using Nat.rec generalizing N with
    | zero => simp
    | succ d _ =>
      simp only [Pi.zero_apply, zero_smul, (ExpDerivative.exponential N).1.1]
      simp
  rw [← h, orderedChart_apply_orderedExponential]

private theorem norm_le_of_deriv_bound {ι : Type} [Fintype ι]
    {f : (ι → ℝ) → (Fin d → ℝ)} {M H : ℝ} {x : ι → ℝ}
    (hx : ‖x‖ ≤ M) (hf : f 0 = 0) (hM : 0 ≤ M)
    (h : ∀ y, ‖y‖ ≤ M → ∃ L : (ι → ℝ) →L[ℝ] (Fin d → ℝ),
      HasFDerivAt f L y ∧ ‖L‖ ≤ H) :
    ‖f x‖ ≤ H * ‖x‖ := by
  have hh (y : ι → ℝ) (hy : y ∈ Metric.closedBall 0 M) :
      DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ H := by
    obtain ⟨L, hd, hL⟩ := h y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
    exact ⟨hd.differentiableAt, hd.fderiv.symm ▸ hL⟩
  have hh' := (convex_closedBall (0 : ι → ℝ) M).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hh y hy).1) (fun y hy => (hh y hy).2)
    (Metric.mem_closedBall_self hM) (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  simpa [hf] using hh'

theorem singleStep_conditional
    (hc : ChartSpec.coordinateChangesStatement.{u,v}) :
    ChainMetricSpec.singleStepStatement.{u,v} := by
  intro s k
  obtain ⟨D, C, hC⟩ := hc s k
  use C
  intro N d M X B hs hM hB g hg
  obtain ⟨f, hleft, _, _, hf, _, hf0⟩ := hC N d M X.toFilteredLieGroup B.basis hs hM hB
    (basis_respectsFiltration B)
  have hfB : ∀ g : N.G, f (ChartSpec.logCoords B.basis g) = B.orderedChart g := by
    intro g
    have he : orderedExponential (fun i => B.basis i) (B.orderedChart g) = g :=
      B.orderedChart.symm_apply_apply g
    simpa only [he] using hleft (B.orderedChart g)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hh : ‖f (ChartSpec.logCoords B.basis g)‖ ≤
      ChainMetricSpec.budget d M C * ‖ChartSpec.logCoords B.basis g‖ := by
    apply norm_le_of_deriv_bound (M := (M : ℝ)) (hg.trans hM') hf0 (by positivity)
    obtain ⟨_, _, _, _, _, h⟩ := hf
    exact fun y hy => (h y hy).2
  change min ‖B.orderedChart (1 * g⁻¹)‖ ‖B.orderedChart (g * (1 : N.G)⁻¹)‖ ≤ _
  rw [inv_one, mul_one]
  exact (min_le_right _ _).trans (by simpa only [hfB] using hh)

private theorem stepCost_nonneg (x y : N.G) : 0 ≤ B.stepCost x y :=
  le_min (norm_nonneg _) (norm_nonneg _)

private theorem stepCost_comm (x y : N.G) : B.stepCost x y = B.stepCost y x :=
  min_comm _ _

private theorem stepCost_self (x : N.G) : B.stepCost x x = 0 := by
  simp [AdaptedIntegralBasis.stepCost, orderedChart_one]

private theorem stepCost_mul_right (x y a : N.G) : B.stepCost (x * a) (y * a) = B.stepCost x y := by
  simp [AdaptedIntegralBasis.stepCost, mul_assoc]

private theorem chainCost_nonneg (x y : N.G) (l : List N.G) :
    0 ≤ B.chainCost x l y := by
  induction l generalizing x with
  | nil => exact stepCost_nonneg B x y
  | cons z l ih =>
    exact add_nonneg (stepCost_nonneg B x z) (ih z)

private theorem chainDistance_nonneg (x y : N.G) : 0 ≤ B.chainDistance x y :=
  le_ciInf (chainCost_nonneg B x y)

private theorem chainDistance_le_chainCost (x y : N.G) (l : List N.G) :
    B.chainDistance x y ≤ B.chainCost x l y :=
  ciInf_le ⟨0, by rintro _ ⟨l, rfl⟩; exact chainCost_nonneg B x y l⟩ l

private theorem chainDistance_le_stepCost (x y : N.G) :
    B.chainDistance x y ≤ B.stepCost x y :=
  chainDistance_le_chainCost B x y []

private theorem chainDistance_self (x : N.G) : B.chainDistance x x = 0 :=
  (chainDistance_le_stepCost B x x |>.trans (stepCost_self B x).le).antisymm
    (chainDistance_nonneg B x x)

private theorem chainCost_concat (x y z : N.G) (l m : List N.G) :
    B.chainCost x (l ++ y :: m) z = B.chainCost x l y + B.chainCost y m z := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simpa only [List.cons_append, AdaptedIntegralBasis.chainCost, add_assoc] using
      congrArg (B.stepCost x a + ·) (ih a)

private theorem chainCost_reverse (x y : N.G) (l : List N.G) :
    B.chainCost y l.reverse x = B.chainCost x l y := by
  induction l generalizing x with
  | nil => exact stepCost_comm B y x
  | cons a l ih =>
    rw [List.reverse_cons, show [a] = a :: [] by rfl, chainCost_concat, ih]
    simp only [AdaptedIntegralBasis.chainCost, stepCost_comm B a x, add_comm]

private theorem chainDistance_comm (x y : N.G) : B.chainDistance x y = B.chainDistance y x := by
  have h (x y : N.G) : B.chainDistance x y ≤ B.chainDistance y x := by
    apply le_ciInf
    intro l
    rw [← chainCost_reverse B y x l]
    exact chainDistance_le_chainCost B _ _ _
  exact (h x y).antisymm (h y x)

private theorem chainDistance_triangle (x y z : N.G) :
    B.chainDistance x z ≤ B.chainDistance x y + B.chainDistance y z := by
  have hx (m : List N.G) : B.chainDistance x z - B.chainCost y m z ≤ B.chainDistance x y := by
    apply le_ciInf
    intro l
    rw [sub_le_iff_le_add, ← chainCost_concat]
    exact chainDistance_le_chainCost B _ _ _
  rw [← sub_le_iff_le_add']
  apply le_ciInf
  intro m
  exact sub_le_comm.mp (hx m)

private theorem chainCost_mul_right (x y a : N.G) (l : List N.G) :
    B.chainCost (x * a) (l.map (· * a)) (y * a) = B.chainCost x l y := by
  induction l generalizing x with
  | nil => exact stepCost_mul_right B _ _ _
  | cons z l ih =>
    simp only [List.map_cons, AdaptedIntegralBasis.chainCost, stepCost_mul_right, ih]

theorem chainDistance_mul_right (x y a : N.G) :
    B.chainDistance (x * a) (y * a) = B.chainDistance x y := by
  have h (x y a : N.G) : B.chainDistance (x * a) (y * a) ≤ B.chainDistance x y := by
    apply le_ciInf
    intro l
    rw [← chainCost_mul_right B x y a l]
    exact chainDistance_le_chainCost B _ _ _
  exact (h x y a).antisymm (by simpa [mul_assoc] using h (x*a) (y*a) a⁻¹)


private theorem quotientDistance_le (x y : N.G) :
    B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ B.chainDistance x y := by
  apply csInf_le
  · use 0
    rintro _ ⟨a, b, _, _, rfl⟩
    exact chainDistance_nonneg B a b
  · exact ⟨x, y, rfl, rfl, rfl⟩

private theorem quotientDistance_approx (x y : N.G) (r : ℝ)
    (hr : B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) < r) :
    ∃ a : X.lattice, B.chainDistance x (y * a) < r := by
  have hne : {r : ℝ | ∃ a b : N.G, (QuotientGroup.mk a : X.Quotient) = QuotientGroup.mk x ∧
      (QuotientGroup.mk b : X.Quotient) = QuotientGroup.mk y ∧ r = B.chainDistance a b}.Nonempty :=
    ⟨B.chainDistance x y, x, y, rfl, rfl, rfl⟩
  obtain ⟨_, ⟨a, b, ha, hb, rfl⟩, hab⟩ := exists_lt_of_csInf_lt hne hr
  have hxa : x⁻¹ * a ∈ X.lattice := QuotientGroup.eq.mp ha.symm
  have hyb : y⁻¹ * b ∈ X.lattice := QuotientGroup.eq.mp hb.symm
  let γ : X.lattice := ⟨y⁻¹ * b * (x⁻¹ * a)⁻¹, X.lattice.mul_mem hyb (X.lattice.inv_mem hxa)⟩
  refine ⟨γ, ?_⟩
  have h₁ : a * (x⁻¹ * a)⁻¹ = x := by simp
  have h₂ : b * (x⁻¹ * a)⁻¹ = y * (γ : N.G) := by simp [γ, mul_assoc]
  rw [← h₁, ← h₂, chainDistance_mul_right B]
  exact hab

private theorem quotientDistance_nonneg (x y : X.Quotient) : 0 ≤ B.quotientDistance x y := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    induction y using QuotientGroup.induction_on with
    | H y =>
      by_contra! h
      obtain ⟨a, ha⟩ := quotientDistance_approx B x y 0 h
      exact ha.not_ge (chainDistance_nonneg B _ _)

private theorem quotientDistance_self (x : X.Quotient) : B.quotientDistance x x = 0 := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    apply le_antisymm _ (quotientDistance_nonneg B _ _)
    simpa only [chainDistance_self] using quotientDistance_le B x x

private theorem quotientDistance_comm (x y : X.Quotient) :
    B.quotientDistance x y = B.quotientDistance y x := by
  unfold AdaptedIntegralBasis.quotientDistance
  congr 1
  ext r
  exact ⟨fun ⟨a, b, ha, hb, hr⟩ => ⟨b, a, hb, ha, hr.trans (chainDistance_comm B a b)⟩,
    fun ⟨b, a, hb, ha, hr⟩ => ⟨a, b, ha, hb, hr.trans (chainDistance_comm B b a)⟩⟩

private theorem quotientDistance_triangle (x y z : X.Quotient) :
    B.quotientDistance x z ≤ B.quotientDistance x y + B.quotientDistance y z := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    induction y using QuotientGroup.induction_on with
    | H y =>
      induction z using QuotientGroup.induction_on with
      | H z =>
        apply le_of_forall_pos_lt_add
        intro ε hε
        obtain ⟨a, ha⟩ := quotientDistance_approx B x y _ (lt_add_of_pos_right _ (half_pos hε))
        obtain ⟨b, hb⟩ := quotientDistance_approx B y z _ (lt_add_of_pos_right _ (half_pos hε))
        have hq : B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk z) ≤
            B.chainDistance x ((z * b) * a) := by
          simpa only [QuotientGroup.mk_mul_of_mem _ a.property,
            QuotientGroup.mk_mul_of_mem _ b.property] using quotientDistance_le B x ((z * b) * a)
        have ht := chainDistance_triangle B x (y * a) ((z * b) * a)
        rw [chainDistance_mul_right B y (z * b)] at ht
        linarith

private theorem quotient_ball (x : N.G) (r : ℝ) :
    {a : X.Quotient | B.quotientDistance (QuotientGroup.mk x) a < r} =
      QuotientGroup.mk '' {y : N.G | B.chainDistance x y < r} := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H y =>
    constructor
    · intro h
      obtain ⟨a, ha⟩ := quotientDistance_approx B x y r h
      exact ⟨y * a, ha, QuotientGroup.mk_mul_of_mem y a.property⟩
    · rintro ⟨b, hb, hby⟩
      exact (by simpa only [hby] using quotientDistance_le B x b : _ ≤ _).trans_lt hb

private theorem quotientMetric_of_group (m : MetricSpace N.G)
    (hm : m.toUniformSpace.toTopologicalSpace = N.topology)
    (hd : ∀ x y, m.toDist.dist x y = B.chainDistance x y) :
    (∃ m : MetricSpace X.Quotient,
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X.Quotient) ∧
      ∀ x y, m.toDist.dist x y = B.quotientDistance x y) ∧
    ∀ x : N.G, ∃ r : ℝ, 0 < r ∧ ∀ y z : N.G,
      B.chainDistance x y < r → B.chainDistance x z < r →
      B.quotientDistance (QuotientGroup.mk y) (QuotientGroup.mk z) = B.chainDistance y z := by
  have hball (x : N.G) (r : ℝ) : IsOpen {y : N.G | B.chainDistance x y < r} := by
    rw [← hm]
    letI := m
    have he : {y : N.G | B.chainDistance x y < r} = Metric.ball x r := by
      ext y
      simp [Metric.mem_ball, hd, chainDistance_comm B]
    rw [he]
    exact Metric.isOpen_ball
  have hopen (S : Set X.Quotient) : IsOpen S ↔
      ∀ q ∈ S, ∃ ε > 0, ∀ p, B.quotientDistance q p < ε → p ∈ S := by
    constructor
    · intro hS q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      let T : Set N.G := QuotientGroup.mk ⁻¹' S
      have hT : IsOpen T := hS.preimage QuotientGroup.continuous_mk
      rw [← hm] at hT
      letI := m
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hT x hq
      refine ⟨ε, hε, fun p hp => ?_⟩
      have hp' : p ∈ {a : X.Quotient | B.quotientDistance (QuotientGroup.mk x) a < ε} := hp
      rw [quotient_ball B] at hp'
      obtain ⟨y, hy, rfl⟩ := hp'
      exact hsub (by simpa [Metric.mem_ball, hd, chainDistance_comm B] using hy)
    · intro hS
      apply isOpen_iff_mem_nhds.mpr
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨ε, hε, hsub⟩ := hS _ hq
      let T : Set X.Quotient := {p | B.quotientDistance (QuotientGroup.mk x) p < ε}
      have hT : IsOpen T := by
        dsimp [T]
        rw [quotient_ball B]
        exact QuotientGroup.isOpenMap_coe _ (hball x ε)
      exact Filter.mem_of_superset (hT.mem_nhds (by simpa [T, quotientDistance_self B] using hε))
        (fun p hp => hsub p hp)
  have hsep (x y : X.Quotient) (hxy : B.quotientDistance x y = 0) : x = y := by
    haveI : DiscreteTopology X.lattice := X.isLattice.1
    haveI : T1Space X.Quotient := QuotientGroup.t1Space_iff.mpr X.lattice.isClosed_of_discreteTopology
    by_contra h
    obtain ⟨ε, hε, hsub⟩ := (hopen {y}ᶜ).mp isClosed_singleton.isOpen_compl x (by simpa using h)
    exact (by simp : y ∉ ({y}ᶜ : Set X.Quotient)) (hsub y (by rwa [hxy]))
  refine ⟨⟨MetricSpace.ofDistTopology B.quotientDistance (quotientDistance_self B)
      (quotientDistance_comm B) (quotientDistance_triangle B) hopen hsep, rfl, fun _ _ => rfl⟩, ?_⟩
  intro x
  haveI : DiscreteTopology X.lattice := X.isLattice.1
  have hopen : IsOpen ({1} : Set X.lattice) := isOpen_discrete _
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp hopen
  have hU1 : (1 : N.G) ∈ U := by
    have h : (1 : X.lattice) ∈ (Subtype.val ⁻¹' U : Set X.lattice) := by
      rw [hpre]
      simp
    exact h
  have hV : IsOpen {y : N.G | x⁻¹ * y ∈ U} := hU.preimage (continuous_const.mul continuous_id)
  rw [← hm] at hV
  letI := m
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV x (by simpa using hU1)
  refine ⟨ε / 4, by positivity, fun y z hy hz => ?_⟩
  apply le_antisymm (quotientDistance_le B y z)
  by_contra! hbad
  obtain ⟨a, ha⟩ := quotientDistance_approx B y z _ hbad
  have h₁ := chainDistance_triangle B y x z
  have h₂ := chainDistance_triangle B x y (z * a)
  have h₃ := chainDistance_triangle B x (z * a) (x * a)
  rw [chainDistance_mul_right B z x] at h₃
  rw [chainDistance_comm B y x] at h₁
  rw [chainDistance_comm B z x] at h₃
  have hxa : x * (a : N.G) ∈ Metric.ball x ε := by
    simp only [Metric.mem_ball, hd, chainDistance_comm B (x * (a : N.G)) x]
    linarith
  have hA : (a : N.G) ∈ U := by simpa only [mem_ofPred_eq, inv_mul_cancel_left] using hsub hxa
  have hA' : a = 1 := by simpa only [← mem_preimage, hpre, mem_singleton_iff] using hA
  simp [hA'] at ha


set_option backward.isDefEq.respectTransparency false

open private radial_deriv_at_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative

local notation "I" => 𝓘(ℝ, N.Model)
local notation "J" => 𝓘(ℝ, ℝ)

private theorem mfderiv_mul_at_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → N.G} {x : E}
    (hf : MDifferentiableAt 𝓘(ℝ, E) I f x) (hg : MDifferentiableAt 𝓘(ℝ, E) I g x)
    (hf1 : f x = 1) (hg1 : g x = 1) (w : E) :
    (show N.Model from mfderiv 𝓘(ℝ, E) I (fun y => f y * g y) x w) =
    (show N.Model from mfderiv 𝓘(ℝ, E) I f x w) +
    (show N.Model from mfderiv 𝓘(ℝ, E) I g x w) := by
  let F : N.G × N.G → N.G := fun p => p.1 * p.2
  have hF := (contMDiff_mul I ∞).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    (x := (f x, g x))
  have hD := (hF.hasMFDerivAt.comp x (hf.hasMFDerivAt.prodMk hg.hasMFDerivAt)).mfderiv
  change mfderiv 𝓘(ℝ,E) I (F ∘ fun y => (f y, g y)) x = _ at hD
  change (show N.Model from mfderiv 𝓘(ℝ,E) I (F ∘ fun y => (f y, g y)) x w) = _
  rw [hD]
  change (show N.Model from mfderiv ((I).prod I) I F (f x, g x)
    (mfderiv 𝓘(ℝ,E) I f x w, mfderiv 𝓘(ℝ,E) I g x w)) = _
  let v : TangentSpace ((I).prod I) (f x, g x) :=
    (mfderiv 𝓘(ℝ,E) I f x w, mfderiv 𝓘(ℝ,E) I g x w)
  have he := mfderiv_prod_eq_add_apply (v := v) hF
  change (show N.Model from mfderiv ((I).prod I) I F (f x, g x) v) = _
  refine he.trans ?_
  change (show N.Model from mfderiv I I (fun z : N.G => z * g x) (f x)
    (mfderiv 𝓘(ℝ,E) I f x w)) +
    (show N.Model from mfderiv I I (fun z : N.G => f x * z) (g x)
    (mfderiv 𝓘(ℝ,E) I g x w)) = _
  have h₁ : (fun z : N.G => z * g x) = id := by funext z; simp [hg1]
  have h₂ : (fun z : N.G => f x * z) = id := by funext z; simp [hf1]
  rw [h₁, h₂, mfderiv_id, mfderiv_id]
  rfl

private theorem smooth_finite_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List (E → N.G)) (hs : ∀ f ∈ l, ContMDiff 𝓘(ℝ, E) I ∞ f) :
    ContMDiff 𝓘(ℝ, E) I ∞ (fun x => (l.map (fun f => f x)).prod) := by
  induction l with
  | nil => exact contMDiff_const
  | cons f l ih =>
    have hf := hs f (List.mem_cons_self ..)
    have hl := ih (fun g hg => hs g (List.mem_cons_of_mem _ hg))
    exact hf.mul hl

private theorem mfderiv_finite_product_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List (E → N.G)) (hs : ∀ f ∈ l, ContMDiff 𝓘(ℝ, E) I ∞ f)
    (h0 : ∀ f ∈ l, f 0 = 1) (w : E) :
    (show N.Model from mfderiv 𝓘(ℝ, E) I (fun x => (l.map (fun f => f x)).prod) 0 w) =
      (l.map (fun f => (show N.Model from mfderiv 𝓘(ℝ, E) I f 0 w))).sum := by
  induction l with
  | nil =>
    change (show N.Model from mfderiv 𝓘(ℝ, E) I (fun _ : E => (1 : N.G)) 0 w) = 0
    rw [mfderiv_const]
    rfl
  | cons f l ih =>
    have hf := hs f (List.mem_cons_self ..)
    have hl := fun g hg => hs g (List.mem_cons_of_mem f hg)
    have hl0 := fun g hg => h0 g (List.mem_cons_of_mem f hg)
    have he : (l.map (fun g => g 0)).prod = 1 :=
      List.prod_eq_one (by simpa using hl0)
    have hD := mfderiv_mul_at_one (w := w) (hf.mdifferentiableAt (by simp))
      ((smooth_finite_product l hl).mdifferentiableAt (by simp))
      (h0 f (List.mem_cons_self ..)) he
    exact hD.trans (congrArg ((show N.Model from mfderiv 𝓘(ℝ,E) I f 0 w) + ·) (ih hl hl0))

private theorem orderedExponential_smooth (Y : Fin d → N.Algebra) :
    ContMDiff 𝓘(ℝ, Fin d → ℝ) I ∞ (orderedExponential (N := N) Y) := by
  let f (i : Fin d) (x : Fin d → ℝ) : N.G := N.exp (x i • Y i)
  have h : ∀ g ∈ List.ofFn f, ContMDiff 𝓘(ℝ, Fin d → ℝ) I ∞ g := by
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact ((ExpDerivative.oneParameter N (Y i)).1.comp
      ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).contDiff.contMDiff))
  have he : orderedExponential (N := N) Y = fun x => ((List.ofFn f).map (fun g => g x)).prod := by
    funext x
    simp [orderedExponential, List.map_ofFn, Function.comp_def, f]
  rw [he]
  exact smooth_finite_product (List.ofFn f) h

private theorem mfderiv_orderedExponential_zero (Y : Fin d → N.Algebra) (w : Fin d → ℝ) :
    (show N.Model from mfderiv 𝓘(ℝ, Fin d → ℝ) I (orderedExponential (N := N) Y) 0 w) =
      ∑ i, w i • (show N.Model from Y i) := by
  let f (i : Fin d) (x : Fin d → ℝ) : N.G := N.exp (x i • Y i)
  have h : ∀ g ∈ List.ofFn f, ContMDiff 𝓘(ℝ, Fin d → ℝ) I ∞ g := by
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact ((ExpDerivative.oneParameter N (Y i)).1.comp
      ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).contDiff.contMDiff))
  have h0 : ∀ g ∈ List.ofFn f, g 0 = 1 := by
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    simp [f, (ExpDerivative.exponential N).1.1]
  have he : orderedExponential (N := N) Y = fun x => ((List.ofFn f).map (fun g => g x)).prod := by
    funext x
    simp [orderedExponential, List.map_ofFn, Function.comp_def, f]
  have hd := mfderiv_finite_product_zero (List.ofFn f) h h0 w
  rw [he]
  refine hd.trans ?_
  rw [List.map_ofFn, List.sum_ofFn]
  congr 1
  funext i
  let g := fun t : ℝ => N.exp (t • Y i)
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hgp := (((ExpDerivative.oneParameter N (Y i)).1.mdifferentiableAt (by simp)
      (x := p 0)).hasMFDerivAt.comp (0 : Fin d → ℝ)
      p.hasFDerivAt.hasMFDerivAt).mfderiv
  change (show N.Model from mfderiv 𝓘(ℝ, Fin d → ℝ) I (g ∘ p) 0 w) = _
  rw [hgp]
  simp only [ContinuousLinearMap.comp_apply, map_zero]
  change (show N.Model from mfderiv J I g 0 (w i)) = _
  have hr := radial_deriv_at_zero N (Y i)
  have hh := (mfderiv J I g 0).map_smul (w i) (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at hh
  exact hh.trans (congrArg (w i • ·) hr)


private theorem smallChains (K r : ℝ) (hK : 1 ≤ K)
    (hupdate : ∀ x y : N.G, ‖B.orderedChart x‖ ≤ r → B.stepCost x y ≤ r →
      ‖B.orderedChart y‖ ≤ ‖B.orderedChart x‖ + K * B.stepCost x y)
    (x y : N.G) (l : List N.G)
    (h : ‖B.orderedChart x‖ + K * B.chainCost x l y ≤ r) :
    ‖B.orderedChart y‖ ≤ ‖B.orderedChart x‖ + K * B.chainCost x l y := by
  induction l generalizing x with
  | nil =>
    have h₀ := norm_nonneg (B.orderedChart x)
    have h₁ := stepCost_nonneg B x y
    have h₂ : B.stepCost x y ≤ K * B.stepCost x y := le_mul_of_one_le_left h₁ hK
    exact hupdate x y (by change _ + K * B.stepCost x y ≤ _ at h; linarith)
      (by change _ + K * B.stepCost x y ≤ _ at h; linarith)
  | cons z l ih =>
    change ‖B.orderedChart x‖ + K * (B.stepCost x z + B.chainCost z l y) ≤ r at h
    rw [mul_add] at h
    have h₀ := norm_nonneg (B.orderedChart x)
    have h₁ := stepCost_nonneg B x z
    have h₂ := mul_nonneg (by linarith : 0 ≤ K) (chainCost_nonneg B z y l)
    have h₃ : B.stepCost x z ≤ K * B.stepCost x z := le_mul_of_one_le_left h₁ hK
    have hxz := hupdate x z (by linarith) (by linarith)
    have hzy := ih z (by linarith)
    change _ ≤ _ + K * (B.stepCost x z + B.chainCost z l y)
    rw [mul_add]
    linarith

private theorem smallDistance (K r : ℝ) (hK : 1 ≤ K) (hr : 0 < r)
    (hupdate : ∀ x y : N.G, ‖B.orderedChart x‖ ≤ r → B.stepCost x y ≤ r →
      ‖B.orderedChart y‖ ≤ ‖B.orderedChart x‖ + K * B.stepCost x y)
    (g : N.G) (hg : B.chainDistance 1 g < r / K) :
    ‖B.orderedChart g‖ ≤ K * B.chainDistance 1 g := by
  have hK₀ : 0 < K := by linarith
  apply le_of_forall_gt_imp_ge_of_dense
  intro a ha
  have ht : B.chainDistance 1 g < min (r / K) (a / K) := lt_min hg (by
    rw [lt_div_iff₀ hK₀, mul_comm]
    exact ha)
  obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt ht
  have hh := smallChains B K r hK hupdate 1 g l
    (by simpa [orderedChart_one B, mul_comm K] using
      ((lt_div_iff₀ hK₀).mp ((lt_min_iff.mp hl).1)).le)
  rw [orderedChart_one B, norm_zero, zero_add] at hh
  exact hh.trans (le_of_lt (by
    rw [mul_comm]
    exact (lt_div_iff₀ hK₀).mp (lt_min_iff.mp hl).2))

private theorem groupMetric_of_local (K r : ℝ) (hK : 1 ≤ K) (hr : 0 < r)
    (hupdate : ∀ x y : N.G, ‖B.orderedChart x‖ ≤ r → B.stepCost x y ≤ r →
      ‖B.orderedChart y‖ ≤ ‖B.orderedChart x‖ + K * B.stepCost x y)
    (hcont : ContinuousAt B.orderedChart (1 : N.G)) :
    ∃ m : MetricSpace N.G, m.toUniformSpace.toTopologicalSpace = N.topology ∧
      ∀ x y, m.toDist.dist x y = B.chainDistance x y := by
  have hK₀ : 0 < K := by linarith
  have hshift (x y : N.G) : B.chainDistance x y = B.chainDistance 1 (y * x⁻¹) := by
    simpa only [mul_inv_cancel] using (chainDistance_mul_right B x y x⁻¹).symm
  have hsep (x y : N.G) (h : B.chainDistance x y = 0) : x = y := by
    rw [hshift] at h
    have hh := smallDistance B K r hK hr hupdate (y * x⁻¹) (h.trans_lt (div_pos hr hK₀))
    rw [h, mul_zero, norm_le_zero_iff, ← orderedChart_one B] at hh
    exact (mul_inv_eq_one.mp (B.orderedChart.injective hh)).symm
  have hopen (S : Set N.G) : IsOpen S ↔
      ∀ x ∈ S, ∃ ε > 0, ∀ y, B.chainDistance x y < ε → y ∈ S := by
    constructor
    · intro hS x hx
      let f : (Fin d → ℝ) → N.G := fun z => B.orderedChart.symm z * x
      have hf : Continuous f := (orderedExponential_smooth B.basis).continuous.mul continuous_const
      have hf0 : f 0 = x := by
        have : B.orderedChart.symm 0 = 1 := by rw [← orderedChart_one B, Equiv.symm_apply_apply]
        simp [f, this]
      have hpre : IsOpen (f ⁻¹' S) := hS.preimage hf
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hpre 0 (by simpa [hf0] using hx)
      refine ⟨min (r / K) (δ / K), lt_min (div_pos hr hK₀) (div_pos hδ hK₀), fun y hy => ?_⟩
      rw [hshift] at hy
      have hh := smallDistance B K r hK hr hupdate _ (lt_min_iff.mp hy).1
      have hh' := hh.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hK₀).mp (lt_min_iff.mp hy).2)
      have hs := hsub (show B.orderedChart (y * x⁻¹) ∈ Metric.ball 0 δ by simpa [Metric.mem_ball] using hh')
      simpa [f] using hs
    · intro hS
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      obtain ⟨ε, hε, hsub⟩ := hS x hx
      have hshiftCont : ContinuousAt (B.orderedChart ∘ fun y : N.G => y * x⁻¹) x := by
        have hh : ContinuousAt (fun y : N.G => y * x⁻¹) x :=
          (continuous_id.mul continuous_const).continuousAt
        have hh' : ContinuousAt B.orderedChart ((fun y : N.G => y * x⁻¹) x) := by
          simpa only [mul_inv_cancel] using hcont
        exact ContinuousAt.comp (f := fun y : N.G => y * x⁻¹) hh' hh
      have hh : ∀ᶠ y in nhds x, ‖B.orderedChart (y * x⁻¹)‖ < ε := by
        apply hshiftCont.norm.eventually_lt continuousAt_const
        simpa [orderedChart_one B] using hε
      filter_upwards [hh] with y hy
      apply hsub
      rw [hshift]
      exact (chainDistance_le_stepCost B _ _).trans_lt (by
        simpa only [AdaptedIntegralBasis.stepCost, inv_one, mul_one] using
          (min_le_right ‖B.orderedChart (1 * (y * x⁻¹)⁻¹)‖ ‖B.orderedChart (y * x⁻¹)‖).trans_lt hy)
  exact ⟨MetricSpace.ofDistTopology B.chainDistance (chainDistance_self B)
    (chainDistance_comm B) (chainDistance_triangle B) hopen hsep, rfl, fun _ _ => rfl⟩


private theorem orderedChart_smooth_near_one :
    ∃ U : Set N.G, IsOpen U ∧ (1 : N.G) ∈ U ∧
      ContMDiffOn I 𝓘(ℝ, Fin d → ℝ) ∞ B.orderedChart U := by
  let F : (Fin d → ℝ) → N.G := orderedExponential B.basis
  let E := extChartAt I (1 : N.G)
  have hf := orderedExponential_smooth B.basis
  have hf0 : F 0 = 1 := by
    change B.orderedChart.symm 0 = 1
    rw [← orderedChart_one B, Equiv.symm_apply_apply]
  have he0 : (1 : N.G) ∈ E.source := mem_extChartAt_source _
  have hfe : F 0 ∈ E.source := hf0 ▸ he0
  have he : ContMDiffAt I I ∞ E (F 0) := contMDiffAt_extChartAt' (by simpa only [E, extChartAt_source] using hfe)
  have hsm : ContDiffAt ℝ ∞ (E ∘ F) 0 := (he.comp _ hf.contMDiffAt).contDiffAt
  have hdF : Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℝ) I F 0) := by
    let e : N.Algebra ≃L[ℝ] (Fin d → ℝ) := B.basis.equivFunL
    have h : (fun x => (show N.Model from mfderiv 𝓘(ℝ, Fin d → ℝ) I F 0 x)) =
        (fun x => (show N.Model from e.symm x)) := by
      funext w
      rw [mfderiv_orderedExponential_zero]
      exact (Module.Basis.equivFun_symm_apply B.basis w).symm
    change Function.Bijective (fun x => (show N.Model from mfderiv 𝓘(ℝ, Fin d → ℝ) I F 0 x))
    rw [h]
    exact e.symm.bijective
  let A : (Fin d → ℝ) →L[ℝ] N.Model :=
    (mfderiv I I E (F 0)).comp (mfderiv 𝓘(ℝ, Fin d → ℝ) I F 0)
  have hAb : Function.Bijective A :=
    (isInvertible_mfderiv_extChartAt (x := (1 : N.G)) hfe).bijective.comp hdF
  let D := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hAb.1)
    (LinearMap.range_eq_top.mpr hAb.2)
  have hd : HasFDerivAt (E ∘ F) (D : (Fin d → ℝ) →L[ℝ] N.Model) 0 :=
    ((he.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  let p := hsm.toOpenPartialHomeomorph (E ∘ F) hd (by simp)
  have hp0 : (0 : Fin d → ℝ) ∈ p.source := hsm.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hnear : ∀ᶠ z in nhds (0 : Fin d → ℝ),
      F z ∈ E.source ∧ (fderiv ℝ (E ∘ F) z).IsInvertible := by
    have hc : ContinuousAt F 0 := hf.continuous.continuousAt
    have hFsource : ∀ᶠ z in nhds (0 : Fin d → ℝ), F z ∈ E.source := by
      apply hc
      simpa [hf0, E] using (extChartAt_source_mem_nhds («I» := I) (1 : N.G))
    have hD : (fderiv ℝ (E ∘ F) 0).IsInvertible := hd.fderiv.symm ▸ ⟨D, rfl⟩
    exact hFsource.and ((hsm.continuousAt_fderiv (by simp)).eventually hD.eventually_nhds)
  obtain ⟨V, hV, hVo, hV0⟩ := mem_nhds_iff.mp hnear
  let q := p.restrOpen V hVo
  have hq0 : (0 : Fin d → ℝ) ∈ q.source := ⟨hp0, hV0⟩
  have hqE : E 1 ∈ q.target := by simpa [q, p, hf0] using q.map_source hq0
  let U := E.source ∩ (E ⁻¹' q.target)
  have hU : IsOpen U := by
    have hop : IsOpen E.source := by simpa only [E, extChartAt_source] using (chartAt N.Model (1 : N.G)).open_source
    exact (continuousOn_extChartAt («I» := I) (x := (1 : N.G))).isOpen_inter_preimage hop q.open_target
  refine ⟨U, hU, ⟨he0, hqE⟩, ?_⟩
  have heq (y : N.G) (hy : y ∈ U) : B.orderedChart y = q.symm (E y) := by
    apply B.orderedChart.symm.injective
    rw [B.orderedChart.symm_apply_apply]
    apply E.injOn hy.1 (hV (q.map_target hy.2).2).1
    exact (q.right_inv hy.2).symm
  intro y hy
  have hEy : ContMDiffAt I I ∞ E y := contMDiffAt_extChartAt'
    (by simpa only [E, extChartAt_source] using hy.1)
  let z := q.symm (E y)
  have hz : z ∈ V := (q.map_target hy.2).2
  have hzsrc := (hV hz).1
  have hsm' : ContDiffAt ℝ ∞ (E ∘ F) z := by
    have hE : ContMDiffAt I I ∞ E (F z) := contMDiffAt_extChartAt'
      (by simpa only [E, extChartAt_source] using hzsrc)
    exact (hE.comp _ hf.contMDiffAt).contDiffAt
  obtain ⟨Dz, hDz⟩ := (hV hz).2
  have hdz : HasFDerivAt (E ∘ F) (Dz : (Fin d → ℝ) →L[ℝ] N.Model) z := by
    rw [hDz]
    exact (hsm'.differentiableAt (by simp)).hasFDerivAt
  have hsymm : ContDiffAt ℝ ∞ q.symm (E y) := q.contDiffAt_symm hy.2 hdz hsm'
  exact ((hsymm.contMDiffAt.comp _ hEy).contMDiffWithinAt).congr
    (fun w hw => heq w hw) (heq y hy)

private theorem orderedChart_smooth_at_one :
    ContMDiffAt I 𝓘(ℝ, Fin d → ℝ) ∞ B.orderedChart 1 := by
  obtain ⟨U, hU, h1, hs⟩ := orderedChart_smooth_near_one B
  exact (hs 1 h1).contMDiffAt (hU.mem_nhds h1)

private theorem bounded_local_increment {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : E × E → F} (hf : ContDiffAt ℝ ∞ f (0, 0)) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖f (x, y) - f (0, y)‖ ≤ K * ‖x‖ := by
  let K := ‖fderiv ℝ f (0, 0)‖ + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith [norm_nonneg (fderiv ℝ f (0,0))]
  have hb : ∀ᶠ p in nhds (0, 0), ‖fderiv ℝ f p‖ < K :=
    (hf.continuousAt_fderiv (by simp)).norm.eventually_lt continuousAt_const (by simp [K])
  have hdiff : ∀ᶠ p in nhds (0, 0), DifferentiableAt ℝ f p := by
    obtain ⟨U, hU, h⟩ := hf.contDiffOn (m := 1) (by simp) (by simp)
    obtain ⟨V, hVU, hVo, hV⟩ := mem_nhds_iff.mp hU
    filter_upwards [hVo.mem_nhds hV] with z hz
    exact (h.differentiableOn (by simp) z (hVU hz)).differentiableAt (Filter.mem_of_superset (hVo.mem_nhds hz) hVU)
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and hb)
  refine ⟨K, R / 2, hK, by positivity, fun x y hx hy => ?_⟩
  have he (b : E × E) (hb : b ∈ Metric.ball (0, 0) R) :
      DifferentiableAt ℝ f b ∧ ‖fderiv ℝ f b‖ ≤ K := ⟨(h b hb).1, (h b hb).2.le⟩
  have ht := (convex_ball (0 : E × E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun b hb => (he b hb).1) (fun b hb => (he b hb).2)
    (x := (0, y)) (y := (x, y))
    (by simpa [Metric.mem_ball, Prod.dist_eq, dist_zero_right, hR] using
      (show ‖y‖ < R by linarith))
    (by simpa [Metric.mem_ball, Prod.dist_eq, dist_zero_right] using
      (show max ‖x‖ ‖y‖ < R from max_lt (by linarith) (by linarith)))
  simpa using ht


private theorem orderedChart_increment (B : AdaptedIntegralBasis X d) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ ∀ x y : N.G, ‖B.orderedChart x‖ ≤ r →
      B.stepCost x y ≤ r → ‖B.orderedChart y‖ ≤ ‖B.orderedChart x‖ + K * B.stepCost x y := by
  let E := Fin d → ℝ
  let F : E → N.G := orderedExponential B.basis
  let Fp : E × E → N.G := fun p => F p.1 * F p.2
  let Fm : E × E → N.G := fun p => (F p.1)⁻¹ * F p.2
  have f0 : F 0 = 1 := by
    change B.orderedChart.symm 0 = 1
    rw [← orderedChart_one B, Equiv.symm_apply_apply]
  have hF : ContMDiff 𝓘(ℝ, E) I ∞ F := orderedExponential_smooth B.basis
  have hp₁ : ContMDiff 𝓘(ℝ, E × E) I ∞ (F ∘ Prod.fst) :=
    hF.comp (ContinuousLinearMap.fst ℝ E E).contDiff.contMDiff
  have hp₂ : ContMDiff 𝓘(ℝ, E × E) I ∞ (F ∘ Prod.snd) :=
    hF.comp (ContinuousLinearMap.snd ℝ E E).contDiff.contMDiff
  have hp : ContMDiff 𝓘(ℝ, E × E) I ∞ Fp := hp₁.mul hp₂
  have hm : ContMDiff 𝓘(ℝ, E × E) I ∞ Fm := hp₁.inv.mul hp₂
  have hp0 : Fp (0, 0) = 1 := by simp [Fp, f0]
  have hm0 : Fm (0, 0) = 1 := by simp [Fm, f0]
  have hp' : ContDiffAt ℝ ∞ (B.orderedChart ∘ Fp) (0, 0) :=
    ((hp0.symm ▸ orderedChart_smooth_at_one B : ContMDiffAt I 𝓘(ℝ, E) ∞
      B.orderedChart (Fp (0, 0))).comp _ hp.contMDiffAt).contDiffAt
  have hm' : ContDiffAt ℝ ∞ (B.orderedChart ∘ Fm) (0, 0) :=
    ((hm0.symm ▸ orderedChart_smooth_at_one B : ContMDiffAt I 𝓘(ℝ, E) ∞
      B.orderedChart (Fm (0, 0))).comp _ hm.contMDiffAt).contDiffAt
  obtain ⟨kp, rp, hkp, hrp, hp''⟩ := bounded_local_increment hp'
  obtain ⟨km, rm, hkm, hrm, hm''⟩ := bounded_local_increment hm'
  refine ⟨max kp km, min rp rm, hkp.trans (le_max_left ..), lt_min hrp hrm, ?_⟩
  intro x y hx hxy
  have he (z : N.G) : F (B.orderedChart z) = z := B.orderedChart.symm_apply_apply z
  have hxy' := stepCost_nonneg B x y
  by_cases h : ‖B.orderedChart (y * x⁻¹)‖ ≤ ‖B.orderedChart (x * y⁻¹)‖
  · rw [AdaptedIntegralBasis.stepCost, min_eq_right h] at hxy hxy' ⊢
    have hp₁ := hp'' (B.orderedChart (y * x⁻¹)) (B.orderedChart x)
      (hxy.trans (min_le_left ..)) (hx.trans (min_le_left ..))
    simp only [Function.comp_apply, Fp, he, f0, one_mul, inv_mul_cancel_right] at hp₁
    calc
      ‖B.orderedChart y‖ ≤ ‖B.orderedChart x‖ + ‖B.orderedChart y - B.orderedChart x‖ := norm_le_insert' ..
      _ ≤ ‖B.orderedChart x‖ + max kp km * ‖B.orderedChart (y * x⁻¹)‖ :=
        add_le_add_right (hp₁.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hxy')) _
  · have h' := (le_of_not_ge h)
    rw [AdaptedIntegralBasis.stepCost, min_eq_left h'] at hxy hxy' ⊢
    have hm₁ := hm'' (B.orderedChart (x * y⁻¹)) (B.orderedChart x)
      (hxy.trans (min_le_right ..)) (hx.trans (min_le_right ..))
    simp only [Function.comp_apply, Fm, he, f0, inv_one, one_mul, mul_inv_rev, inv_inv,
      inv_mul_cancel_right, mul_assoc, inv_mul_cancel, mul_one] at hm₁
    calc
      ‖B.orderedChart y‖ ≤ ‖B.orderedChart x‖ + ‖B.orderedChart y - B.orderedChart x‖ := norm_le_insert' ..
      _ ≤ ‖B.orderedChart x‖ + max kp km * ‖B.orderedChart (x * y⁻¹)‖ :=
        add_le_add_right (hm₁.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hxy')) _

theorem groupMetric_conditional : ChainMetricSpec.groupMetricStatement.{u,v} := by
  intro N k d X B
  obtain ⟨K, r, hK, hr, hi⟩ := orderedChart_increment B
  exact ⟨chainDistance_mul_right B, groupMetric_of_local B K r hK hr hi
    (orderedChart_smooth_at_one B).continuousAt⟩

theorem quotientMetric_conditional : ChainMetricSpec.quotientMetricStatement.{u,v} := by
  intro N k d X B
  obtain ⟨_, m, hm, hd⟩ := groupMetric_conditional N k d X B
  exact quotientMetric_of_group B m hm hd


theorem localComparison_conditional : ChainMetricSpec.localComparisonStatement.{u,v} := by
  intro N k d X B x
  obtain ⟨K, r, hK, hr, hi⟩ := orderedChart_increment B
  obtain ⟨V, hV, h1, hv⟩ := orderedChart_smooth_near_one B
  obtain ⟨_, hQ⟩ := quotientMetric_conditional N k d X B
  obtain ⟨δ, hδ, hq⟩ := hQ x
  obtain ⟨_, m, hm, hd⟩ := groupMetric_conditional N k d X B
  let ε := min (r / K) δ
  have hε : 0 < ε := lt_min (div_pos hr (by linarith)) hδ
  let S := {y : N.G | B.chainDistance x y < ε}
  have hS : IsOpen S := by
    rw [← hm]
    letI := m
    have he : S = Metric.ball x ε := by ext y; simp [S, Metric.mem_ball, hd, chainDistance_comm B]
    rw [he]
    exact Metric.isOpen_ball
  let F : N.G → N.G := fun y => y * x⁻¹
  have hF : ContMDiff 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞ F := contMDiff_id.mul contMDiff_const
  let U := (F ⁻¹' V) ∩ S
  have hxS : x ∈ S := by simp [S, chainDistance_self B, hε]
  refine ⟨U, K, (hV.preimage hF.continuous).inter hS,
    ⟨by simpa [F] using h1, hxS⟩, hK, ?_, ?_⟩
  · exact hv.comp hF.contMDiffOn (fun y hy => hy.1)
  · intro y hy
    have hy' : B.chainDistance x y < ε := hy.2
    have hshift : B.chainDistance x y = B.chainDistance 1 (F y) := by
      simpa only [F, mul_inv_cancel] using (chainDistance_mul_right B x y x⁻¹).symm
    have hy₁ : B.chainDistance 1 (F y) < r / K := hshift ▸ (lt_min_iff.mp hy').1
    refine ⟨hshift.symm ▸ smallDistance B K r hK hr hi _ hy₁, ?_,
      hq x y (by simpa [chainDistance_self B] using hδ) (lt_min_iff.mp hy').2⟩
    rw [hshift]
    exact (chainDistance_le_stepCost B 1 (F y)).trans
      ((by simpa only [AdaptedIntegralBasis.stepCost, inv_one, mul_one] using
          min_le_right ‖B.orderedChart (1 * (F y)⁻¹)‖ ‖B.orderedChart (F y)‖ :
        B.stepCost 1 (F y) ≤ ‖B.orderedChart (F y)‖).trans
          (le_mul_of_one_le_left (norm_nonneg _) hK))


private theorem log_bijective_of_chart (h : ∃ g : (Fin d → ℝ) → Fin d → ℝ,
    Function.LeftInverse g (fun x => ChartSpec.logCoords B.basis (orderedExponential B.basis x)) ∧
    Function.RightInverse g (fun x => ChartSpec.logCoords B.basis (orderedExponential B.basis x)) ∧
    Continuous g) : Function.Bijective N.log ∧ Function.Bijective N.exp := by
  obtain ⟨g, hleft, hright, hg⟩ := h
  let b : N.Algebra ≃L[ℝ] (Fin d → ℝ) := B.basis.equivFunL
  let f : N.Algebra → N.G := orderedExponential B.basis ∘ g ∘ b
  have hf : Continuous (show N.Model → N.G from f) :=
    (orderedExponential_smooth B.basis).continuous.comp (hg.comp b.continuous)
  have hf_log (x : N.G) : f (N.log x) = x := by
    have hh := hleft (B.orderedChart x)
    have hx : orderedExponential B.basis (B.orderedChart x) = x := B.orderedChart.symm_apply_apply x
    dsimp only at hh
    rw [hx] at hh
    change orderedExponential B.basis (g (ChartSpec.logCoords B.basis x)) = x
    rw [hh, hx]
  have hlog_f (x : N.Algebra) : N.log (f x) = x := by
    apply b.injective
    exact hright (b x)
  refine ⟨⟨fun {a b} h => by simpa only [hf_log] using congrArg f h, fun x => ⟨f x, hlog_f x⟩⟩, ?_⟩
  have hf_eq : N.exp = f := by
    by_cases hs : Subsingleton N.Algebra
    · funext x
      have h₁ : x = 0 := hs.elim _ _
      have h₂ : N.log 1 = 0 := hs.elim _ _
      rw [h₁, ← h₂, hf_log, h₂, (ExpDerivative.exponential N).1.1]
    · haveI : Nontrivial N.Model := not_subsingleton_iff_nontrivial.mp hs
      let z : N.Model := Classical.arbitrary _
      have he : Set.EqOn (show N.Model → N.G from N.exp) f ({z}ᶜ : Set N.Model) := by
        intro x hx
        by_cases hy : ∃ a : N.Algebra, N.exp a = f x
        · have hh : N.exp (N.log (f x)) = f x := Function.invFun_eq hy
          rwa [hlog_f] at hh
        · have hh : N.log (f x) = z := Function.invFun_neg hy
          exact False.elim (hx (by simpa only [hlog_f] using hh : x = z))
      have he' := he.closure (ExpDerivative.smoothExponential N).continuous hf
      rw [(dense_compl_singleton z).closure_eq] at he'
      exact funext (fun x => he' (mem_univ x))
  rw [hf_eq]
  exact ⟨fun {x y} h => by simpa only [hlog_f] using congrArg N.log h, fun x => ⟨N.log x, hf_log x⟩⟩

private theorem chainDistance_mul_le (x y : N.G) :
    B.chainDistance 1 (x * y) ≤ B.chainDistance 1 x + B.chainDistance 1 y := by
  have h := chainDistance_triangle B 1 y (x * y)
  have h' := chainDistance_mul_right B 1 x y
  rw [one_mul] at h'
  rw [h', add_comm] at h
  exact h

private theorem chainDistance_le_of_step
    {P : NilpotentLieGroup.{u,v}} {l e : ℕ} {Y : FilteredNilmanifold P l}
    (E : AdaptedIntegralBasis Y e) (f : N.G → P.G) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x y, E.chainDistance (f x) (f y) ≤ K * B.stepCost x y) :
    ∀ x y, E.chainDistance (f x) (f y) ≤ K * B.chainDistance x y := by
  have H (vs : List N.G) (x y : N.G) :
      E.chainDistance (f x) (f y) ≤ K * B.chainCost x vs y := by
    induction vs generalizing x with
    | nil => exact h x y
    | cons z vs ih =>
      exact (chainDistance_triangle E ..).trans
        (by simpa only [AdaptedIntegralBasis.chainCost, mul_add] using add_le_add (h x z) (ih z))
  intro x y
  by_contra! contra
  have hpos : 0 < K := by
    by_contra! hn
    have hzero : K = 0 := hK.antisymm' hn
    exact (by simpa [hzero] using h x y : E.chainDistance (f x) (f y) ≤ 0).not_gt
      (by simpa [hzero] using contra)
  have hlt : B.chainDistance x y < E.chainDistance (f x) (f y) / K :=
    (lt_div_iff₀ hpos).mpr (by simpa [mul_comm] using contra)
  change (⨅ vs, B.chainCost x vs y) < _ at hlt
  obtain ⟨vs, hvs⟩ := exists_lt_of_ciInf_lt hlt
  exact ((lt_div_iff₀ hpos).mp hvs).not_ge (by simpa [mul_comm] using H vs x y)

private theorem quotientDistance_le_of_lift
    {P : NilpotentLieGroup.{u,v}} {l e : ℕ} {Y : FilteredNilmanifold P l}
    (E : AdaptedIntegralBasis Y e) (f : N.G → P.G) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ x (a : X.lattice), (QuotientGroup.mk (f (x * a)) : Y.Quotient) =
      QuotientGroup.mk (f x))
    (h : ∀ x y, E.chainDistance (f x) (f y) ≤ K * B.chainDistance x y)
    (x y : N.G) :
    E.quotientDistance (QuotientGroup.mk (f x)) (QuotientGroup.mk (f y)) ≤
      K * B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  by_cases hk : K = 0
  · simpa [hk] using (quotientDistance_le E (f x) (f y)).trans (h x y)
  have hpos := lt_of_le_of_ne hK (Ne.symm hk)
  by_contra! hc
  have hlt := (lt_div_iff₀ hpos).mpr (by simpa [mul_comm] using hc)
  obtain ⟨a, ha⟩ := quotientDistance_approx B x y _ hlt
  have hh := (quotientDistance_le E (f x) (f (y * a))).trans (h x (y * a))
  rw [hf y a] at hh
  exact ((lt_div_iff₀ hpos).mp ha).not_ge (by simpa [mul_comm] using hh)

private theorem chainDistance_hom_of_ordered
    {P : NilpotentLieGroup.{u,v}} {l e : ℕ} {Y : FilteredNilmanifold P l}
    (E : AdaptedIntegralBasis Y e) (f : N.G →* P.G) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ g, E.chainDistance 1 (f g) ≤ K * ‖B.orderedChart g‖) :
    ∀ x y, E.chainDistance (f x) (f y) ≤ K * B.chainDistance x y := by
  apply chainDistance_le_of_step B E f K hK
  intro x y
  have hy : E.chainDistance (f x) (f y) = E.chainDistance 1 (f (y * x⁻¹)) := by
    simpa using (chainDistance_mul_right E (f x) (f y) (f x)⁻¹).symm
  have hx : E.chainDistance (f x) (f y) = E.chainDistance 1 (f (x * y⁻¹)) := by
    simpa only [chainDistance_comm E (f y) (f x)] using
      (show E.chainDistance (f y) (f x) = E.chainDistance 1 (f (x * y⁻¹)) by
        simpa using (chainDistance_mul_right E (f y) (f x) (f y)⁻¹).symm)
  rw [AdaptedIntegralBasis.stepCost, mul_min_of_nonneg _ _ hK]
  exact le_min (hx ▸ h _) (hy ▸ h _)

private theorem chartLog_exponential (h : Function.Injective N.exp) (z : N.Algebra) :
    ChartSpec.logCoords B.basis (N.exp z) = B.basis.equivFunL z := by
  have hz : N.log (N.exp z) = z := Function.leftInverse_invFun h z
  funext j
  exact congrArg (fun a : N.Algebra => B.basis.repr a j) hz

private theorem exists_exp_bijective_of_changes
    (hc : ChartSpec.coordinateChangesStatement.{u,v})
    (s M : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) (hM : 1 ≤ M)
    (hb : ChartSpec.RationalBasis B.basis M) :
    Function.Bijective N.exp := by
  obtain ⟨D, C, hC⟩ := hc s k
  obtain ⟨f, hf, hf', _, ⟨_, _, _, _, he, _⟩, _, _⟩ :=
    hC N d M X.toFilteredLieGroup B.basis hs hM hb (basis_respectsFiltration B)
  refine (log_bijective_of_chart B ⟨f, hf, hf', ?_⟩).2
  apply continuous_pi
  intro i
  simp_rw [he]
  unfold ChartSpec.eval
  simp_rw [MvPolynomial.eval₂_eq]
  fun_prop

private theorem chainDistance_hom_of_radial
    {P : NilpotentLieGroup.{u,v}} {l e : ℕ} {Y : FilteredNilmanifold P l}
    (E : AdaptedIntegralBasis Y e) (f : N.G →* P.G) (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ)
    (h : ∀ i : Fin d, ∀ r : ℝ, |r| ≤ δ →
      E.chainDistance 1 (f (N.exp (r • B.basis i))) ≤ K * |r|) :
    ∀ x y, E.chainDistance (f x) (f y) ≤ ((d : ℝ) * K) * B.chainDistance x y := by
  apply chainDistance_hom_of_ordered B E f _ (mul_nonneg (Nat.cast_nonneg _) hK)
  have hr (i : Fin d) (r : ℝ) :
      E.chainDistance 1 (f (N.exp (r • B.basis i))) ≤ K * |r| := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|r| / δ)
    have hn' : (0 : ℝ) < n := (div_nonneg (abs_nonneg _) hδ.le).trans_lt hn
    have hh : |r / (n : ℝ)| ≤ δ := by
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
      exact (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hn : |r| < δ * n).le
    let g := f (N.exp ((r / (n : ℝ)) • B.basis i))
    have he (m : ℕ) : f (N.exp (((m : ℝ) * (r / (n : ℝ))) • B.basis i)) = g ^ m := by
      induction m with
      | zero => simp [(ExpDerivative.exponential N).1.1]
      | succ m ih =>
        rw [Nat.cast_succ, add_mul, one_mul, (ExpDerivative.oneParameter N (B.basis i)).2,
          map_mul, ih, pow_succ]
    have hpow (m : ℕ) : E.chainDistance 1 (g ^ m) ≤ (m : ℝ) * (K * |r / (n : ℝ)|) := by
      induction m with
      | zero => simp [chainDistance_self]
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
        exact (chainDistance_mul_le E ..).trans (add_le_add ih (h i _ hh))
    have he' := he n
    rw [show (n : ℝ) * (r / (n : ℝ)) = r by field_simp] at he'
    rw [he']
    calc
      _ ≤ (n : ℝ) * (K * |r / (n : ℝ)|) := hpow n
      _ = K * |r| := by rw [abs_div, abs_of_pos hn']; field_simp
  intro g
  let w := B.orderedChart g
  have hprod (is : List (Fin d)) :
      E.chainDistance 1 ((is.map (fun i => f (N.exp (w i • B.basis i)))).prod) ≤
        (is.length : ℝ) * (K * ‖w‖) := by
    induction is with
    | nil => simp [chainDistance_self]
    | cons i is ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (chainDistance_mul_le E ..).trans (add_le_add
        ((hr i _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) hK)) ih)
  have hg : orderedExponential B.basis w = g := B.orderedChart.symm_apply_apply g
  conv_lhs => rw [← hg]
  change E.chainDistance 1 (f ((List.ofFn fun i => N.exp (w i • B.basis i)).prod)) ≤
    (d : ℝ) * K * ‖w‖
  rw [map_list_prod, List.ofFn_eq_map, List.map_map, mul_assoc]
  simpa [Function.comp_def] using hprod (List.finRange d)

private theorem budget_succ_mul (d M C : ℕ) (hM : 1 ≤ M) :
    ((d + 2 : ℕ) : ℝ) * M * ChainMetricSpec.budget d M C ≤
      ChainMetricSpec.budget d M (C + 1) := by
  let b : ℕ := (d + 2) * M
  have hb : 1 ≤ b := by dsimp [b]; nlinarith
  have hpow : (d + 2) ^ (3 * C) < (d + 2) ^ (3 * (C + 1)) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  unfold ChainMetricSpec.budget RationalOpsSpec.iteratedBudget
  rw [← Nat.cast_mul]
  change (b : ℝ) * _ ≤ _
  exact_mod_cast (show b * b ^ ((d + 2) ^ (3 * C)) ≤ b ^ ((d + 2) ^ (3 * (C + 1))) by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) hpow)

private theorem budget_nonneg (d M C : ℕ) : 0 ≤ ChainMetricSpec.budget d M C :=
  Nat.cast_nonneg _

private theorem budget_dim_mono {d e M C : ℕ} (h : d ≤ e) (hM : 1 ≤ M) :
    ChainMetricSpec.budget d M C ≤ ChainMetricSpec.budget e M C := by
  unfold ChainMetricSpec.budget RationalOpsSpec.iteratedBudget
  exact_mod_cast (show ((d + 2) * M) ^ ((d + 2) ^ (3 * C)) ≤
    ((e + 2) * M) ^ ((e + 2) ^ (3 * C)) by
      have hde : d + 2 ≤ e + 2 := by omega
      have he : 0 < (e + 2) * M := Nat.mul_pos (by omega) (by omega)
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right M hde) _).trans
        (Nat.pow_le_pow_right he (Nat.pow_le_pow_left hde _)))

theorem lieMapComparison_conditional (hc : ChartSpec.coordinateChangesStatement.{u,v}) :
    ChainMetricSpec.lieMapComparisonStatement.{u,v} := by
  intro s t k l
  obtain ⟨C, hC⟩ := singleStep_conditional hc t l
  use C + 1
  intro N P d e M X Y B E hs ht hM hB hE f A hA hf hlat
  have hexp := (exists_exp_bijective_of_changes B hc s M hs hM hB).1
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let K := ChainMetricSpec.budget e M C * (M : ℝ)
  have hK : 0 ≤ K := mul_nonneg (budget_nonneg ..) (Nat.cast_nonneg _)
  have hsmall (i : Fin d) (r : ℝ) (hr : |r| ≤ (M : ℝ)⁻¹) :
      E.chainDistance 1 (f (N.exp (r • B.basis i))) ≤ K * |r| := by
    let g := f (N.exp (r • B.basis i))
    have hnorm : ‖ChartSpec.logCoords E.basis g‖ ≤ (M : ℝ) * |r| := by
      rw [hf, chartLog_exponential B hexp, map_smul, map_smul, norm_smul, Real.norm_eq_abs]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ((A.le_opNorm _).trans ?_) (abs_nonneg _)
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hA
      change ‖B.basis.equivFunL (B.basis i)‖ ≤ 1
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)
      change ‖B.basis.repr (B.basis i) j‖ ≤ 1
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split <;> simp
    have hn : ‖ChartSpec.logCoords E.basis g‖ ≤ 1 := hnorm.trans
      ((mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg M)).trans (by
        rw [mul_inv_cancel₀ (by linarith)]))
    exact (chainDistance_le_stepCost E 1 g).trans ((hC P e M Y E ht hM hE g hn).trans
      (by simpa [K, mul_assoc] using (mul_le_mul_of_nonneg_left hnorm (budget_nonneg e M C))))
  have hh := chainDistance_hom_of_radial B E f K (M : ℝ)⁻¹ hK (inv_pos.mpr (by linarith)) hsmall
  have hK' : (d : ℝ) * K ≤ ChainMetricSpec.budget (d + e) M (C + 1) := by
    refine le_trans ?_ (budget_succ_mul (d + e) M C hM)
    dsimp [K]
    rw [mul_comm (ChainMetricSpec.budget e M C), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by push_cast; linarith [show (0 : ℝ) ≤ e from Nat.cast_nonneg e]) (Nat.cast_nonneg M))
      (budget_dim_mono (d := e) (e := d + e) (by omega) hM) (budget_nonneg ..) (by positivity)
  have hgroup (x y : N.G) := (hh x y).trans
    (mul_le_mul_of_nonneg_right hK' (chainDistance_nonneg B x y))
  refine ⟨hgroup, fun x y => quotientDistance_le_of_lift B E f _ (budget_nonneg ..) ?_ hgroup x y⟩
  intro x a
  rw [map_mul]
  exact QuotientGroup.mk_mul_of_mem _ (hlat a.property)

open private curve_unique radial_eq_curve left_translate_hasMFDerivAt from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative

set_option backward.isDefEq.respectTransparency false in
private theorem conjugation_exp (a : N.G) (Z : N.Algebra) :
    a * N.exp Z * a⁻¹ = N.exp (ExpDerivative.adjoint N a Z) := by
  let F := MulAut.conj a
  let γ : ℝ → N.G := fun t => F (N.exp (t • Z))
  let W := ExpDerivative.adjoint N a Z
  have h0 : γ 0 = 1 := by simp [γ, (ExpDerivative.exponential N).1.1]
  have hF : ContMDiff I I ∞ F := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hγ : ContMDiff J I ∞ γ := hF.comp (ExpDerivative.oneParameter N Z).1
  have hderiv : HasMFDerivAt J I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mulInvariantVectorField W (γ 0))) := by
    have hchain := (hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
      (((ExpDerivative.oneParameter N Z).1.mdifferentiableAt (by simp)).hasMFDerivAt (x := 0))
    have hd : (mfderiv I I F (N.exp ((0 : ℝ) • Z))).comp
        (mfderiv J I (fun t : ℝ => N.exp (t • Z)) 0) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField W (γ 0)) := by
      ext1
      change (show N.Model from
        (mfderiv I I F (N.exp ((0 : ℝ) • Z)))
          ((mfderiv J I (fun t : ℝ => N.exp (t • Z)) 0) (1 : ℝ))) =
        (1 : ℝ) • (show N.Model from mulInvariantVectorField W (γ 0))
      have hr := radial_deriv_at_zero N Z
      have hrad := congrArg (fun z : N.Model => (show N.Model from
        mfderiv I I F (N.exp ((0 : ℝ) • Z)) z)) hr
      refine hrad.trans ?_
      change (show N.Model from mfderiv I I F (N.exp ((0 : ℝ) • Z)) Z) = _
      have he : N.exp ((0 : ℝ) • Z) = 1 := by simp [(ExpDerivative.exponential N).1.1]
      have hvl : (show N.Model from mulInvariantVectorField W (γ 0)) = W := by
        change (show N.Model from
          mfderiv I I (fun z : N.G => γ 0 * z) 1 W) = W
        rw [h0]
        have hid : (fun z : N.G => (1 : N.G) * z) = id := by funext z; simp
        rw [hid, mfderiv_id]
        rfl
      rw [one_smul, hvl]
      exact congrArg (fun z : N.G => (show N.Model from mfderiv I I F z Z)) he
    exact hd ▸ hchain
  have hIntegral : IsMIntegralCurve γ (mulInvariantVectorField W) := by
    intro t
    have h := left_translate_hasMFDerivAt N W (γ t) hderiv
    have he : (fun s => γ t * γ s) = γ ∘ (fun s : ℝ => t + s) := by
      funext s
      simp only [Function.comp_apply, γ, (ExpDerivative.oneParameter N Z).2, map_mul]
    rw [he, h0, mul_one] at h
    have ht : HasMFDerivAt J J (fun s : ℝ => s - t) t (show ℝ →L[ℝ] ℝ from 1) := by
      exact (hasFDerivAt_id t |>.sub_const t).hasMFDerivAt
    have hshift : (fun s : ℝ => s - t) t = 0 := sub_self t
    have hh : HasMFDerivAt J I (γ ∘ (fun s : ℝ => t + s)) ((fun s : ℝ => s - t) t)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (show N.Model from mulInvariantVectorField W (γ t))) :=
      hshift.symm ▸ h
    have h' := hh.comp t (f := fun s : ℝ => s - t) ht
    change HasMFDerivAt J I _ t (((1 : ℝ →L[ℝ] ℝ).smulRight
      (show N.Model from mulInvariantVectorField W (γ t))).comp (1 : ℝ →L[ℝ] ℝ)) at h'
    have he' : (γ ∘ (fun s : ℝ => t + s)) ∘ (fun s : ℝ => s - t) = γ := by
      funext s
      congr 1
      dsimp
      ring
    rw [he'] at h'
    convert h' using 1
    exact (ContinuousLinearMap.comp_id _).symm
  have h := (curve_unique N W h0 hIntegral).trans
    (radial_eq_curve N (ExpDerivative.exponential N).1 W).symm
  simpa [γ, F, W] using congrFun h 1

private theorem fromCoords_equivFun (z : N.Algebra) :
    ChartSpec.fromCoords B.basis (B.basis.equivFunL z) = z := by
  exact B.basis.sum_repr z

private theorem equivFun_basis_norm (i : Fin d) : ‖B.basis.equivFunL (B.basis i)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)
  change ‖B.basis.repr (B.basis i) j‖ ≤ 1
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split <;> simp

private theorem exp_neg_eq_inv (Z : N.Algebra) : N.exp (-Z) = (N.exp Z)⁻¹ := by
  have h := (ExpDerivative.oneParameter N Z).2 1 (-1)
  rw [add_neg_cancel, zero_smul, (ExpDerivative.exponential N).1.1, one_smul,
    neg_smul, one_smul] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

private theorem budget_prod_mul_dim (d M C D : ℕ) (hM : 1 ≤ M) :
    (d : ℝ) * (ChainMetricSpec.budget d M C * ChainMetricSpec.budget d M D) ≤
      ChainMetricSpec.budget d M (max C D + 1) := by
  let b : ℕ := (d + 2) * M
  have hb : 0 < b := Nat.mul_pos (by omega) (by omega)
  have hd : d ≤ b := by
    dsimp [b]
    nlinarith
  let E := (d + 2) ^ (3 * max C D)
  have hC : (d + 2) ^ (3 * C) ≤ E :=
    Nat.pow_le_pow_right (by omega) (by have := le_max_left C D; omega)
  have hD : (d + 2) ^ (3 * D) ≤ E :=
    Nat.pow_le_pow_right (by omega) (by have := le_max_right C D; omega)
  have hE : E + E + 1 ≤ (d + 2) ^ (3 * (max C D + 1)) := by
    rw [Nat.mul_add, pow_add]
    change E + E + 1 ≤ E * (d + 2) ^ 3
    have h₁ : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
    have h₂ : 3 ≤ (d + 2) ^ 3 := (by decide : 3 ≤ (2 : ℕ)^3).trans
      (Nat.pow_le_pow_left (by omega) _)
    nlinarith
  unfold ChainMetricSpec.budget RationalOpsSpec.iteratedBudget
  exact_mod_cast (show d * (b ^ ((d + 2) ^ (3 * C)) * b ^ ((d + 2) ^ (3 * D))) ≤
    b ^ ((d + 2) ^ (3 * (max C D + 1))) by
      refine (Nat.mul_le_mul hd (Nat.mul_le_mul (Nat.pow_le_pow_right hb hC)
        (Nat.pow_le_pow_right hb hD))).trans ?_
      rw [← pow_add, ← pow_succ']
      exact Nat.pow_le_pow_right hb hE)

theorem translationComparison_conditional
    (hc : ChartSpec.coordinateChangesStatement.{u,v})
    (ha : ChartSpec.adjointStatement.{u,v}) : ChainMetricSpec.translationComparisonStatement.{u,v} := by
  intro s k
  obtain ⟨C, hC⟩ := singleStep_conditional hc s k
  obtain ⟨_, D, hD⟩ := ha s
  use max C D + 1
  intro N d M X B hs hM hB a haa
  have hexp := exists_exp_bijective_of_changes B hc s M hs hM hB
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let H := ChainMetricSpec.budget d M D
  let K := ChainMetricSpec.budget d M C * H
  let L := ChainMetricSpec.budget d M (max C D + 1)
  have hH : 0 ≤ H := budget_nonneg ..
  have hK : 0 ≤ K := mul_nonneg (budget_nonneg ..) hH
  have hL : 0 ≤ L := budget_nonneg ..
  have habs (b : N.G) (hb : ‖ChartSpec.logCoords B.basis b‖ ≤ (M : ℝ)) (i : Fin d) :
      ‖B.basis.equivFunL (ExpDerivative.adjoint N b (B.basis i))‖ ≤ H := by
    let z : Fin 2 × Fin d → ℝ := fun p =>
      if p.1 = 0 then ChartSpec.logCoords B.basis b p.2 else B.basis.equivFunL (B.basis i) p.2
    have hz : ‖z‖ ≤ (M : ℝ) := by
      refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).mpr (fun p => ?_)
      by_cases hp : p.1 = 0
      · simpa only [z, if_pos hp] using (norm_le_pi_norm (ChartSpec.logCoords B.basis b) p.2).trans hb
      · simpa only [z, if_neg hp] using (norm_le_pi_norm (B.basis.equivFunL (B.basis i)) p.2).trans
          ((equivFun_basis_norm B i).trans hM')
    have hX : (fun j => z (0, j)) = B.basis.equivFunL (N.log b) := by funext j; rfl
    have hY : (fun j => z (1, j)) = B.basis.equivFunL (B.basis i) := by funext j; simp [z]
    obtain ⟨_, _, _, _, _, hbound⟩ := hD N d M B.basis hs hM hB
    have he := (hbound z hz).1
    dsimp only at he
    rw [hX, hY, fromCoords_equivFun B, fromCoords_equivFun B,
      show N.exp (N.log b) = b from Function.rightInverse_invFun hexp.2 b] at he
    exact he
  have hgroup (b : N.G) (hb : ‖ChartSpec.logCoords B.basis b‖ ≤ (M : ℝ)) (x y : N.G) :
      B.chainDistance (b * x) (b * y) ≤ L * B.chainDistance x y := by
    let f := (MulAut.conj b).toMonoidHom
    have hδ : 0 < (H + 1)⁻¹ := inv_pos.mpr (by linarith)
    have hsmall (i : Fin d) (r : ℝ) (hr : |r| ≤ (H + 1)⁻¹) :
        B.chainDistance 1 (f (N.exp (r • B.basis i))) ≤ K * |r| := by
      have he : f (N.exp (r • B.basis i)) =
          N.exp (r • ExpDerivative.adjoint N b (B.basis i)) := by
        change b * N.exp (r • B.basis i) * b⁻¹ = _
        rw [conjugation_exp, map_smul]
      have hnorm : ‖ChartSpec.logCoords B.basis (f (N.exp (r • B.basis i)))‖ ≤ |r| * H := by
        rw [he, chartLog_exponential B hexp.1, map_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (habs b hb i) (abs_nonneg _)
      have h₁ : ‖ChartSpec.logCoords B.basis (f (N.exp (r • B.basis i)))‖ ≤ 1 := hnorm.trans
        ((mul_le_mul_of_nonneg_right hr hH).trans (by
          rw [inv_mul_eq_div, div_le_iff₀ (by linarith)]
          linarith))
      exact (chainDistance_le_stepCost B 1 _).trans ((hC N d M X B hs hM hB _ h₁).trans (by
        dsimp [K]
        rw [mul_assoc, mul_comm H |r|]
        exact mul_le_mul_of_nonneg_left hnorm (budget_nonneg d M C)))
    have hh := chainDistance_hom_of_radial B B f K _ hK hδ hsmall x y
    have he := chainDistance_mul_right B (f x) (f y) b
    change B.chainDistance ((b * x * b⁻¹) * b) ((b * y * b⁻¹) * b) = _ at he
    simp only [inv_mul_cancel_right] at he
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right (budget_prod_mul_dim d M C D hM)
      (chainDistance_nonneg B x y))
  have hainv : ‖ChartSpec.logCoords B.basis a⁻¹‖ ≤ (M : ℝ) := by
    have h := exp_neg_eq_inv (N := N) (N.log a)
    have he : N.exp (N.log a) = a := Function.rightInverse_invFun hexp.2 a
    rw [he] at h
    rwa [← h, chartLog_exponential B hexp.1, map_neg, norm_neg,
      ← chartLog_exponential B hexp.1, he]
  have hquot (b : N.G) (hb : ‖ChartSpec.logCoords B.basis b‖ ≤ (M : ℝ))
      (x y : X.Quotient) : B.quotientDistance (b • x) (b • y) ≤ L * B.quotientDistance x y := by
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction y using QuotientGroup.induction_on with
      | H y =>
        exact quotientDistance_le_of_lift B B (b * ·) L hL
          (fun x γ => by simp only [← mul_assoc, QuotientGroup.mk_mul_of_mem _ γ.property])
          (hgroup b hb) x y
  refine ⟨fun x y => ⟨hgroup a haa x y, ?_⟩, fun x y => ⟨hquot a haa x y, ?_⟩⟩
  · simpa [← mul_assoc] using hgroup a⁻¹ hainv (a * x) (a * y)
  · simpa using hquot a⁻¹ hainv (a • x) (a • y)

open LieAlgebrasAndRepresentations.NilpotentBCH
open scoped BchPolynomialSpec

/-- A homogeneous expansion whose degree (j) coefficients lie in the
(j)-th lower-central term. This condition is stable under the BCH law. -/
private def HasHomogeneousExpansion (f : ℝ → N.Algebra) : Prop :=
  ∃ p : List (ℕ × N.Algebra),
    (∀ a ∈ p, 0 < a.1 ∧ a.2 ∈ N.lowerCentral a.1) ∧
    ∀ t, f t = (p.map fun a => t ^ a.1 • a.2).sum

private theorem expansion_zero : HasHomogeneousExpansion (N := N) (fun _ => 0) :=
  ⟨[], by simp, by simp⟩

private theorem expansion_linear (z : N.Algebra) :
    HasHomogeneousExpansion (fun t : ℝ => t • z) := by
  refine ⟨[(1, z)], ?_, by simp⟩
  simp [NilpotentLieGroup.lowerCentral, LieModule.lowerCentralSeries_zero]

private theorem expansion_add {f g : ℝ → N.Algebra} (hf : HasHomogeneousExpansion f)
    (hg : HasHomogeneousExpansion g) : HasHomogeneousExpansion (fun t => f t + g t) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hf⟩ := hg
  exact ⟨p ++ q, fun a ha => (List.mem_append.mp ha).elim (hp a) (hq a),
    fun t => by simp [he, hf]⟩

private theorem expansion_rat_smul {f : ℝ → N.Algebra} (hf : HasHomogeneousExpansion f) (r : ℚ) :
    HasHomogeneousExpansion (fun t => r • f t) := by
  obtain ⟨p, hp, he⟩ := hf
  have hrat (x : N.Algebra) : r • x = (r : ℝ) • x := rfl
  refine ⟨p.map (fun a => (a.1, (r : ℝ) • a.2)), ?_, ?_⟩
  · rintro _ ha
    obtain ⟨a, haa, rfl⟩ := List.mem_map.mp ha
    exact ⟨(hp a haa).1, (N.lowerCentral a.1).smul_mem (r : ℝ) (hp a haa).2⟩
  · intro t
    change r • f t = _
    rw [he, hrat, List.smul_sum, List.map_map, List.map_map]
    apply congrArg (fun f : ℕ × N.Algebra → N.Algebra => (p.map f).sum)
    funext a
    exact smul_comm (r : ℝ) (t ^ a.1) a.2

private theorem expansion_lie {f g : ℝ → N.Algebra} (hf : HasHomogeneousExpansion f)
    (hg : HasHomogeneousExpansion g) : HasHomogeneousExpansion (fun t => ⁅f t, g t⁆) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hf⟩ := hg
  let atom (a b : ℕ × N.Algebra) := (a.1 + b.1, ⁅a.2, b.2⁆)
  refine ⟨p.flatMap (fun a => q.map (atom a)), ?_, ?_⟩
  · intro c hc
    obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hbb, rfl⟩ := List.mem_map.mp hb
    have h := LieAlgebrasAndRepresentations.lowerCentralSeries_bracket
      (k := ℝ) (L := N.Algebra) a.1 b.1 (hp a ha).1 (hq b hbb).1
    exact ⟨Nat.add_pos_left (hp a ha).1 _, h (LieSubmodule.lie_mem_lie (hp a ha).2 (hq b hbb).2)⟩
  · intro t
    change ⁅f t, g t⁆ = _
    rw [he, hf]
    clear he hf hp hq
    have hsingle (a : ℕ × N.Algebra) :
        ⁅t ^ a.1 • a.2, (q.map fun b => t ^ b.1 • b.2).sum⁆ =
          ((q.map (atom a)).map fun b => t ^ b.1 • b.2).sum := by
      induction q with
      | nil => simp
      | cons b q ih =>
        simp only [List.map_cons, List.sum_cons, lie_add, ih]
        congr 1
        change ⁅t ^ a.1 • a.2, t ^ b.1 • b.2⁆ = t ^ (a.1 + b.1) • ⁅a.2, b.2⁆
        rw [smul_lie, lie_smul, smul_smul, pow_add]
    induction p with
    | nil => simp
    | cons a p ih =>
      simp only [List.map_cons, List.sum_cons, add_lie, List.flatMap_cons, List.map_append,
        List.sum_append, ih, hsingle]

private theorem expansion_bch {f g : ℝ → N.Algebra} (hf : HasHomogeneousExpansion f)
    (hg : HasHomogeneousExpansion g) (s : ℕ) :
    HasHomogeneousExpansion (fun t => BchPolynomialSpec.lawValue s (f t) (g t)) := by
  have hw (w : Word (LieAlgebrasAndRepresentations.FormalBCH.Two ℚ)) :
      HasHomogeneousExpansion (fun t => w.eval (k := ℚ) (inputMap (f t) (g t))) := by
    induction w with
    | letter z =>
      exact expansion_add (expansion_rat_smul hf (z 0)) (expansion_rat_smul hg (z 1))
    | bracket a b ha hb => exact expansion_lie ha hb
  change HasHomogeneousExpansion (fun t =>
    (truncatedPolynomial ℚ s).eval (inputMap (f t) (g t)))
  generalize truncatedPolynomial ℚ s = p
  induction p with
  | nil => exact expansion_zero
  | cons a p ih =>
    exact expansion_add (expansion_rat_smul (hw a.2) a.1) ih

private theorem fromCoords_log (g : N.G) : ChartSpec.fromCoords B.basis (ChartSpec.logCoords B.basis g) =
    N.log g := fromCoords_equivFun B (N.log g)

private theorem log_product_expansion
    (hm : ChartSpec.multiplicationStatement.{u,v})
    (hexp : Function.Bijective N.exp) (s M : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (hM : 1 ≤ M) (hB : ChartSpec.RationalBasis B.basis M) (zs : List N.Algebra) :
    HasHomogeneousExpansion (fun t => N.log ((zs.map (fun z => N.exp (t • z))).prod)) := by
  obtain ⟨_, _, hm⟩ := hm s
  have hmul := (hm N d M B.basis hs hM hB).2
  have h (x y : N.G) : N.log (x * y) = BchPolynomialSpec.lawValue s (N.log x) (N.log y) := by
    let z : Fin 2 × Fin d → ℝ := fun p =>
      if p.1 = 0 then ChartSpec.logCoords B.basis x p.2 else ChartSpec.logCoords B.basis y p.2
    have hx : (fun i => z (0, i)) = ChartSpec.logCoords B.basis x := by funext i; rfl
    have hy : (fun i => z (1, i)) = ChartSpec.logCoords B.basis y := by funext i; simp [z]
    have he := hmul z
    dsimp only at he
    rw [hx, hy, fromCoords_log B, fromCoords_log B,
      show N.exp (N.log x) = x from Function.rightInverse_invFun hexp.2 x,
      show N.exp (N.log y) = y from Function.rightInverse_invFun hexp.2 y] at he
    exact B.basis.equivFun.injective (funext he)
  induction zs with
  | nil =>
    have hz : N.log 1 = 0 := by
      simpa only [(ExpDerivative.exponential N).1.1] using
        (show N.log (N.exp 0) = 0 from Function.leftInverse_invFun hexp.1 (0 : N.Algebra))
    simpa only [List.map_nil, List.prod_nil, hz] using (expansion_zero (N := N))
  | cons z zs ih =>
    have hex (z : N.Algebra) : N.log (N.exp z) = z := Function.leftInverse_invFun hexp.1 z
    simpa only [List.map_cons, List.prod_cons, h, hex] using
      (expansion_bch (expansion_linear z) ih s)

private theorem chain_exponential_factors (x y : N.G) (vs : List N.G) :
    ∃ zs : List N.Algebra, (zs.map N.exp).prod = y * x⁻¹ ∧
      (zs.map (fun z => ‖B.basis.equivFunL z‖)).sum ≤ (d : ℝ) * B.chainCost x vs y := by
  have hforward (g : N.G) :
      ∃ zs : List N.Algebra, (zs.map N.exp).prod = g ∧
        (zs.map (fun z => ‖B.basis.equivFunL z‖)).sum ≤ (d : ℝ) * ‖B.orderedChart g‖ := by
    let w := B.orderedChart g
    refine ⟨List.ofFn (fun i => w i • B.basis i), ?_, ?_⟩
    · simpa only [orderedExponential, List.map_ofFn, Function.comp_def] using
        (show orderedExponential B.basis w = g from B.orderedChart.symm_apply_apply g)
    · rw [List.map_ofFn, List.sum_ofFn]
      simpa using (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin d => ‖w‖)
        (fun i _ => by
          simp only [Function.comp_apply, map_smul, norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_right (abs_nonneg _) (equivFun_basis_norm B i)).trans
            (norm_le_pi_norm w i)))
  have hbackward (g : N.G) :
      ∃ zs : List N.Algebra, (zs.map N.exp).prod = g⁻¹ ∧
        (zs.map (fun z => ‖B.basis.equivFunL z‖)).sum ≤ (d : ℝ) * ‖B.orderedChart g‖ := by
    obtain ⟨zs, hz, hz'⟩ := hforward g
    refine ⟨(zs.map (fun z => -z)).reverse, ?_, ?_⟩
    · rw [List.map_reverse, List.map_map, ← hz, List.prod_inv_reverse, List.map_map]
      simp only [Function.comp_def, exp_neg_eq_inv]
    · simpa only [List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def, map_neg,
        norm_neg] using hz'
  have hstep (x y : N.G) :
      ∃ zs : List N.Algebra, (zs.map N.exp).prod = y * x⁻¹ ∧
        (zs.map (fun z => ‖B.basis.equivFunL z‖)).sum ≤ (d : ℝ) * B.stepCost x y := by
    unfold AdaptedIntegralBasis.stepCost
    rcases le_total ‖B.orderedChart (x * y⁻¹)‖ ‖B.orderedChart (y * x⁻¹)‖ with h | h
    · rw [min_eq_left h]
      simpa only [mul_inv_rev, inv_inv] using hbackward (x * y⁻¹)
    · rw [min_eq_right h]
      exact hforward (y * x⁻¹)
  induction vs generalizing x with
  | nil => exact hstep x y
  | cons z vs ih =>
    obtain ⟨l, hl, hl'⟩ := hstep x z
    obtain ⟨r, hr, hr'⟩ := ih z
    refine ⟨r ++ l, ?_, ?_⟩
    · simp [hl, hr, mul_assoc]
    · simp only [List.map_append, List.sum_append, AdaptedIntegralBasis.chainCost, mul_add]
      linarith

private theorem chartMultiplication_increment
    (hm : ChartSpec.multiplicationStatement.{u,v}) (s : ℕ) :
    ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M k : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d), N.lowerCentral (s + 1) = ⊥ →
      1 ≤ M → ChartSpec.RationalBasis B.basis M → Function.Bijective N.exp →
      ∀ x y : N.G, ‖ChartSpec.logCoords B.basis x‖ ≤ 1 → ‖ChartSpec.logCoords B.basis y‖ ≤ 1 →
      ‖ChartSpec.logCoords B.basis (x * y)‖ ≤
        ‖ChartSpec.logCoords B.basis y‖ + ChainMetricSpec.budget d M C * ‖ChartSpec.logCoords B.basis x‖ := by
  obtain ⟨D, C, hm⟩ := hm s
  refine ⟨C, fun N d M k X B hs hM hB hexp x y hx hy => ?_⟩
  let F : (Fin 2 × Fin d → ℝ) → (Fin d → ℝ) := fun z => ChartSpec.logCoords B.basis
    (N.exp (ChartSpec.fromCoords B.basis (fun i => z (0, i))) *
      N.exp (ChartSpec.fromCoords B.basis (fun i => z (1, i))))
  let pack (a b : Fin d → ℝ) : Fin 2 × Fin d → ℝ :=
    fun p => if p.1 = 0 then a p.2 else b p.2
  let u := pack 0 (ChartSpec.logCoords B.basis y)
  let v := pack (ChartSpec.logCoords B.basis x) (ChartSpec.logCoords B.basis y)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hpack (a b : Fin d → ℝ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      pack a b ∈ Metric.closedBall 0 (M : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).mpr (fun p => ?_)
    by_cases hp : p.1 = 0
    · simpa only [pack, ite_eq_left hp] using ((norm_le_pi_norm a p.2).trans ha).trans hM'
    · simpa only [pack, ite_eq_right hp] using ((norm_le_pi_norm b p.2).trans hb).trans hM'
  have hu : u ∈ Metric.closedBall 0 (M : ℝ) := hpack 0 _ (by simp) hy
  have hv : v ∈ Metric.closedBall 0 (M : ℝ) := hpack _ _ hx hy
  obtain ⟨_, _, _, _, _, hDeriv⟩ := (hm N d M B.basis hs hM hB).1
  have hderiv (w : Fin 2 × Fin d → ℝ) (hw : w ∈ Metric.closedBall 0 (M : ℝ)) :
      DifferentiableAt ℝ F w ∧ ‖fderiv ℝ F w‖ ≤ ChainMetricSpec.budget d M C := by
    obtain ⟨A, hA, hnorm⟩ := (hDeriv w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)).2
    exact ⟨hA.differentiableAt, hA.fderiv.symm ▸ hnorm⟩
  have hp := (convex_closedBall (0 : Fin 2 × Fin d → ℝ) (M : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hderiv w hw).1) (fun w hw => (hderiv w hw).2) hu hv
  have hnorm : ‖v - u‖ ≤ ‖ChartSpec.logCoords B.basis x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun p => ?_)
    by_cases h : p.1 = 0
    · simpa only [v, u, pack, Pi.sub_apply, ite_eq_left h, Pi.zero_apply, sub_zero] using
        norm_le_pi_norm (ChartSpec.logCoords B.basis x) p.2
    · simp [v, u, pack, h]
  have hpack_val (a b : N.G) :
      F (pack (ChartSpec.logCoords B.basis a) (ChartSpec.logCoords B.basis b)) =
        ChartSpec.logCoords B.basis (a * b) := by
    have h₀ : (fun i => pack (ChartSpec.logCoords B.basis a) (ChartSpec.logCoords B.basis b) (0, i)) =
        ChartSpec.logCoords B.basis a := rfl
    have h₁ : (fun i => pack (ChartSpec.logCoords B.basis a) (ChartSpec.logCoords B.basis b) (1, i)) =
        ChartSpec.logCoords B.basis b := by funext i; simp [pack]
    dsimp only [F]
    rw [h₀, h₁, fromCoords_log B, fromCoords_log B]
    have h (g : N.G) : N.exp (N.log g) = g := Function.rightInverse_invFun hexp.2 g
    rw [h, h]
  have hu' : F u = ChartSpec.logCoords B.basis y := by
    have h₀ : ChartSpec.logCoords B.basis 1 = 0 := by
      rw [← (ExpDerivative.exponential N).1.1, chartLog_exponential B hexp.1, map_zero]
    simpa only [h₀, one_mul] using hpack_val 1 y
  rw [show F v = _ from hpack_val x y, hu'] at hp
  exact (norm_le_insert' ..).trans (add_le_add_right
    (hp.trans (mul_le_mul_of_nonneg_left hnorm (budget_nonneg d M C))) _)

private theorem short_products
    (B : AdaptedIntegralBasis X d) (C : ℝ) (hC : 1 ≤ C) (hexp : Function.Bijective N.exp)
    (hinc : ∀ x y : N.G, ‖ChartSpec.logCoords B.basis x‖ ≤ 1 → ‖ChartSpec.logCoords B.basis y‖ ≤ 1 →
      ‖ChartSpec.logCoords B.basis (x * y)‖ ≤
        ‖ChartSpec.logCoords B.basis y‖ + C * ‖ChartSpec.logCoords B.basis x‖)
    (zs : List N.Algebra) (t : ℝ)
    (h : C * (|t| * (zs.map (fun z => ‖B.basis.equivFunL z‖)).sum) ≤ 1) :
    ‖ChartSpec.logCoords B.basis ((zs.map fun z => N.exp (t • z)).prod)‖ ≤
      C * (|t| * (zs.map (fun z => ‖B.basis.equivFunL z‖)).sum) := by
  induction zs with
  | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil, mul_zero,
      ← (ExpDerivative.exponential N).1.1, chartLog_exponential B hexp.1, map_zero, norm_zero, le_refl]
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    let q := (zs.map fun z => N.exp (t • z)).prod
    have hz : ‖ChartSpec.logCoords B.basis (N.exp (t • z))‖ = |t| * ‖B.basis.equivFunL z‖ := by
      rw [chartLog_exponential B hexp.1, map_smul, norm_smul, Real.norm_eq_abs]
    have hh : 0 ≤ (zs.map (fun z => ‖B.basis.equivFunL z‖)).sum :=
      List.sum_nonneg (by simpa using fun a => norm_nonneg (B.basis.equivFunL a))
    have h₁ : ‖ChartSpec.logCoords B.basis (N.exp (t • z))‖ ≤ 1 := by
      rw [hz]
      refine (le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hC).trans ?_
      have hh' : 0 ≤ C * (|t| * _) := mul_nonneg (by linarith) (mul_nonneg (abs_nonneg _) hh)
      linarith [show C * (|t| * ‖B.basis.equivFunL z‖) + C * (|t| * _) ≤ 1 by simpa only [mul_add] using h]
    have h₂ : C * (|t| * (zs.map (fun z => ‖B.basis.equivFunL z‖)).sum) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
        (abs_nonneg _)) (by linarith)).trans h
    have he := hinc (N.exp (t • z)) q h₁ ((ih h₂).trans h₂)
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ← show _ = q from rfl, mul_add]
    change ‖ChartSpec.logCoords B.basis (N.exp (t • z) * q)‖ ≤ _
    rw [hz] at he
    linarith [ih h₂]

private theorem polynomial_of_expansion {f : ℝ → N.Algebra} (hf : HasHomogeneousExpansion f)
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) (a : ℝ) (i : Fin d) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ s ∧ ∀ t, p.eval t = B.basis.equivFunL (f (a * t)) i := by
  obtain ⟨l, hl, hf⟩ := hf
  have hzero (b : ℕ × N.Algebra) (hb : b ∈ l) (h : s < b.1) : b.2 = 0 := by
    have hle : N.lowerCentral b.1 ≤ N.lowerCentral (s + 1) :=
      LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra (by omega)
    have hz := hle (hl b hb).2
    rw [hs] at hz
    exact (LieSubmodule.mem_bot _).mp hz
  let mon (b : ℕ × N.Algebra) : Polynomial ℝ :=
    if b.1 ≤ s then Polynomial.monomial b.1 (a ^ b.1 * B.basis.equivFunL b.2 i) else 0
  have hm (b : ℕ × N.Algebra) : (mon b).natDegree ≤ s := by
    by_cases h : b.1 ≤ s
    · simpa only [mon, ite_eq_left h] using (le_trans (Polynomial.natDegree_monomial_le _) h :
        (Polynomial.monomial b.1 (a ^ b.1 * B.basis.equivFunL b.2 i)).natDegree ≤ s)
    · simp [mon, h]
  have he (t : ℝ) (b : ℕ × N.Algebra) (hb : b ∈ l) :
      (mon b).eval t = B.basis.equivFunL ((a * t) ^ b.1 • b.2) i := by
    by_cases h : b.1 ≤ s
    · simp only [mon, ite_eq_left h, Polynomial.eval_monomial, mul_pow, map_smul,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp [mon, h, hzero b hb (by omega)]
  refine ⟨(l.map mon).sum, ?_, fun t => ?_⟩
  · clear he hzero hf hl
    induction l with
    | nil => simp
    | cons b l ih =>
      simpa only [List.map_cons, List.sum_cons] using (le_trans (Polynomial.natDegree_add_le _ _) (max_le (hm b) ih))
  · rw [hf]
    clear hf hzero hl
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, map_add, Pi.add_apply,
        he t b (List.mem_cons_self ..), ih (fun t c hc => he t c (List.mem_cons_of_mem _ hc))]

private theorem polynomial_growth (s : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ (p : Polynomial ℝ) (H T : ℝ),
      p.natDegree ≤ s → 0 ≤ H → 0 ≤ T →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p.eval t‖ ≤ H) →
      ‖p.eval T‖ ≤ (A : ℝ) * H * (1 + T) ^ s := by
  classical
  let nodes := Finset.range (s + 1)
  let v (i : ℕ) : ℝ := (i : ℝ) / ((s : ℝ) + 1)
  let den (i : ℕ) := ∏ j ∈ nodes.erase i, (v i - v j)
  let A₀ : ℝ := ∑ i ∈ nodes, ‖(den i)⁻¹‖ * ∏ j ∈ nodes.erase i, (1 + ‖v j‖)
  obtain ⟨A, hA⟩ := exists_nat_gt (max A₀ 1)
  refine ⟨A, by exact_mod_cast (lt_of_le_of_lt (le_max_right A₀ 1) hA).le,
    fun p H T hp hH hT h => ?_⟩
  have hvs : Set.InjOn v nodes := by
    intro i hi j hj hij
    dsimp [v] at hij
    exact_mod_cast (div_left_inj' (by positivity : (s : ℝ) + 1 ≠ 0)).mp hij
  have hdegree : p.degree < nodes.card := by
    have h₁ : (p.natDegree : WithBot ℕ) < (nodes.card : ℕ) := by
      norm_cast
      simpa [nodes] using Nat.lt_succ_of_le hp
    exact p.degree_le_natDegree.trans_lt h₁
  conv_lhs => rw [Lagrange.eq_interpolate hvs hdegree]
  rw [Lagrange.interpolate_eq_sum]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]
  have hnode (i : ℕ) (hi : i ∈ nodes) : v i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp [v]; positivity, ?_⟩
    change (i : ℝ) / ((s : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hi))
  have hterm (j : ℕ) : ‖T - v j‖ ≤ (1 + ‖v j‖) * (1 + T) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg hT]
    nlinarith [mul_nonneg (norm_nonneg (v j)) hT]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ nodes, (‖(den i)⁻¹‖ * ∏ j ∈ nodes.erase i, (1 + ‖v j‖)) * (H * (1 + T)^s) := by
      apply Finset.sum_le_sum
      intro i hi
      have he : (nodes.erase i).card = s := by rw [Finset.card_erase_of_mem hi]; simp [nodes]
      have hprod : (∏ j ∈ nodes.erase i, ‖T - v j‖) ≤
          (∏ j ∈ nodes.erase i, (1 + ‖v j‖)) * (1 + T)^s := by
        rw [← he, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hterm j)
      rw [norm_mul, div_eq_mul_inv, norm_mul, norm_prod]
      calc
        _ ≤ (H * ‖(den i)⁻¹‖) * ((∏ j ∈ nodes.erase i, (1 + ‖v j‖)) * (1 + T)^s) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (h (v i) (hnode i hi)) (norm_nonneg _))
            hprod (by positivity) (by positivity)
        _ = _ := by ring
    _ = A₀ * (H * (1 + T)^s) := by rw [Finset.sum_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans hA.le) (by positivity)

private theorem budget_one_le (d M C : ℕ) (hM : 1 ≤ M) : 1 ≤ ChainMetricSpec.budget d M C := by
  unfold ChainMetricSpec.budget RationalOpsSpec.iteratedBudget
  exact_mod_cast (Nat.one_le_pow ((d + 2) ^ (3 * C)) ((d + 2) * M)
    (Nat.mul_pos (by omega) (by omega)))

private theorem budget_absorb_power (d M C n b : ℕ) (hM : 1 ≤ M) :
    (n : ℝ) * (((d + 2 : ℕ) : ℝ) * ChainMetricSpec.budget d M C)^b ≤
      ChainMetricSpec.budget d M (C + n + 2*b) := by
  let a := (d + 2) * M
  let E := (d + 2) ^ (3*C)
  have ha : 2 ≤ a := by dsimp [a]; nlinarith
  have hd : d + 2 ≤ a := by dsimp [a]; nlinarith
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
  have hN (j : ℕ) : j ≤ 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; linarith [Nat.one_le_two_pow (n := j)]
  have he : n + (E + 1)*b ≤ (d + 2) ^ (3*(C + n + 2*b)) := by
    rw [show 3*(C+n+2*b) = 3*C + 3*(n+2*b) by omega, pow_add]
    have h₁ : n + 2*b ≤ (d + 2) ^ (3*(n+2*b)) :=
      (hN _).trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    change n + (E + 1)*b ≤ E * _
    exact (by nlinarith : n + (E + 1)*b ≤ E * (n + 2*b)).trans (Nat.mul_le_mul_left E h₁)
  unfold ChainMetricSpec.budget RationalOpsSpec.iteratedBudget
  exact_mod_cast (show n * ((d + 2) * a ^ E)^b ≤ a ^ ((d + 2) ^ (3*(C+n+2*b))) by
    calc
      _ ≤ a^n * (a * a^E)^b := Nat.mul_le_mul ((hN _).trans (Nat.pow_le_pow_left ha _))
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hd) _)
      _ = a ^ (n + (E + 1)*b) := by rw [pow_add, pow_mul, pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right (by omega) he)

theorem endpoint_conditional (hc : ChartSpec.coordinateChangesStatement.{u,v})
    (hm : ChartSpec.multiplicationStatement.{u,v}) : ChainMetricSpec.endpointStatement.{u,v} := by
  intro s k
  obtain ⟨C, hC⟩ := chartMultiplication_increment hm s
  obtain ⟨A, hA, hPoly⟩ := polynomial_growth s
  refine ⟨s, C + A + 2*(s+1), ?_⟩
  intro N d M X B hs hM hB g vs r hr
  have hexp := exists_exp_bijective_of_changes B hc s M hs hM hB
  have hr₀ := (chainCost_nonneg B 1 g vs).trans hr
  obtain ⟨zs, hzs, hcost⟩ := chain_exponential_factors B 1 g vs
  let H := ChainMetricSpec.budget d M C
  let L := H * (d : ℝ)
  have hH : 1 ≤ H := budget_one_le d M C hM
  have hL : 0 ≤ L := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  let η := (1 + L * r)⁻¹
  have hη : 0 < η := inv_pos.mpr (by positivity)
  have hη₁ : η ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [mul_nonneg hL hr₀])
  have hηL : η * (L * r) ≤ 1 := by
    change (1 + L * r)⁻¹ * (L * r) ≤ 1
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hShort (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖ChartSpec.logCoords B.basis ((zs.map fun z => N.exp ((η * t) • z)).prod)‖ ≤ η * (L * r) := by
    have hcost' := hcost.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg d))
    have he : H * (|η*t| * (zs.map (fun z => ‖B.basis.equivFunL z‖)).sum) ≤ η * (L * r) := by
      change _ ≤ η * ((H * d) * r)
      rw [abs_of_nonneg (mul_nonneg hη.le ht.1)]
      have hh := mul_le_mul (mul_le_of_le_one_right hη.le ht.2) hcost'
        (List.sum_nonneg (by simpa using fun a => norm_nonneg (B.basis.equivFunL a))) hη.le
      convert mul_le_mul_of_nonneg_left hh (show 0 ≤ H by linarith) using 1 <;> ring
    exact (short_products B H hH hexp (hC N d M k X B hs hM hB hexp) zs (η*t) (he.trans hηL)).trans he
  have hExpansion := log_product_expansion B hm hexp s M hs hM hB zs
  have hBound : ‖ChartSpec.logCoords B.basis g‖ ≤ (A : ℝ) * (η * (L*r)) * (1 + η⁻¹)^s := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
    obtain ⟨p, hp, he⟩ := polynomial_of_expansion B hExpansion s hs η i
    have hh := hPoly p (η * (L*r)) η⁻¹ hp (by positivity) (by positivity)
      (fun t ht => by rw [he]; exact (norm_le_pi_norm _ i).trans (hShort t ht))
    rw [he, mul_inv_cancel₀ hη.ne'] at hh
    simp only [one_smul] at hh
    simpa only [ChartSpec.logCoords, hzs, inv_one, mul_one, Module.Basis.equivFunL_apply] using hh
  let B₀ := ((d + 2 : ℕ) : ℝ) * H
  have hB₀ : 1 ≤ B₀ := by dsimp [B₀]; push_cast; nlinarith [show (0:ℝ) ≤ d from Nat.cast_nonneg d]
  have hLB : L ≤ B₀ := by dsimp [L, B₀]; push_cast; linarith
  have hbox : 1 + η⁻¹ ≤ B₀ * (1 + r) := by
    change 1 + ((1 + L * r)⁻¹)⁻¹ ≤ _
    rw [inv_inv]
    have hh : 2 + L ≤ B₀ := by dsimp [B₀, L]; push_cast; linarith
    nlinarith [mul_le_mul_of_nonneg_right hLB hr₀]
  have hpow : (1 + η⁻¹)^s ≤ (B₀ * (1+r))^s :=
    pow_le_pow_left₀ (by positivity) hbox _
  have hηr : η * (L*r) ≤ B₀ * r :=
    (mul_le_of_le_one_left (mul_nonneg hL hr₀) hη₁).trans (mul_le_mul_of_nonneg_right hLB hr₀)
  calc
    _ ≤ (A : ℝ) * (η * (L*r)) * (1 + η⁻¹)^s := hBound
    _ ≤ (A : ℝ) * (B₀*r) * (B₀ * (1+r))^s :=
      mul_le_mul (mul_le_mul_of_nonneg_left hηr (Nat.cast_nonneg A)) hpow (by positivity)
        (mul_nonneg (Nat.cast_nonneg A) (mul_nonneg (by linarith) hr₀))
    _ = ((A : ℝ) * B₀^(s+1)) * r * (1+r)^s := by rw [mul_pow, pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (budget_absorb_power d M C A (s+1) hM) hr₀) (by positivity)

private theorem quotient_isLocalHomeomorph (B : AdaptedIntegralBasis X d) :
    IsLocalHomeomorph (QuotientGroup.mk : N.G → X.Quotient) := by
  obtain ⟨_, m, hm, hd⟩ := groupMetric_conditional N k d X B
  obtain ⟨_, hl⟩ := quotientMetric_conditional N k d X B
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨r, hr, hlocal⟩ := hl x
  let U : Set N.G := {y | B.chainDistance x y < r}
  have hx : x ∈ U := by simpa [U, chainDistance_self] using hr
  have hU : IsOpen U := by
    rw [← hm]
    letI := m
    have he : U = Metric.ball x r := by
      ext y
      simp [U, Metric.mem_ball, hd, chainDistance_comm B]
    rw [he]
    exact Metric.isOpen_ball
  refine ⟨U, hU.mem_nhds hx, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (QuotientGroup.continuous_mk.comp continuous_subtype_val) ?_ ?_⟩
  · intro y z he
    apply Subtype.ext
    have hh := hlocal y z y.property z.property
    change QuotientGroup.mk (y : N.G) = (QuotientGroup.mk (z : N.G) : X.Quotient) at he
    rw [he, quotientDistance_self] at hh
    letI := m
    exact dist_eq_zero.mp (by simpa only [hd] using hh.symm)
  · exact (show IsOpenMap (QuotientGroup.mk : N.G → X.Quotient) from
      QuotientGroup.isOpenMap_coe).comp hU.isOpenEmbedding_subtypeVal.isOpenMap

/-- Continuous lifts with the same coset differ locally by a fixed right translation. -/
private theorem eventually_right_translate_of_lifts {S : Type*} [TopologicalSpace S]
    {f g : S → N.G} {U : Set S} {x : S} (hx : x ∈ U)
    (hf : ContinuousWithinAt f U x) (hg : ContinuousWithinAt g U x)
    (h : Set.EqOn (QuotientGroup.mk ∘ f : S → X.Quotient) (QuotientGroup.mk ∘ g) U) :
    ∀ᶠ y in nhdsWithin x U, g y = f y * (f x)⁻¹ * g x := by
  letI : DiscreteTopology X.lattice := X.isLattice.1
  let q : S → N.G := fun y => (f y)⁻¹ * g y
  have hq (y : S) (hy : y ∈ U) : q y ∈ X.lattice := QuotientGroup.eq.mp (h hy)
  have hsingleton : IsOpen ({⟨q x, hq x hx⟩} : Set X.lattice) := isOpen_discrete _
  obtain ⟨V, hV, hpre⟩ := isOpen_induced_iff.mp hsingleton
  have hxV : q x ∈ V := by
    change (⟨q x, hq x hx⟩ : X.lattice) ∈ Subtype.val ⁻¹' V
    rw [hpre]
    simp
  have hev : ∀ᶠ y in nhdsWithin x U, q y ∈ V :=
    (hf.inv.mul hg) (hV.mem_nhds hxV)
  filter_upwards [hev, self_mem_nhdsWithin] with y hy hyU
  have hy' : (⟨q y, hq y hyU⟩ : X.lattice) ∈ Subtype.val ⁻¹' V := hy
  rw [hpre, Set.mem_singleton_iff] at hy'
  have he := congrArg Subtype.val hy'
  change (f y)⁻¹ * g y = (f x)⁻¹ * g x at he
  rw [mul_assoc, ← he, mul_inv_cancel_left]

private theorem quotient_chart_transition
    (p : IsLocalHomeomorph (QuotientGroup.mk : N.G → X.Quotient))
    (a a' b b' : N.G) :
    let e := (p.localInverseAt a).trans (chartAt N.Model a')
    let e' := (p.localInverseAt b).trans (chartAt N.Model b')
    ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
  dsimp only
  let l := p.localInverseAt a
  let l' := p.localInverseAt b
  let c := chartAt N.Model a'
  let c' := chartAt N.Model b'
  let e := l.trans c
  let e' := l'.trans c'
  let S := (e.symm.trans e').source
  change ContDiffOn ℝ ∞ (e.symm.trans e') S
  intro x hx
  let f := (c.symm : N.Model → N.G)
  let g := l' ∘ (QuotientGroup.mk : N.G → X.Quotient) ∘ f
  have hx' (x : N.Model) (hx : x ∈ S) :
      x ∈ c.target ∧ QuotientGroup.mk (f x) ∈ l'.source ∧ g x ∈ c'.source := by
    have hq : e.symm x = QuotientGroup.mk (f x) := by
      change l.symm (c.symm x) = _
      rw [p.localInverseAt_symm a]
    have h₁ : x ∈ e.symm.source := hx.1
    have h₂ : e.symm x ∈ e'.source := hx.2
    rw [hq] at h₂
    exact ⟨h₁.1, h₂.1, h₂.2⟩
  have hc : ContMDiffOn 𝓘(ℝ, N.Model) I ∞ f c.target := contMDiffOn_chart_symm
  have hf : ContMDiffAt 𝓘(ℝ, N.Model) I ∞ f x :=
    hc.contMDiffAt (c.open_target.mem_nhds (hx' x hx).1)
  have hqcont : Continuous (QuotientGroup.mk : N.G → X.Quotient) :=
    QuotientGroup.continuous_mk
  have hqf : ContinuousAt ((QuotientGroup.mk : N.G → X.Quotient) ∘ f) x :=
    hqcont.continuousAt.comp (f := f) hf.continuousAt
  have hg : ContinuousAt g x :=
    (l'.continuousAt (hx' x hx).2.1).comp (f := (QuotientGroup.mk : N.G → X.Quotient) ∘ f) hqf
  have heq : Set.EqOn (QuotientGroup.mk ∘ f : N.Model → X.Quotient)
      (QuotientGroup.mk ∘ g) S := by
    intro y hy
    exact (p.apply_localInverseAt_of_mem (hx := (hx' y hy).2.1)).symm
  have htrans := eventually_right_translate_of_lifts hx hf.continuousAt.continuousWithinAt
    hg.continuousWithinAt heq
  let z := (f x)⁻¹ * g x
  have hhit : f x * z = g x := by simp [z]
  have hsm : ContMDiffAt 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) ∞
      (fun y => c' (f y * z)) x := by
    have hc' : ContMDiffOn I 𝓘(ℝ, N.Model) ∞ c' c'.source := contMDiffOn_chart
    have ht : ContMDiffAt I 𝓘(ℝ, N.Model) ∞ c' (f x * z) :=
      hc'.contMDiffAt
        (c'.open_source.mem_nhds (by rw [hhit]; exact (hx' x hx).2.2))
    exact ht.comp x (hf.mul contMDiffAt_const)
  refine hsm.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [htrans] with y hy
    change c' (l' (l.symm (c.symm y))) = c' (f y * z)
    rw [p.localInverseAt_symm a]
    change c' (g y) = _
    rw [hy, mul_assoc]
  · change c' (l' (l.symm (c.symm x))) = c' (f x * z)
    rw [p.localInverseAt_symm a, hhit]
    rfl

private theorem quotient_smooth_atlas (B : AdaptedIntegralBasis X d) :
    let p := quotient_isLocalHomeomorph B
    let c : ChartedSpace N.Model X.Quotient := p.chartedSpace QuotientGroup.mk_surjective
    letI := c
    IsManifold I ∞ X.Quotient := by
  dsimp only
  let p := quotient_isLocalHomeomorph B
  let c : ChartedSpace N.Model X.Quotient := p.chartedSpace QuotientGroup.mk_surjective
  letI := c
  apply isManifold_of_contDiffOn
  intro e e' he he'
  rcases he with ⟨a, rfl⟩
  rcases he' with ⟨b, rfl⟩
  let a' := QuotientGroup.mk_surjective.hasRightInverse.choose a
  let b' := QuotientGroup.mk_surjective.hasRightInverse.choose b
  have h := quotient_chart_transition p a' a' b' b'
  simpa only [mfld_simps, Set.inter_univ] using h

private theorem quotient_projection_localDiffeomorph (B : AdaptedIntegralBasis X d) :
    let p := quotient_isLocalHomeomorph B
    let c : ChartedSpace N.Model X.Quotient := p.chartedSpace QuotientGroup.mk_surjective
    letI := c
    IsLocalDiffeomorph I I ∞ (QuotientGroup.mk : N.G → X.Quotient) := by
  dsimp only
  let p := quotient_isLocalHomeomorph B
  let c : ChartedSpace N.Model X.Quotient := p.chartedSpace QuotientGroup.mk_surjective
  letI := c
  letI : IsManifold I ∞ X.Quotient := quotient_smooth_atlas B
  have hchart (a b : N.G) : (p.localInverseAt a).trans (chartAt N.Model b) ∈
      IsManifold.maximalAtlas I ∞ X.Quotient := by
    rw [IsManifold.mem_maximalAtlas_iff, _root_.mem_maximalAtlas_iff]
    intro e he
    rcases he with ⟨q, rfl⟩
    let q' := QuotientGroup.mk_surjective.hasRightInverse.choose q
    constructor
    · have h := quotient_chart_transition p a b q' q'
      constructor
      · simpa only [contDiffPregroupoid, mfld_simps, Set.inter_univ] using h
      · have h' := quotient_chart_transition p q' q' a b
        simpa only [contDiffPregroupoid, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm, mfld_simps, Set.inter_univ] using h'
    · have h := quotient_chart_transition p q' q' a b
      constructor
      · simpa only [contDiffPregroupoid, mfld_simps, Set.inter_univ] using h
      · have h' := quotient_chart_transition p a b q' q'
        simpa only [contDiffPregroupoid, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm, mfld_simps, Set.inter_univ] using h'
  intro a
  let l := p.localInverseAt a
  have hf : ContMDiffOn I I ∞ l.symm l.target := by
    intro b hb
    let e := chartAt N.Model b
    let Φ := l.trans e
    have hb' : b ∈ e.source := mem_chart_source N.Model b
    have hbΦ : e b ∈ Φ.target := ⟨e.map_source hb', by
      change e.symm (e b) ∈ l.target
      rwa [e.left_inv hb']⟩
    have he : ContMDiffAt I I ∞ e b := contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) hb'
    have hΦ : ContMDiffAt I I ∞ Φ.symm (e b) :=
      contMDiffAt_symm_of_mem_maximalAtlas (hchart a b) hbΦ
    have hcomp := hΦ.comp b he
    refine hcomp.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hb')] with y hy
      change l.symm y = l.symm (e.symm (e y))
      rw [e.left_inv hy]
    · change l.symm b = l.symm (e.symm (e b))
      rw [e.left_inv hb']
  have hg : ContMDiffOn I I ∞ l l.source := by
    intro q hq
    let b := l q
    let e := chartAt N.Model b
    let Φ := l.trans e
    have hb' : b ∈ e.source := mem_chart_source N.Model b
    have hqΦ : q ∈ Φ.source := ⟨hq, hb'⟩
    have he : ContMDiffAt I I ∞ e.symm (e b) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) (e.map_source hb')
    have hΦ : ContMDiffAt I I ∞ Φ q := contMDiffAt_of_mem_maximalAtlas (hchart a b) hqΦ
    have hcomp := he.comp q hΦ
    refine hcomp.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Φ.open_source.mem_nhds hqΦ)] with y hy
      change l y = e.symm (e (l y))
      have hy' : l y ∈ e.source := hy.2
      exact (e.left_inv hy').symm
    · change l q = e.symm (e (l q))
      rw [e.left_inv hb']
  let Ψ : PartialDiffeomorph I I N.G X.Quotient ∞ :=
    ⟨l.symm.toPartialEquiv, l.open_target, l.open_source, hf, hg⟩
  exact ⟨Ψ, p.self_mem_localInverseAt_target, fun x _ => congrFun (p.localInverseAt_symm a).symm x⟩

open Bundle

private def pullbackInner {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (A.precomp ℝ).comp ((innerSL ℝ).comp A)

private theorem pullbackInner_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (v w : E) :
    pullbackInner A v w = ⟪A v, A w⟫_ℝ := rfl

private def pullbackMetricAt {M : Type v} [TopologicalSpace M] [ChartedSpace N.Model M]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : M → F) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (show N.Model →L[ℝ] N.Model →L[ℝ] ℝ from
    pullbackInner (show N.Model →L[ℝ] F from mfderiv I 𝓘(ℝ, F) f x))

open scoped InnerProductSpace in
set_option maxHeartbeats 600000 in
private theorem smooth_pullbackInner {M : Type v} [TopologicalSpace M] [ChartedSpace N.Model M]
    [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    ContMDiff I ((I).prod 𝓘(ℝ, N.Model →L[ℝ] N.Model →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (N.Model →L[ℝ] N.Model →L[ℝ] ℝ)
        (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        (pullbackMetricAt (N := N) f x)) := by
  intro x
  rw [contMDiffAt_section]
  let A := inTangentCoordinates I 𝓘(ℝ, F) id f (mfderiv I 𝓘(ℝ, F) f) x
  have hA : ContMDiffAt I 𝓘(ℝ, N.Model →L[ℝ] F) ∞ A x :=
    hf.contMDiffAt.mfderiv_const (by simp)
  let L : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  have hi : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞
      (fun _ : M => L) x := contMDiffAt_const
  have he : ContMDiffAt I 𝓘(ℝ, N.Model →L[ℝ] N.Model →L[ℝ] ℝ) ∞
      (fun y => pullbackInner (A y)) x := hA.clm_precomp.clm_comp (hi.clm_comp hA)
  apply he.congr_of_eventuallyEq
  filter_upwards [(trivializationAt N.Model (fun y : M => TangentSpace I y) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt N.Model (fun y : M => TangentSpace I y) x)] with y hy
  ext v w
  rw [hom_trivializationAt_apply]
  change ContinuousLinearMap.inCoordinates N.Model (TangentSpace I) (N.Model →L[ℝ] ℝ)
    (fun q : M => TangentSpace I q →L[ℝ] Bundle.Trivial M ℝ q)
    x y x y (pullbackMetricAt (N := N) f y) v w =
    pullbackInner (A y) v w
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  let e := trivializationAt N.Model (fun y : M => TangentSpace I y) x
  let Jf : N.Model →L[ℝ] F := mfderiv I 𝓘(ℝ, F) f y
  have htriv : (trivializationAt F (fun z : F => TangentSpace 𝓘(ℝ, F) z) (f x)).continuousLinearMapAt ℝ (f y) =
      ContinuousLinearMap.id ℝ F := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (by simp)]
    exact tangentBundleCore_coordChange_model_space ..
  have hAy (v : N.Model) : A y v = Jf (e.symm y v) := by
    have hh := congrArg (fun A : F →L[ℝ] F => A (Jf (e.symmL ℝ y v))) htriv
    have hh' : (show N.Model from e.symmL ℝ y v) = e.symm y v :=
      Trivialization.symmL_apply e hy v
    exact hh.trans (congrArg (fun w : N.Model => Jf w) hh')
  change (trivializationAt ℝ (Bundle.Trivial M ℝ) x).linearMapAt ℝ y
      (pullbackInner Jf (e.symm y v) (e.symm y w)) = pullbackInner (A y) v w
  calc
    _ = pullbackInner Jf (e.symm y v) (e.symm y w) := by simp
    _ = _ := by simp only [pullbackInner_apply, hAy]

set_option maxHeartbeats 600000 in
private def immersionMetric {M : Type v} [TopologicalSpace M] [ChartedSpace N.Model M]
    [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) f x)) :
    ContMDiffRiemannianMetric I ∞ N.Model (fun x : M => TangentSpace I x) where
  inner := pullbackMetricAt (N := N) f
  symm x v w := by
    let A : N.Model →L[ℝ] F := mfderiv I 𝓘(ℝ, F) f x
    change pullbackInner A v w = pullbackInner A w v
    rw [pullbackInner_apply, pullbackInner_apply, real_inner_comm]
  pos x v hv := by
    let A : N.Model →L[ℝ] F := mfderiv I 𝓘(ℝ, F) f x
    change 0 < pullbackInner A v v
    rw [pullbackInner_apply, real_inner_self_pos]
    exact fun hn => hv (himm x (hn.trans (map_zero _).symm))
  isVonNBounded x := by
    let A : N.Model →L[ℝ] F := mfderiv I 𝓘(ℝ, F) f x
    change Bornology.IsVonNBounded ℝ {v : N.Model | pullbackInner A v v < 1}
    obtain ⟨C, _, hC⟩ := A.toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.mpr (himm x))
    apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
    refine ⟨C, fun v hv => ?_⟩
    change pullbackInner A v v < 1 at hv
    rw [pullbackInner_apply, real_inner_self_eq_norm_sq] at hv
    have h₁ : ‖A v‖ ≤ 1 := by nlinarith [norm_nonneg (A v)]
    exact (hC.le_mul_norm (map_zero A) v).trans (mul_le_of_le_one_right C.coe_nonneg h₁)
  contMDiff := smooth_pullbackInner f hf

open scoped ENNReal NNReal
open MeasureTheory

private theorem immersionMetric_enorm {M : Type v} [TopologicalSpace M] [ChartedSpace N.Model M]
    [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) f x))
    (x : M) (w : TangentSpace I x) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨(immersionMetric f hf himm).toRiemannianMetric⟩
    ‖w‖ₑ = ‖(show F from mfderiv I 𝓘(ℝ, F) f x w)‖ₑ := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨(immersionMetric f hf himm).toRiemannianMetric⟩
  let Df : N.Model →L[ℝ] F := mfderiv I 𝓘(ℝ, F) f x
  have h : ‖w‖ = ‖Df w‖ := by
    rw [norm_eq_sqrt_real_inner w, norm_eq_sqrt_real_inner (Df w)]
    congr 1
  change ‖w‖ₑ = ‖Df w‖ₑ
  simpa only [← ofReal_norm] using congrArg ENNReal.ofReal h

private theorem immersion_edist_le {M : Type v} [TopologicalSpace M] [ChartedSpace N.Model M]
    [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) f x)) (x y : M) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨(immersionMetric f hf himm).toRiemannianMetric⟩
    edist (f x) (f y) ≤ riemannianEDist I x y := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨(immersionMetric f hf himm).toRiemannianMetric⟩
  rw [riemannianEDist]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  let γ' := γ.map hf.continuous
  have hγ' : ContMDiff (𝓡∂ 1) 𝓘(ℝ, F) 1 γ' :=
    (hf.of_le (by simp)).comp hγ
  have hdist : edist (f x) (f y) = riemannianEDist 𝓘(ℝ, F) (f x) (f y) :=
    IsRiemannianManifold.out (f x) (f y)
  have hlen : riemannianEDist 𝓘(ℝ, F) (f x) (f y) ≤
      ∫⁻ t : unitInterval, ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, F) γ' t 1‖ₑ := by
    rw [riemannianEDist]
    exact iInf_le_of_le γ' (iInf_le _ hγ')
  refine hdist.le.trans (hlen.trans (le_of_eq ?_))
  apply lintegral_congr
  intro t
  have he := mfderiv_comp t (hf.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp) (x := t))
  change ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (f ∘ γ) t 1‖ₑ = _
  rw [he]
  exact (enorm_tangentSpace_vectorSpace (x := f (γ t))).trans
    ((immersionMetric_enorm f hf himm (γ t) _).symm)

private theorem immersion_pathELength_eq {M : Type v} [TopologicalSpace M] [ChartedSpace N.Model M]
    [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) f x))
    (γ : ℝ → M) (hγ : ContMDiff J I 1 γ) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨(immersionMetric f hf himm).toRiemannianMetric⟩
    pathELength I γ 0 1 = pathELength 𝓘(ℝ, F) (f ∘ γ) 0 1 := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨(immersionMetric f hf himm).toRiemannianMetric⟩
  simp only [pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  rw [mfderiv_comp t (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)),
    ]
  calc
    _ = ‖(show F from mfderiv I 𝓘(ℝ, F) f (γ t) (mfderiv J I γ t 1))‖ₑ :=
      immersionMetric_enorm f hf himm (γ t) _
    _ = _ := (enorm_tangentSpace_vectorSpace (x := f (γ t))).symm

private theorem orderedExponential_pair_comparison (B : AdaptedIntegralBasis X d) :
    ∃ A R : ℝ, 1 ≤ A ∧ 0 < R ∧
      ∀ u v : Fin d → ℝ, ‖u‖ < R → ‖v‖ < R →
        let f := orderedExponential B.basis
        B.chainDistance (f u) (f v) ≤ A * ‖u - v‖ ∧
          ‖u - v‖ ≤ A * B.chainDistance (f u) (f v) := by
  let E := Fin d → ℝ
  let F : E → N.G := orderedExponential B.basis
  have hF : ContMDiff 𝓘(ℝ, E) I ∞ F := orderedExponential_smooth B.basis
  have h₀ : F 0 = 1 := by
    change B.orderedChart.symm 0 = 1
    rw [← orderedChart_one B, B.orderedChart.symm_apply_apply]
  let ψ := B.orderedChart
  have hψ : ContMDiffAt I 𝓘(ℝ, E) ∞ ψ 1 := orderedChart_smooth_at_one B
  have hψF (u : E) : ψ (F u) = u := B.orderedChart.apply_symm_apply u
  have hFψ (x : N.G) : F (ψ x) = x := B.orderedChart.symm_apply_apply x
  have h₁ : ContMDiff 𝓘(ℝ, E × E) I ∞ (fun p : E × E => F p.1) :=
    hF.comp (ContinuousLinearMap.fst ℝ E E).contDiff.contMDiff
  have h₂ : ContMDiff 𝓘(ℝ, E × E) I ∞ (fun p : E × E => F p.2) :=
    hF.comp (ContinuousLinearMap.snd ℝ E E).contDiff.contMDiff
  let f : E × E → E := fun p => ψ (F p.1 * (F p.2)⁻¹)
  let g : E × E → E := fun p => ψ (F p.1 * F p.2)
  have hf : ContDiffAt ℝ ∞ f (0, 0) :=
    ((show ContMDiffAt I 𝓘(ℝ, E) ∞ ψ (F 0 * (F 0)⁻¹) from by simpa only [h₀, inv_one, one_mul] using hψ).comp
      (0, 0) (h₁.mul h₂.inv).contMDiffAt).contDiffAt
  have hg : ContDiffAt ℝ ∞ g (0, 0) :=
    ((show ContMDiffAt I 𝓘(ℝ, E) ∞ ψ (F 0 * F 0) from by simpa only [h₀, one_mul] using hψ).comp
      (0, 0) (h₁.mul h₂).contMDiffAt).contDiffAt
  obtain ⟨C, U, hU, hLip⟩ := (hf.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
  obtain ⟨r₁, hr₁, hu⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨C₂, r₂, hC₂, hr₂, hg'⟩ := bounded_local_increment hg
  obtain ⟨K, r, hK, hr, hinc⟩ := orderedChart_increment B
  let A₁ : ℝ := max 1 (C : ℝ)
  let A : ℝ := max A₁ (C₂ * K)
  have hK₀ : 0 < K := by linarith
  have hA₁ : 0 < A₁ := zero_lt_one.trans_le (le_max_left ..)
  let R := min r₁ (min r₂ (min (r / K) (r₂ / K) / (4 * A₁)))
  have hR : 0 < R := lt_min hr₁ (lt_min hr₂ (div_pos
    (lt_min (div_pos hr hK₀) (div_pos hr₂ hK₀)) (by positivity)))
  refine ⟨A, R, (le_max_left ..).trans (le_max_left ..), hR, ?_⟩
  intro u v hu' hv'
  have hu₁ : ‖u‖ < r₁ := hu'.trans_le (min_le_left ..)
  have hv₁ : ‖v‖ < r₁ := hv'.trans_le (min_le_left ..)
  have ha : (u, v) ∈ Metric.ball ((0, 0) : E × E) r₁ := by
    simpa [Metric.mem_ball, Prod.dist_eq, dist_zero_right] using max_lt hu₁ hv₁
  have hb : (v, v) ∈ Metric.ball ((0, 0) : E × E) r₁ := by
    simpa [Metric.mem_ball, Prod.dist_eq, dist_zero_right] using hv₁
  have hnorm : ‖ψ (F u * (F v)⁻¹)‖ ≤ (C : ℝ) * ‖u-v‖ := by
    have hh := hLip.dist_le_mul _ (hu ha) _ (hu hb)
    simpa [f, ψ, dist_eq_norm, Prod.dist_eq, orderedChart_one B,
      max_eq_left (norm_nonneg (u - v))] using hh
  have hdis : B.chainDistance (F u) (F v) ≤ A₁ * ‖u-v‖ :=
    (chainDistance_le_stepCost B ..).trans ((min_le_left ..).trans (hnorm.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))))
  refine ⟨hdis.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)), ?_⟩
  let w := F u * (F v)⁻¹
  have hd : B.chainDistance 1 w = B.chainDistance (F u) (F v) := by
    simpa only [w, mul_inv_cancel, chainDistance_comm B w 1] using
      chainDistance_mul_right B (F u) (F v) (F v)⁻¹
  have hclose : B.chainDistance 1 w < min (r / K) (r₂ / K) := by
    have hh : ‖u-v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
    have hR' : R ≤ min (r / K) (r₂ / K) / (4*A₁) :=
      (min_le_right ..).trans (min_le_right ..)
    have ht := (le_div_iff₀ (show 0 < 4*A₁ by positivity)).mp hR'
    have hp : A₁ * ‖u-v‖ ≤ A₁ * (‖u‖ + ‖v‖) := mul_le_mul_of_nonneg_left hh hA₁.le
    rw [hd]
    nlinarith [mul_lt_mul_of_pos_left hu' hA₁, mul_lt_mul_of_pos_left hv' hA₁,
      mul_pos hA₁ hR]
  have hsmall := smallDistance B K r hK hr hinc w (hclose.trans_le (min_le_left ..))
  have hw : ‖ψ w‖ ≤ r₂ := hsmall.trans
    (by rw [mul_comm]; exact ((lt_div_iff₀ hK₀).mp (hclose.trans_le (min_le_right ..))).le)
  have hv₂ : ‖v‖ ≤ r₂ := hv'.le.trans ((min_le_right ..).trans (min_le_left ..))
  have he := hg' (ψ w) v hw hv₂
  have hgval : g (ψ w, v) = u := by
    change ψ (F (ψ w) * F v) = u
    rw [hFψ, show w * F v = F u by simp [w], hψF]
  have hgval' : g (0, v) = v := by
    change ψ (F 0 * F v) = v
    rw [h₀, one_mul, hψF]
  rw [hgval, hgval'] at he
  change ‖u-v‖ ≤ A * B.chainDistance (F u) (F v)
  rw [← hd]
  exact he.trans ((mul_le_mul_of_nonneg_left hsmall (by linarith)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (chainDistance_nonneg B 1 w)))

private theorem riemannianEDist_le_of_parametrization
    {M : Type v} [TopologicalSpace M] [ChartedSpace N.Model M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) f x))
    (P : (Fin d → ℝ) → M) (hP : ContMDiff 𝓘(ℝ, Fin d → ℝ) I ∞ P)
    (r : ℝ) (C : ℝ≥0)
    (hC : ∀ z ∈ Metric.ball (0 : Fin d → ℝ) r, ‖fderiv ℝ (f ∘ P) z‖ ≤ C)
    (u v : Fin d → ℝ) (hu : u ∈ Metric.ball 0 r) (hv : v ∈ Metric.ball 0 r) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨(immersionMetric f hf himm).toRiemannianMetric⟩
    riemannianEDist I (P u) (P v) ≤ C * edist u v := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨(immersionMetric f hf himm).toRiemannianMetric⟩
  let γ := ContinuousAffineMap.lineMap (R := ℝ) u v
  have hγ : ContMDiff J 𝓘(ℝ, Fin d → ℝ) 1 γ := γ.contDiff.contMDiff
  have hPγ : ContMDiff J I 1 (P ∘ γ) := (hP.of_le (by simp)).comp hγ
  have hT : ContDiff ℝ 1 (f ∘ P) := ((hf.comp hP).of_le (by simp)).contDiff
  refine (riemannianEDist_le_pathELength hPγ.contMDiffOn (by simp [γ, ContinuousAffineMap.coe_lineMap_eq]) (by simp [γ, ContinuousAffineMap.coe_lineMap_eq])
    zero_le_one).trans ?_
  rw [immersion_pathELength_eq f hf himm _ hPγ,
    pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_fderiv_lineMap_eq_edist, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hseg : γ t ∈ Metric.ball 0 r :=
    (convex_ball _ _).segment_subset hu hv
      (by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩)
  let S := Set.Icc (0 : ℝ) 1
  have hcomp : fderivWithin ℝ ((f ∘ P) ∘ γ) S t =
      (fderiv ℝ (f ∘ P) (γ t)).comp (fderivWithin ℝ γ S t) :=
    fderiv_comp_fderivWithin t (hT.differentiable one_ne_zero _)
      γ.differentiableAt.differentiableWithinAt (uniqueDiffOn_Icc zero_lt_one t ht)
  have hC' : ‖fderiv ℝ (f ∘ P) (γ t)‖ₑ ≤ (C : ℝ≥0∞) := by
    exact_mod_cast hC _ hseg
  simp only [mfderivWithin_eq_fderivWithin, enorm_tangentSpace_vectorSpace]
  change ‖fderivWithin ℝ ((f ∘ P) ∘ γ) S t 1‖ₑ ≤
    C * ‖fderivWithin ℝ γ S t 1‖ₑ
  rw [hcomp, ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul' hC' le_rfl)

private theorem contDiffAt_lower_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiffAt ℝ 1 f 0) (hinj : Function.Injective (fderiv ℝ f 0)) :
    ∃ C : ℝ≥0, ∃ r > 0, ∀ u ∈ Metric.ball (0 : E) r, ∀ v ∈ Metric.ball (0 : E) r,
      ‖u-v‖ ≤ C * ‖f u - f v‖ := by
  obtain ⟨K, hK, hK'⟩ := (fderiv ℝ f 0).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hinj)
  let c : ℝ≥0 := (2*K)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  obtain ⟨U, hU, hApprox⟩ := (hf.hasStrictFDerivAt one_ne_zero).approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨2*K, r, hr, ?_⟩
  intro u hu v hv
  have hx := hApprox u (hsub hu) v (hsub hv)
  have hy : ‖u-v‖ ≤ (K : ℝ) * ‖fderiv ℝ f 0 (u-v)‖ := hK'.le_mul_norm (map_zero _) _
  have hz : ‖fderiv ℝ f 0 (u-v)‖ ≤ ‖f u - f v‖ + (c : ℝ) * ‖u-v‖ := by
    refine (norm_le_insert' _ (f u - f v)).trans (add_le_add_right ?_ _)
    rwa [norm_sub_rev]
  have h := hy.trans (mul_le_mul_of_nonneg_left hz K.coe_nonneg)
  have hkc : (K : ℝ) * (c : ℝ) = 1/2 := by
    have hk : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    change (K : ℝ) * (((2 * K)⁻¹ : ℝ≥0) : ℝ) = _
    push_cast
    field_simp
  push_cast
  rw [mul_add, ← mul_assoc, hkc] at h
  linarith

private theorem compact_local_distance_bound {Q : Type*} [t : TopologicalSpace Q] [CompactSpace Q]
    (m n : MetricSpace Q) (hm : m.toUniformSpace.toTopologicalSpace = t)
    (hn : n.toUniformSpace.toTopologicalSpace = t)
    (h : ∀ x, ∃ (U : Set Q) (C : ℝ), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, n.toDist.dist y z ≤ C * m.toDist.dist y z) :
    ∃ C ≥ (1 : ℝ), ∀ y z, n.toDist.dist y z ≤ C * m.toDist.dist y z := by
  classical
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨1, le_rfl, fun x => hQ.elim x⟩
  have hb : ∃ D ≥ (0 : ℝ), ∀ x y, n.toDist.dist x y ≤ D := by
    have hcompact : @CompactSpace Q n.toUniformSpace.toTopologicalSpace := hn.symm ▸ inferInstance
    letI := n
    letI := hcompact
    exact ⟨Metric.diam (Set.univ : Set Q), Metric.diam_nonneg, fun x y =>
      Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace (mem_univ x) (mem_univ y)⟩
  obtain ⟨D, hD, hbound⟩ := hb
  choose U C hU hmem hlocal using h
  have hCompact : @CompactSpace Q m.toUniformSpace.toTopologicalSpace := hm.symm ▸ inferInstance
  letI := m
  letI := hCompact
  have ho (i : Q) : @IsOpen Q m.toUniformSpace.toTopologicalSpace (U i) := by
    rw [hm]
    exact hU i
  have hcover : (Set.univ : Set Q) ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩
  have hct : @IsCompact Q t Set.univ := @isCompact_univ Q t inferInstance
  obtain ⟨σ, hσ⟩ := hct.elim_finite_subcover U hU hcover
  -- Restrict the Lebesgue number argument to a finite cover, to bound all local constants.
  have hσ' : (Set.univ : Set Q) ⊆ ⋃ i : {x // x ∈ σ}, U i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hσ hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨δ, hδ, hball'⟩ := @lebesgue_number_lemma_of_metric Q m.toPseudoMetricSpace Set.univ (↥σ) (fun i => U i)
    (@isCompact_univ Q m.toUniformSpace.toTopologicalSpace hCompact) (fun i => ho i) hσ'
  let M₀ := (σ.image C).sup' (by
    let x := Classical.choice hQ
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hσ (mem_univ x))
    exact ⟨C i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩) id
  let A := max 1 (max (D / δ) M₀)
  refine ⟨A, le_max_left .., fun x y => ?_⟩
  by_cases hxy : m.toDist.dist x y < δ
  · obtain ⟨i, hi⟩ := hball' x (mem_univ _)
    have hx : x ∈ U i := hi (Metric.mem_ball_self hδ)
    have hy : y ∈ U i := hi (by simpa [Metric.mem_ball, dist_comm] using hxy)
    have hC : C i ≤ A := (Finset.le_sup' id (Finset.mem_image_of_mem C i.property)).trans
      ((le_max_right ..).trans (le_max_right ..))
    exact (hlocal i x hx y hy).trans (mul_le_mul_of_nonneg_right hC dist_nonneg)
  · have hd : δ ≤ m.toDist.dist x y := le_of_not_gt hxy
    have hA : D / δ ≤ A := (le_max_left (D / δ) M₀).trans (le_max_right ..)
    exact (hbound x y).trans
      (((div_le_iff₀ hδ).mp hA).trans (mul_le_mul_of_nonneg_left hd (by dsimp [A]; positivity)))

private theorem local_riemannian_comparison (B : AdaptedIntegralBasis X d)
    [ChartedSpace N.Model X.Quotient] [IsManifold I ∞ X.Quotient]
    (hp : IsLocalDiffeomorph I I ∞ (QuotientGroup.mk : N.G → X.Quotient))
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : X.Quotient → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) f x))
    (q : X.Quotient) :
    letI : RiemannianBundle (fun x : X.Quotient => TangentSpace I x) :=
      ⟨(immersionMetric f hf himm).toRiemannianMetric⟩
    ∃ (U : Set X.Quotient) (C : ℝ), IsOpen U ∧ q ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U,
        (riemannianEDist I y z).toReal ≤ C * B.quotientDistance y z ∧
        B.quotientDistance y z ≤ C * (riemannianEDist I y z).toReal := by
  letI : RiemannianBundle (fun x : X.Quotient => TangentSpace I x) :=
    ⟨(immersionMetric f hf himm).toRiemannianMetric⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  let E := Fin d → ℝ
  let P' : E → N.G := fun u => orderedExponential B.basis u * a
  let P : E → X.Quotient := QuotientGroup.mk ∘ P'
  have hP' : ContMDiff 𝓘(ℝ, E) I ∞ P' :=
    (orderedExponential_smooth B.basis).mul contMDiff_const
  have hP : ContMDiff 𝓘(ℝ, E) I ∞ P := hp.contMDiff.comp hP'
  let W : N.G → E := fun b => B.orderedChart (b * a⁻¹)
  have hPW (b : N.G) : P' (W b) = b := by
    dsimp [P', W]
    rw [show orderedExponential B.basis (B.orderedChart (b*a⁻¹)) = b*a⁻¹ from
      B.orderedChart.symm_apply_apply _]
    simp
  have hWP : W ∘ P' = id := by
    funext u
    change B.orderedChart ((orderedExponential B.basis u * a) * a⁻¹) = u
    rw [mul_inv_cancel_right, orderedChart_apply_orderedExponential]
  have hWP' : ContMDiffAt I 𝓘(ℝ, E) ∞ W (P' 0) := by
    have hF : ContMDiff I I ∞ (fun b : N.G => b*a⁻¹) := contMDiff_id.mul contMDiff_const
    have hpa : P' 0 * a⁻¹ = 1 := by
      change orderedExponential B.basis 0 * a * a⁻¹ = _
      rw [mul_inv_cancel_right]
      change B.orderedChart.symm 0 = 1
      rw [← orderedChart_one B, B.orderedChart.symm_apply_apply]
    exact (show ContMDiffAt I 𝓘(ℝ, E) ∞ B.orderedChart (P' 0 * a⁻¹) from
      hpa.symm ▸ orderedChart_smooth_at_one B).comp (P' 0) (f := fun b : N.G => b*a⁻¹) hF.contMDiffAt
  have hPi : Function.Injective (mfderiv 𝓘(ℝ, E) I P' 0) := by
    have hD := mfderiv_comp (0 : E) (hWP'.mdifferentiableAt (by simp))
      (hP'.mdifferentiableAt (by simp))
    rw [hWP, mfderiv_id] at hD
    exact (ContinuousLinearMap.leftInverse_of_comp hD.symm).injective
  let T := f ∘ P
  have hT : ContDiff ℝ ∞ T := (hf.comp hP).contDiff
  have hi : Function.Injective (fderiv ℝ T 0) := by
    have hDF : (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) T 0) = fderiv ℝ T 0 :=
      mfderiv_eq_fderiv
    rw [← hDF, show T = f ∘ P from rfl,
      mfderiv_comp 0 (hf.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp)),
      show P = QuotientGroup.mk ∘ P' from rfl,
      mfderiv_comp 0 (hp.contMDiff.mdifferentiableAt (by simp)) (hP'.mdifferentiableAt (by simp))]
    exact (himm _).comp (((hp (P' 0)).mfderivToContinuousLinearEquiv (by simp)).injective.comp hPi)
  obtain ⟨D, r₁, hr₁, hlow⟩ := contDiffAt_lower_bound ((hT.of_le (by simp)).contDiffAt) hi
  let H : ℝ≥0 := ‖fderiv ℝ T 0‖₊ + 1
  have hbound : ∀ᶠ u in nhds (0 : E), ‖fderiv ℝ T u‖ < (H : ℝ) :=
    ((hT.continuous_fderiv (by simp)).continuousAt.norm).eventually_lt continuousAt_const
      (by simp [H, nnnorm])
  obtain ⟨r₂, hr₂, hhi⟩ := Metric.eventually_nhds_iff_ball.mp hbound
  obtain ⟨A, r₃, hA, hr₃, hpair⟩ := orderedExponential_pair_comparison B
  obtain ⟨_, hquot⟩ := quotientMetric_conditional N k d X B
  obtain ⟨δ₀, hδ₀, hlocal⟩ := hquot a
  obtain ⟨K, r, hK, hr, hinc⟩ := orderedChart_increment B
  let δ : ℝ := min δ₀ (min (r/K) (min r₁ (min r₂ r₃) / K))
  have hK₀ : 0 < K := by linarith
  have hδ : 0 < δ :=
    lt_min hδ₀ (lt_min (div_pos hr hK₀) (div_pos (lt_min hr₁ (lt_min hr₂ hr₃)) hK₀))
  have hδr : δ ≤ r/K := (min_le_right ..).trans (min_le_left ..)
  have hδR : δ ≤ min r₁ (min r₂ r₃) / K :=
    (min_le_right ..).trans (min_le_right ..)
  let U := {z : X.Quotient | B.quotientDistance (QuotientGroup.mk a) z < δ}
  let C : ℝ := A * max (H : ℝ) D
  have ho : IsOpen U := by
    obtain ⟨⟨m, hm, hd⟩, _⟩ := quotientMetric_conditional N k d X B
    change @IsOpen X.Quotient (inferInstance : TopologicalSpace X.Quotient) U
    rw [← hm]
    letI := m
    have he : U = Metric.ball (QuotientGroup.mk a) δ := by
      ext z
      simp [U, Metric.mem_ball, hd, quotientDistance_comm B]
    rw [he]
    exact Metric.isOpen_ball
  have ha : QuotientGroup.mk a ∈ U := by simpa [U, quotientDistance_self] using hδ
  refine ⟨U, C, ho, ha, ?_⟩
  have hsmall (b : N.G) (hb : B.chainDistance a b < δ) :
      ‖W b‖ < min r₁ (min r₂ r₃) := by
    have he : B.chainDistance 1 (b*a⁻¹) = B.chainDistance a b := by
      simpa only [mul_inv_cancel] using chainDistance_mul_right B a b a⁻¹
    have hh := smallDistance B K r hK hr hinc (b*a⁻¹) (by rw [he]; exact hb.trans_le hδr)
    rw [he] at hh
    exact hh.trans_lt ((mul_lt_mul_of_pos_left hb hK₀).trans_le
      (by rw [mul_comm]; exact (le_div_iff₀ hK₀).mp hδR))
  intro y hy z hz
  have hy' := hy
  have hz' := hz
  change y ∈ {z | B.quotientDistance (QuotientGroup.mk a) z < δ} at hy'
  change z ∈ {z | B.quotientDistance (QuotientGroup.mk a) z < δ} at hz'
  rw [quotient_ball B] at hy' hz'
  obtain ⟨b, hb, rfl⟩ := hy'
  obtain ⟨c, hc, rfl⟩ := hz'
  have hsize (b : N.G) (hb : B.chainDistance a b < δ) (r₀ : ℝ)
      (hr₀ : min r₁ (min r₂ r₃) ≤ r₀) : W b ∈ Metric.ball 0 r₀ := by
    simpa only [Metric.mem_ball, dist_zero_right] using (hsmall b hb).trans_le hr₀
  have hbs : B.chainDistance a b < δ := hb
  have hcs : B.chainDistance a c < δ := hc
  have hquot' := hlocal b c (hbs.trans_le (min_le_left ..)) (hcs.trans_le (min_le_left ..))
  have hqval (b : N.G) : P (W b) = QuotientGroup.mk b := congrArg QuotientGroup.mk (hPW b)
  have h₁ := hpair (W b) (W c)
    ((hsmall b hbs).trans_le ((min_le_right ..).trans (min_le_right ..)))
    ((hsmall c hcs).trans_le ((min_le_right ..).trans (min_le_right ..)))
  have hshift (u v : E) : B.chainDistance (P' u) (P' v) =
      B.chainDistance (orderedExponential B.basis u) (orderedExponential B.basis v) :=
    chainDistance_mul_right B _ _ a
  have h₁' := h₁
  dsimp only at h₁'
  rw [← hshift, hPW, hPW, ← hquot'] at h₁'
  have hrUpper := riemannianEDist_le_of_parametrization f hf himm P hP r₂ H
    (fun u hu => (hhi u hu).le) (W b) (W c)
    (hsize b hbs _ ((min_le_right ..).trans (min_le_left ..)))
    (hsize c hcs _ ((min_le_right ..).trans (min_le_left ..)))
  rw [hqval, hqval] at hrUpper
  have hfinite : riemannianEDist I (QuotientGroup.mk b) (QuotientGroup.mk c) < ⊤ :=
    lt_of_le_of_lt hrUpper (ENNReal.mul_lt_top ENNReal.coe_lt_top (edist_lt_top (W b) (W c)))
  have hupper := ENNReal.toReal_mono (ne_of_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (edist_lt_top (W b) (W c)))) hrUpper
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← dist_edist, dist_eq_norm] at hupper
  have hlower := hlow (W b) (hsize b hbs _ (min_le_left ..)) (W c) (hsize c hcs _ (min_le_left ..))
  have hed := ENNReal.toReal_mono hfinite.ne (immersion_edist_le f hf himm (QuotientGroup.mk b) (QuotientGroup.mk c))
  rw [← dist_edist, dist_eq_norm] at hed
  change ‖W b - W c‖ ≤ (D : ℝ) * ‖f (P (W b)) - f (P (W c))‖ at hlower
  rw [hqval, hqval] at hlower
  have hA₀ : 0 ≤ A := by linarith
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ (H : ℝ) * ‖W b - W c‖ := hupper
      _ ≤ (H : ℝ) * (A * B.quotientDistance (QuotientGroup.mk b) (QuotientGroup.mk c)) :=
        mul_le_mul_of_nonneg_left h₁'.2 H.coe_nonneg
      _ ≤ C * _ := by
        dsimp only [C]
        calc
          _ ≤ max (H : ℝ) D * (A * B.quotientDistance (QuotientGroup.mk b) (QuotientGroup.mk c)) :=
            mul_le_mul_of_nonneg_right (le_max_left ..) (mul_nonneg hA₀ (quotientDistance_nonneg B _ _))
          _ = _ := by ring
  · calc
      _ ≤ A * ‖W b - W c‖ := h₁'.1
      _ ≤ A * ((D : ℝ) * ‖f (QuotientGroup.mk b) - f (QuotientGroup.mk c)‖) :=
        mul_le_mul_of_nonneg_left hlower hA₀
      _ ≤ C * _ := by
        dsimp only [C]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right ..) hed (norm_nonneg _)
          ((NNReal.coe_nonneg H).trans (le_max_left ..))) hA₀

theorem riemannianComparison_conditional : ChainMetricSpec.riemannianComparisonStatement.{u,v} := by
  intro N k d X B
  let I₀ := 𝓘(ℝ, N.Model)
  let p := quotient_isLocalHomeomorph B
  let c : ChartedSpace N.Model X.Quotient := p.chartedSpace QuotientGroup.mk_surjective
  letI := c
  letI : IsManifold I₀ ∞ X.Quotient := quotient_smooth_atlas B
  have hp := quotient_projection_localDiffeomorph B
  refine ⟨c, inferInstance, hp, ?_⟩
  obtain ⟨⟨m, hm, hd⟩, _⟩ := quotientMetric_conditional N k d X B
  letI : CompactSpace X.Quotient := X.isLattice.2
  letI : T3Space X.Quotient := by
    change @T3Space X.Quotient (inferInstance : TopologicalSpace X.Quotient)
    rw [← hm]
    have hmT (Q : Type v) [MetricSpace Q] : T3Space Q := inferInstance
    exact @hmT X.Quotient m
  obtain ⟨_, f, hf, _, himm⟩ := exists_embedding_euclidean_of_compact («I» := I₀) (M := X.Quotient)
  let g := immersionMetric f hf himm
  letI : RiemannianBundle (fun x : X.Quotient => TangentSpace I₀ x) := ⟨g.toRiemannianMetric⟩
  refine ⟨g, ?_⟩
  let e := EMetricSpace.ofRiemannianMetric I₀ X.Quotient
  have hconn : PreconnectedSpace X.Quotient := by
    refine ⟨?_⟩
    rw [← QuotientGroup.mk_surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ QuotientGroup.continuous_mk.continuousOn
  have hfin : ∀ x y : X.Quotient, riemannianEDist I₀ x y < ⊤ := by
    letI := e
    letI := hconn
    intro x y
    have h := (show IsClopen (Metric.eball x ⊤) from
      ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩).eq_univ
      ⟨x, Metric.mem_eball_self ENNReal.coe_lt_top⟩
    have hy : y ∈ Metric.eball x ⊤ := h ▸ mem_univ _
    change edist x y < ⊤
    rwa [edist_comm]
  let n : MetricSpace X.Quotient := by
    letI := e
    exact EMetricSpace.toMetricSpace (fun x y => (hfin x y).ne)
  have hnd (x y : X.Quotient) : n.toDist.dist x y = (riemannianEDist I₀ x y).toReal := rfl
  have hloc := local_riemannian_comparison B hp f hf himm
  obtain ⟨C, hC, hupper⟩ := compact_local_distance_bound m n hm rfl (by
    intro x
    obtain ⟨U, A, hU, hx, h⟩ := hloc x
    refine ⟨U, A, hU, hx, fun y hy z hz => ?_⟩
    rw [hd, hnd]
    exact (h y hy z hz).1)
  obtain ⟨D, hD, hlower⟩ := compact_local_distance_bound n m rfl hm (by
    intro x
    obtain ⟨U, A, hU, hx, h⟩ := hloc x
    refine ⟨U, A, hU, hx, fun y hy z hz => ?_⟩
    rw [hd, hnd]
    exact (h y hy z hz).2)
  refine ⟨max C D, hC.trans (le_max_left ..), fun x y => ⟨hfin x y, ?_, ?_⟩⟩
  · rw [← hnd, ← hd]
    exact (hupper x y).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (show 0 ≤ m.toDist.dist x y from by letI := m; exact dist_nonneg))
  · rw [← hnd, ← hd]
    exact (hlower x y).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (show 0 ≤ n.toDist.dist x y from by letI := n; exact dist_nonneg))

end

end LocalUniformity.ChainMetric

universe v8_closure_319fe3b292da8023_u0 v8_closure_319fe3b292da8023_u1
theorem _root_.«LocalUniformity».«ChainMetric».«endpoint» : _root_.«LocalUniformity».«ChainMetricSpec».«endpointStatement».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} :=
  @_root_.«LocalUniformity».«ChainMetric».«endpoint_conditional».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} (@_root_.«LocalUniformity».«Chart».«coordinateChanges».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1}) (@_root_.«LocalUniformity».«Chart».«multiplication».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1})
theorem _root_.«LocalUniformity».«ChainMetric».«groupMetric» : _root_.«LocalUniformity».«ChainMetricSpec».«groupMetricStatement».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} :=
  @_root_.«LocalUniformity».«ChainMetric».«groupMetric_conditional».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1}
theorem _root_.«LocalUniformity».«ChainMetric».«lieMapComparison» : _root_.«LocalUniformity».«ChainMetricSpec».«lieMapComparisonStatement».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} :=
  @_root_.«LocalUniformity».«ChainMetric».«lieMapComparison_conditional».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} (@_root_.«LocalUniformity».«Chart».«coordinateChanges».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1})
theorem _root_.«LocalUniformity».«ChainMetric».«localComparison» : _root_.«LocalUniformity».«ChainMetricSpec».«localComparisonStatement».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} :=
  @_root_.«LocalUniformity».«ChainMetric».«localComparison_conditional».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1}
theorem _root_.«LocalUniformity».«ChainMetric».«quotientMetric» : _root_.«LocalUniformity».«ChainMetricSpec».«quotientMetricStatement».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} :=
  @_root_.«LocalUniformity».«ChainMetric».«quotientMetric_conditional».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1}
theorem _root_.«LocalUniformity».«ChainMetric».«riemannianComparison» : _root_.«LocalUniformity».«ChainMetricSpec».«riemannianComparisonStatement».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} :=
  @_root_.«LocalUniformity».«ChainMetric».«riemannianComparison_conditional».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1}
theorem _root_.«LocalUniformity».«ChainMetric».«singleStep» : _root_.«LocalUniformity».«ChainMetricSpec».«singleStepStatement».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} :=
  @_root_.«LocalUniformity».«ChainMetric».«singleStep_conditional».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} (@_root_.«LocalUniformity».«Chart».«coordinateChanges».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1})
theorem _root_.«LocalUniformity».«ChainMetric».«translationComparison» : _root_.«LocalUniformity».«ChainMetricSpec».«translationComparisonStatement».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} :=
  @_root_.«LocalUniformity».«ChainMetric».«translationComparison_conditional».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1} (@_root_.«LocalUniformity».«Chart».«coordinateChanges».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1}) (@_root_.«LocalUniformity».«Chart».«adjoint».{v8_closure_319fe3b292da8023_u0, v8_closure_319fe3b292da8023_u1})
