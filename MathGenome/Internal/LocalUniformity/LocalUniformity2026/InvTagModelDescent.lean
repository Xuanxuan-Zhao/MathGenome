import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagModelDescent
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTagModelAlgebra
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.InvTagModelDescent

open InvRankDataSpec.Filtration InvMultidegreeDataSpec InvSizeSpec
open InvTagModelSpec InvTagModelAlgebraSpec InvTagModelDescentSpec
open GradedSpec InvTagsSpec InvExtensionSpec

noncomputable section

universe u v

abbrev quotientMap := @InvTagModelDescentSpec.quotientMap

section RealizedTrajectory

universe a b c d

private theorem zero_adapted_coeff {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N t)
    (p : X.AdaptedPolynomial) (hp : p.eval X 0 = 1) : p.coefficient 0 = 0 := by
  change N.exp (∑ i : Fin (t+1), (0 : ℝ)^i.val • p.coefficient i) = 1 at hp
  rw [Finset.sum_eq_single (0 : Fin (t + 1))] at hp
  · have he := (ExpDerivative.exponential N).1.1
    apply (Bch.diffeomorphism N).1.injective
    simpa using hp.trans he.symm
  · intro i _ hi
    rw [zero_pow (by exact fun h => hi (Fin.ext h)), zero_smul]
  · simp

/-- Lift the two trajectories to a realization of the paired algebra by
lifting each logarithmic coefficient in its assigned layer. -/
theorem liftPairedTrajectory
    {t : ℕ} {N₁ : NilpotentLieGroup.{a,b}} {N₂ : NilpotentLieGroup.{c,d}} {J : NilpotentLieGroup.{u,v}}
    (X₁ : FilteredNilmanifold N₁ t) (X₂ : FilteredNilmanifold N₂ t)
    (Y : FilteredNilmanifold J t)
    (u : X₁.AdaptedPolynomial) (v : X₂.AdaptedPolynomial)
    (φ : J.Algebra →ₗ⁅ℝ⁆ (N₁.Algebra × N₂.Algebra))
    (f₁ : J.G →* N₁.G) (f₂ : J.G →* N₂.G)
    (h₁ : ∀ z, f₁ (J.exp z) = N₁.exp (φ z).1)
    (h₂ : ∀ z, f₂ (J.exp z) = N₂.exp (φ z).2)
    (hu : u.eval X₁ 0 = 1) (hv : v.eval X₂ 0 = 1)
    (hcoeff : ∀ i : Fin (t + 1), 0 < i.val →
      ∃ z ∈ lieLayerSpace Y.toFilteredLieGroup i, φ z = (u.coefficient i, v.coefficient i)) :
    ∃ p : Y.AdaptedPolynomial, ∀ n : ℝ,
      f₁ (p.eval Y n) = u.eval X₁ n ∧ f₂ (p.eval Y n) = v.eval X₂ n := by
  classical
  have hcoeff' (i : Fin (t + 1)) :
      ∃ z ∈ lieLayerSpace Y.toFilteredLieGroup i, φ z = (u.coefficient i,v.coefficient i) := by
    by_cases hi : 0 < i.val
    · exact hcoeff i hi
    · have he : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos hi)
      subst i
      exact ⟨0, Submodule.zero_mem _, by rw [zero_adapted_coeff X₁ u hu, zero_adapted_coeff X₂ v hv, map_zero]; rfl⟩
  choose z hz he using hcoeff'
  let p : Y.AdaptedPolynomial := ⟨z, fun i => by
    rw [← InvRankAlgebra.layer]
    exact hz i⟩
  refine ⟨p, fun n => ?_⟩
  have hsum : φ (∑ i : Fin (t + 1), n ^ i.val • z i) =
      ∑ i : Fin (t + 1), n ^ i.val • (u.coefficient i, v.coefficient i) := by
    simp only [map_sum, map_smul, he]
  constructor
  · change f₁ (J.exp (∑ i : Fin (t + 1), n ^ i.val • z i)) = _
    rw [h₁, hsum]
    simp [FilteredNilmanifold.AdaptedPolynomial.eval, FilteredLieGroup.AdaptedPolynomial.eval, Prod.fst_sum]
  · change f₂ (J.exp (∑ i : Fin (t + 1), n ^ i.val • z i)) = _
    rw [h₂, hsum]
    simp [FilteredNilmanifold.AdaptedPolynomial.eval, FilteredLieGroup.AdaptedPolynomial.eval, Prod.snd_sum]

end RealizedTrajectory



section ProductObservable

universe a b c d

/-- Matching frequencies give invariance of the product on the realized top
bracket space, with each quotient interpreted using its actual lattice. -/
theorem pairedObservable_invariant
    {t l : ℕ} {N₁ : NilpotentLieGroup.{a,b}} {N₂ : NilpotentLieGroup.{c,d}} {J : NilpotentLieGroup.{u,v}}
    (X₁ : FilteredNilmanifold N₁ t) (X₂ : FilteredNilmanifold N₂ t)
    (Y : FilteredNilmanifold J t)
    {m : ℕ} (F : X₁.Quotient → ℂ) (Θ : X₂.Quotient → EuclideanSpace ℂ (Fin m))
    {T₁ : Submodule ℝ N₁.Algebra} {T₂ : Submodule ℝ N₂.Algebra}
    (η₁ : T₁ →ₗ[ℝ] ℝ) (η₂ : T₂ →ₗ[ℝ] ℝ)
    (hF : InvPolySpec.HasVerticalFrequency X₁ η₁ F)
    (hΘ : InvMultidegreeDataSpec.HasVectorVerticalFrequency η₂ Θ)
    (f₁ : J.G →* N₁.G) (f₂ : J.G →* N₂.G)
    (h₁ : Y.lattice ≤ X₁.lattice.comap f₁) (h₂ : Y.lattice ≤ X₂.lattice.comap f₂)
    (hz : ∀ z ∈ lastBracketSpace Y.toFilteredLieGroup l,
      ∃ (z₁ : T₁) (z₂ : T₂),
        f₁ (J.exp z) = N₁.exp z₁ ∧ f₂ (J.exp z) = N₂.exp z₂ ∧ η₁ z₁ = η₂ z₂)
    (j : Fin m) :
    let f := fun x : Y.Quotient => F (quotientMap f₁ h₁ x) * conjugate (Θ (quotientMap f₂ h₂ x) j)
    ∀ z ∈ lastBracketSpace Y.toFilteredLieGroup l, ∀ x : Y.Quotient, f (J.exp z • x) = f x := by
  intro f z hzz x
  obtain ⟨z₁,z₂,hz₁,hz₂,hfreq⟩ := hz z hzz
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  have hg₁ : quotientMap f₁ h₁ (J.exp z • (QuotientGroup.mk y : Y.Quotient)) =
      N₁.exp (z₁ : N₁.Algebra) • (QuotientGroup.mk (f₁ y) : X₁.Quotient) := by
    change QuotientGroup.mk (f₁ (J.exp z * y)) = QuotientGroup.mk (N₁.exp z₁ * f₁ y)
    rw [map_mul, hz₁]
  have hg₂ : quotientMap f₂ h₂ (J.exp z • (QuotientGroup.mk y : Y.Quotient)) =
      N₂.exp (z₂ : N₂.Algebra) • (QuotientGroup.mk (f₂ y) : X₂.Quotient) := by
    change QuotientGroup.mk (f₂ (J.exp z * y)) = QuotientGroup.mk (N₂.exp z₂ * f₂ y)
    rw [map_mul, hz₂]
  dsimp only [f]
  rw [hg₁, hg₂, hF.2.2, hΘ.2.2, hfreq]
  let e := additivePhase (η₂ z₂)
  have henorm : ‖e‖ = 1 := by
    unfold e additivePhase
    rw [Complex.norm_exp]
    simp
  have he : e * conjugate e = 1 := by
    simp [conjugate, Complex.mul_conj', henorm]
  have hmul (x y : ℂ) : conjugate (x * y) = conjugate x * conjugate y := by
    simp [conjugate]
  change (e * F (QuotientGroup.mk (f₁ y))) * conjugate (e * Θ (QuotientGroup.mk (f₂ y)) j) =
    F (QuotientGroup.mk (f₁ y)) * conjugate (Θ (QuotientGroup.mk (f₂ y)) j)
  rw [hmul, mul_mul_mul_comm, he, one_mul]

end ProductObservable

section Quotient

open InvSizeSpec InvMultidegreeDataSpec InvRankDataSpec

open private optimal_lipConstant lipConstants from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
open private ceil_Q Q_mul_le Q_mono power_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid

private theorem observable_norm_bound {N : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {X : FilteredNilmanifold N t} (B : AdaptedIntegralBasis X d)
    {A : ℝ} {c : ℕ} {f : X.Quotient → ℂ}
    (hf : ControlledObservable B A c f) :
    B.LipschitzObservable f ∧ B.lipschitzNorm f ≤ Q A c ∧
      BddAbove (Set.range fun x => ‖f x‖) := by
  obtain ⟨s, k, hs, hk, hsk, hsup, hlip⟩ := hf
  refine ⟨⟨k,hk,hlip⟩, ?_, ⟨s, by rintro _ ⟨x,rfl⟩; exact hsup x⟩⟩
  have hk' : k ∈ lipConstants B f := ⟨hk,hlip⟩
  have hb : BddBelow (lipConstants B f) := ⟨0, fun _ h => h.1⟩
  exact (add_le_add (ciSup_le hsup) (csInf_le hb hk')).trans hsk

/-- Quantitative descent of an invariant controlled test through the last
bracket space. The exponent is uniform over the trajectory and observable. -/
theorem descendInvariant (t c : ℕ) : ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (X : FilteredNilmanifold N t)
      (B : AdaptedIntegralBasis X d) (l : ℕ) (p : X.AdaptedPolynomial) (f : X.Quotient → ℂ),
      0 < l → ControlledCount A c d → B.structureConstantsHeightAtMost (Q A c) →
      ControlledObservable B A c f →
      (∀ z ∈ lastBracketSpace X.toFilteredLieGroup l, ∀ x : X.Quotient,
        f (N.exp z • x) = f x) →
      ∃ R : Nilsequence.{u,v} t, R.IsControlled A C ∧
        RankAtMost R.manifold.toFilteredLieGroup (l - 1) ∧
        ∀ n : ℝ, R.observable (QuotientGroup.mk (R.trajectory.eval R.manifold n)) =
          f (QuotientGroup.mk (p.eval X n)) := by
  obtain ⟨K, hK⟩ := InvRankAlgebra.quotient.{u,v} t
  obtain ⟨D,hD⟩ := Grids.budget.2.2 K c (c + 1)
  let C := max D c + 1
  refine ⟨C, ?_⟩
  intro A hA N d X B l p f hl hd hB hf hinv
  let M := ⌈Q A c⌉₊
  obtain ⟨hM, hQM, hMQ⟩ := ceil_Q hA c
  let H := GridsSpec.budget d M K
  have hH : (H : ℝ) ≤ Q A D := hD A d M hA hM hd hMQ
  obtain ⟨Y, Z, e, E, π, L, he, hE, hcontinuous, hopen, hsurj, hker,
    hπ, hΓ, hlayer, hrank, hpoly, hobs⟩ := hK N d M X B l hM
      (fun i j k => by
        obtain ⟨r, h₁, h₂⟩ := hB i j k
        exact ⟨r, h₁, h₂.trans hQM⟩) hl
  obtain ⟨q, hq⟩ := hpoly p
  obtain ⟨hfl, hfnorm, hfbdd⟩ := observable_norm_bound B hf
  obtain ⟨g, hgl, hg, hsup, hgnorm⟩ := hobs f hfl hinv
  let R : Nilsequence.{u,v} t := ⟨Y,Z,e,E,q,g⟩
  refine ⟨R, ⟨?_,?_,?_⟩, hrank, ?_⟩
  · exact (Nat.cast_le.mpr he).trans (hd.trans (power_mono hA (by dsimp [C]; omega)))
  · intro i j k
    obtain ⟨r,h₁,h₂⟩ := hE i j k
    exact ⟨r,h₁,h₂.trans (hH.trans (Q_mono hA (by dsimp [C]; omega)))⟩
  · obtain ⟨hk,hkl⟩ := optimal_lipConstant E g hgl
    have hgbdd : BddAbove (Set.range fun x => ‖g x‖) := by
      obtain ⟨s,hs⟩ := hfbdd
      refine ⟨s, ?_⟩
      rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨z,rfl⟩ := hsurj y
      change ‖g (QuotientGroup.mk (π z))‖ ≤ s
      rw [hg]
      exact hs (Set.mem_range_self _)
    refine ⟨⨆ x, ‖g x‖, sInf (lipConstants E g), Real.iSup_nonneg (fun x => norm_nonneg _),
      hk, ?_, fun x => le_ciSup hgbdd x, hkl⟩
    exact hgnorm.trans (((mul_le_mul_of_nonneg_left hfnorm
      (Nat.cast_nonneg H)).trans (mul_le_mul_of_nonneg_right hH
        (Real.exp_pos _).le)).trans (Q_mul_le hA D c))
  · intro n
    change g (QuotientGroup.mk (q.eval Z n)) = _
    rw [hq, hg]

end Quotient
section ObservablePullback

open InvSizeSpec InvMultidegreeDataSpec

open private controlledConjugationStep chainDistance_le_step quotientDistance_le_chain logCoords_one two_mul_q
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
open private le_budget from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
open private ceil_Q Q_mul_le Q_mono height_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid

universe a b w

/-- Pullback along a lattice-preserving Lie homomorphism with controlled
logarithmic coordinate entries preserves the controlled Lipschitz bounds. -/
theorem controlledObservable_pullback (t c : ℕ) :
    ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
      ∀ {P : NilpotentLieGroup.{u,v}} {N : NilpotentLieGroup.{a,b}} {d e : ℕ}
        {X : FilteredNilmanifold N t} {Y : FilteredNilmanifold P t}
        (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e)
        (f : P.G →* N.G) (L : P.Algebra →ₗ[ℝ] N.Algebra)
        (hf : Y.lattice ≤ X.lattice.comap f),
        (∀ z, f (P.exp z) = N.exp (L z)) →
        N.lowerCentral (t+1) = ⊥ →
        ControlledCount A c d → ControlledCount A c e →
        B.structureConstantsHeightAtMost (Q A c) →
        (∀ j k, RationalEntryHeightAtMost (B.basis.repr (L (E.basis j)) k) (Q A c)) →
        ∀ {V : Type w} [NormedAddCommGroup V] (F : X.Quotient → V),
          ControlledObservable B A c F → ControlledObservable E A C (F ∘ quotientMap f hf) := by
  obtain ⟨D₁,D₂,hChart⟩ := controlledConjugationStep.{a,b} t t
  obtain ⟨C₁,hC₁⟩ := Grids.budget.2.2 D₁ c (c+1)
  obtain ⟨C₂,hC₂⟩ := Grids.budget.2.2 D₁ c C₁
  obtain ⟨C₃,hC₃⟩ := Grids.budget.2.2 D₂ c C₂
  let K := max (c+1) (max C₁ (max C₂ C₃))
  refine ⟨K+6,?_⟩
  intro A hA P N d e X Y B E f L hf hex hs hd he hB hL V _ F hF
  obtain ⟨s,l,hs₀,hl₀,hsl,hSup,hLip⟩ := hF
  let M := ⌈Q A c⌉₊
  obtain ⟨hM,hQM,hMQ⟩ := ceil_Q hA c
  let H₁ := GridsSpec.budget d M D₁
  let H₂ := GridsSpec.budget d H₁ D₁
  let H₃ := GridsSpec.budget d H₂ D₂
  have hH₁ : 1 ≤ H₁ := hM.trans (le_budget _ _ _ hM)
  have hH₂ : 1 ≤ H₂ := hH₁.trans (le_budget _ _ _ hH₁)
  have h1 : (H₁ : ℝ) ≤ Q A C₁ := hC₁ A d M hA hM hd hMQ
  have h2 : (H₂ : ℝ) ≤ Q A C₂ := hC₂ A d H₁ hA hH₁ hd h1
  have h3 : (H₃ : ℝ) ≤ Q A C₃ := hC₃ A d H₂ hA hH₂ hd h2
  let J : ℝ := (H₁ : ℝ) * H₂ * H₃ * M
  let ℓ : ℝ := l * J
  have hℓ : 0 ≤ ℓ := mul_nonneg hl₀ (by dsimp [J]; positivity)
  refine ⟨s,(e:ℝ)*ℓ,hs₀,mul_nonneg (Nat.cast_nonneg _) hℓ,?_,fun x => hSup _,?_⟩
  · have heQ : (e:ℝ) ≤ Q A K := by
      apply he.trans
      exact (show power A c ≤ Q A c by unfold Q; linarith [Real.add_one_le_exp (power A c)]).trans (Q_mono hA (by dsimp [K]; omega))
    have hmQ : (M:ℝ) ≤ Q A K := hMQ.trans (Q_mono hA (by dsimp [K]; omega))
    have h1Q := h1.trans (Q_mono hA (by dsimp [K]; omega : C₁ ≤ K))
    have h2Q := h2.trans (Q_mono hA (by dsimp [K]; omega : C₂ ≤ K))
    have h3Q := h3.trans (Q_mono hA (by dsimp [K]; omega : C₃ ≤ K))
    have hJQ : J ≤ Q A (K+3) := by
      dsimp [J]
      have hpos (j : ℕ) : 0 ≤ Q A j := (Real.exp_pos _).le
      calc
        (H₁:ℝ)*H₂*H₃*M ≤ Q A K * Q A K * Q A K * Q A K :=
          mul_le_mul (mul_le_mul (mul_le_mul h1Q h2Q (Nat.cast_nonneg _) (hpos K))
            h3Q (Nat.cast_nonneg _) (mul_nonneg (hpos K) (hpos K)))
            hmQ (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (hpos K) (hpos K)) (hpos K))
        _ ≤ Q A (K+1) * Q A K * Q A K :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by simpa using Q_mul_le hA K K) (hpos K)) (hpos K)
        _ ≤ Q A (K+2) * Q A K :=
          mul_le_mul_of_nonneg_right
            ((Q_mul_le hA (K+1) K).trans (Q_mono hA (by omega))) (hpos K)
        _ ≤ Q A (K+3) := (Q_mul_le hA (K+2) K).trans (Q_mono hA (by omega))
    have hle : l ≤ Q A c := (le_add_of_nonneg_left hs₀).trans hsl
    have hℓQ : ℓ ≤ Q A (K+4) := by
      calc
        ℓ ≤ Q A c * Q A (K+3) := mul_le_mul hle hJQ (by dsimp [J]; positivity) (Real.exp_pos _).le
        _ ≤ Q A (K+4) := (Q_mul_le hA c (K+3)).trans (Q_mono hA (by dsimp [K]; omega))
    have hLipQ : (e:ℝ)*ℓ ≤ Q A (K+5) :=
      (mul_le_mul heQ hℓQ hℓ (Real.exp_pos _).le).trans
        ((Q_mul_le hA K (K+4)).trans (Q_mono hA (by omega)))
    have hsQ : s ≤ Q A (K+5) := (le_add_of_nonneg_right hl₀).trans
      (hsl.trans (Q_mono hA (by dsimp [K]; omega)))
    exact (add_le_add hsQ hLipQ).trans (by
      simpa only [two_mul, Nat.add_assoc] using two_mul_q hA (K+5))
  · have hMpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    refine InvMulti.observableLipschitzFromRadial E (F ∘ quotientMap f hf) (1 / M) ℓ
      (by positivity) hℓ ?_
    intro i r hr x
    let g := f (P.exp (r • E.basis i))
    have hcoord : ‖ChartSpec.logCoords B.basis g‖ ≤ |r| * (M:ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      obtain ⟨q,hq,hq'⟩ := hL i k
      have hz : ChartSpec.logCoords B.basis g k = r * (q:ℝ) := by
        change B.basis.repr (N.log g) k = _
        dsimp only [g]
        rw [hex,(Bch.diffeomorphism N).1,map_smul,map_smul,Finsupp.smul_apply,← hq,smul_eq_mul]
      rw [hz,norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((rational_norm_le_height q).trans (hq'.trans hQM)) (abs_nonneg _)
    have hsmall : ‖ChartSpec.logCoords B.basis g‖ ≤ 1 := hcoord.trans ((le_div_iff₀ hMpos).mp hr)
    have hrat : ChartSpec.RationalBasis B.basis M := fun i j k => height_mono (hB i j k) hQM
    have hord := hChart B M 1 g hs hM hrat (by rw [logCoords_one,norm_zero]; positivity) hsmall
    simp only [one_mul,inv_one,mul_one] at hord
    let u := f (P.exp (r • E.basis i) * x)
    let v := f x
    change ‖F (QuotientGroup.mk u) - F (QuotientGroup.mk v)‖ ≤ ℓ * |r|
    have huv : u * v⁻¹ = g := by
      dsimp only [u,v,g]
      rw [map_mul,mul_inv_cancel_right]
    have hstep : B.quotientDistance (QuotientGroup.mk u) (QuotientGroup.mk v) ≤ ‖B.orderedChart g‖ :=
      (quotientDistance_le_chain B u v).trans ((chainDistance_le_step B u v).trans (by
        unfold AdaptedIntegralBasis.stepCost
        rw [huv]
        exact min_le_left _ _))
    apply (hLip _ _).trans
    calc
      _ ≤ l * ‖B.orderedChart g‖ := mul_le_mul_of_nonneg_left hstep hl₀
      _ ≤ l * ((H₁:ℝ) * H₂ * H₃ * ‖ChartSpec.logCoords B.basis g‖) :=
        mul_le_mul_of_nonneg_left hord hl₀
      _ ≤ l * ((H₁:ℝ) * H₂ * H₃ * (|r| * M)) := by gcongr
      _ = ℓ * |r| := by dsimp [ℓ,J]; ring

end ObservablePullback

open private Q_mul_le Q_mono power_mono height_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private map_lastBracketSpace_le_generated from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTagModelAlgebra
open private filtration_nilpotent from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

theorem controlledObservable_mul_conj_coordinate :
    controlledObservable_mul_conj_coordinateStatement.{u,v} := by
  intro c
  refine ⟨c + 1, ?_⟩
  intro A hA J t e m Y B F Θ hF hΘ j
  obtain ⟨s, k, hs, hk, hsk, hsup, hlip⟩ := hF
  obtain ⟨s', k', hs', hk', hsk', hsup', hlip'⟩ := hΘ
  have hcoord (x : Y.Quotient) : ‖conjugate (Θ x j)‖ ≤ s' := by
    rw [show ‖conjugate (Θ x j)‖ = ‖Θ x j‖ by exact Complex.norm_conj _]
    exact (PiLp.norm_apply_le (Θ x) j).trans (hsup' x)
  have hdiff (x y : Y.Quotient) :
      ‖conjugate (Θ x j) - conjugate (Θ y j)‖ ≤ k' * B.quotientDistance x y := by
    change ‖(starRingEnd ℂ) (Θ x j) - (starRingEnd ℂ) (Θ y j)‖ ≤ _
    rw [← map_sub, Complex.norm_conj]
    exact (PiLp.norm_apply_le (Θ x - Θ y) j).trans (hlip' x y)
  refine ⟨s * s', k * s' + s * k', mul_nonneg hs hs', by positivity, ?_, ?_, ?_⟩
  · calc
      s * s' + (k * s' + s * k') ≤ (s + k) * (s' + k') := by
        nlinarith [mul_nonneg hk hk']
      _ ≤ Q A c * Q A c := mul_le_mul hsk hsk' (add_nonneg hs' hk') (Real.exp_pos _).le
      _ ≤ Q A (c + 1) := by simpa using Q_mul_le hA c c
  · intro x
    rw [norm_mul]
    exact mul_le_mul (hsup x) (hcoord x) (norm_nonneg _) hs
  · intro x y
    rw [show F x * conjugate (Θ x j) - F y * conjugate (Θ y j) =
      (F x - F y) * conjugate (Θ x j) + F y * (conjugate (Θ x j) - conjugate (Θ y j)) by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    calc
      _ ≤ (k * B.quotientDistance x y) * s' + s * (k' * B.quotientDistance x y) :=
        add_le_add
          (mul_le_mul (hlip x y) (hcoord x) (norm_nonneg _)
            ((norm_nonneg _).trans (hlip x y)))
          (mul_le_mul (hsup y) (hdiff x y) (norm_nonneg _) hs)
      _ = (k * s' + s * k') * B.quotientDistance x y := by ring

private theorem controlledObservable_mono {J : NilpotentLieGroup.{u,v}} {t e : ℕ}
    {Y : FilteredNilmanifold J t} {B : AdaptedIntegralBasis Y e}
    {V : Type*} [NormedAddCommGroup V] {F : Y.Quotient → V}
    {A : ℝ} {c C : ℕ} (hA : 2 ≤ A) (hc : c ≤ C)
    (hF : ControlledObservable B A c F) : ControlledObservable B A C F := by
  obtain ⟨s, k, hs, hk, hsk, hsup, hlip⟩ := hF
  exact ⟨s, k, hs, hk, hsk.trans (Q_mono hA hc), hsup, hlip⟩

private theorem model_bracket_bound {J : NilpotentLieGroup.{u,v}} {t e : ℕ}
    {Y : FilteredNilmanifold J t} {B : AdaptedIntegralBasis Y e}
    {A : ℝ} {c : ℕ} (h : ControlledModel B A c) :
    B.structureConstantsHeightAtMost (Q A c) := by
  obtain ⟨_, M, _, hM, hB⟩ := h
  exact fun i j k => height_mono (hB i j k) hM

theorem rankReduction_fromPairedModel : rankReduction_fromPairedModelStatement.{u,v} := by
  intro t c
  obtain ⟨C₁, pull₁⟩ := controlledObservable_pullback.{u,v,u,v,0} t c
  obtain ⟨C₂, pull₂⟩ := controlledObservable_pullback.{u,v,0,0,0} t c
  let cPull := max C₁ C₂
  obtain ⟨C₃, product⟩ := controlledObservable_mul_conj_coordinate.{u,v} cPull
  let cDesc := max c C₃
  obtain ⟨C, descend⟩ := descendInvariant.{u,v} t cDesc
  refine ⟨C, ?_⟩
  intro A hA N d X B₁ D b q G hD s W L P l η ηplus ξ hl hr hη hξ hLW hPW hp
    hX hG J e Y B φ f₁ f₂ h₁ h₂ hY _hι hx₁ hx₂ hLayers hmat₁ hmat₂
    u₀ v₀ m F Θ hu hv hcoeff hF hΘ hFc hΘc j
  have hLift (i : Fin (t + 1)) (hi : 0 < i.val) :
      ∃ z ∈ lieLayerSpace Y.toFilteredLieGroup i, φ z = (u₀.coefficient i, v₀.coefficient i) := by
    have hm := hcoeff i hi
    rw [← hLayers i hi] at hm
    exact hm
  obtain ⟨p, heval⟩ := liftPairedTrajectory X G.space Y u₀ v₀ φ f₁ f₂ hx₁ hx₂ hu hv hLift
  let L₁ := (LinearMap.fst ℝ N.Algebra G.group.Algebra).comp φ.toLinearMap
  let L₂ := (LinearMap.snd ℝ N.Algebra G.group.Algebra).comp φ.toLinearMap
  have hFpull := pull₁ A hA B₁ B f₁ L₁ h₁ hx₁ (filtration_nilpotent X.toFilteredLieGroup)
    hX.1 hY.1 (model_bracket_bound hX) hmat₁ F hFc
  have hΘpull := pull₂ A hA G.basis B f₂ L₂ h₂ hx₂ (filtration_nilpotent G.space.toFilteredLieGroup)
    hG.1 hY.1 (model_bracket_bound hG) hmat₂ Θ hΘc.2
  have ho := product A hA B _ _
    (controlledObservable_mono hA (le_max_left C₁ C₂) hFpull)
    (controlledObservable_mono hA (le_max_right C₁ C₂) hΘpull) j
  have hz (z : J.Algebra) (hz : z ∈ lastBracketSpace Y.toFilteredLieGroup l) :
      ∃ (z₁ : lastBracketSpace X.toFilteredLieGroup l)
        (z₂ : lieLayerSpace G.space.toFilteredLieGroup t),
        f₁ (J.exp z) = N.exp z₁ ∧ f₂ (J.exp z) = G.group.exp z₂ ∧ η z₁ = ξ z₂ := by
    have hφ (i : ℕ) (hi : 0 < i) (x : J.Algebra) (hx : x ∈ lieLayerSpace Y.toFilteredLieGroup i) :
        φ x ∈ generatedBracketSpan (pairedGenerators G hD s W L P) 1 i := by
      rw [← hLayers i hi]
      exact Submodule.mem_map_of_mem hx
    have hspan := map_lastBracketSpace_le_generated Y.toFilteredLieGroup φ _ hφ
      (Submodule.mem_map_of_mem hz : φ z ∈ (lastBracketSpace Y.toFilteredLieGroup l).map φ.toLinearMap)
    obtain ⟨hfst, hsnd⟩ := InvTagModelAlgebra.pairedSpan_top_projections G hD s W L P hr hspan
    have hfreq := InvTagModelAlgebra.pairedSpan_frequency G hD s W L P η ηplus hl hr hη hLW hPW hp hspan
    refine ⟨⟨_, hfst⟩, ⟨_, hsnd⟩, hx₁ z, hx₂ z, ?_⟩
    rw [← hη, hξ]
    change ηplus (φ z).1 - ηplus (evaluate D (gridModelCoordinates G (φ z).2)) = 0 at hfreq
    exact sub_eq_zero.mp hfreq
  have hi := pairedObservable_invariant X G.space Y F Θ η ξ hF hΘ f₁ f₂ h₁ h₂ hz j
  obtain ⟨R, hR, hr', hval⟩ := descend A hA J e Y B l p _ hl
    (hY.1.trans (power_mono hA (le_max_left c C₃)))
    (fun i j k => height_mono (model_bracket_bound hY i j k) (Q_mono hA (le_max_left c C₃)))
    (controlledObservable_mono hA (le_max_right c C₃) ho) hi
  refine ⟨R, hR, hr', fun n => ?_⟩
  rw [hval]
  change F (QuotientGroup.mk (f₁ (p.eval Y n))) *
    conjugate (Θ (QuotientGroup.mk (f₂ (p.eval Y n))) j) = _
  rw [(heval n).1, (heval n).2] <;> rfl

end

end LocalUniformity.InvTagModelDescent
