import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPairObservable
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPairCentralQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPairModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPairCentralQuotient
open scoped BigOperators

namespace LocalUniformity.InvPairObservable

open InvPairSpec InvPolySpec InvSizeSpec
open scoped LocalUniformity.BchPolynomialSpec

noncomputable section

universe u v

open private law_of_lie_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

theorem pairTrajectory_test {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} (p : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup r)
    (F : M.Quotient → ℂ) (h x : Point r) (a γ : N.G) (hγ : γ ∈ M.lattice) :
    let z := pairTrajectory p h a γ (realPoint x)
    F (QuotientGroup.mk (a * z.1)) * star (F (QuotientGroup.mk z.2)) =
      correlation (fun y => F (QuotientGroup.mk (p.eval (realPoint y)))) h x := by
  have hleft : a * (pairTrajectory p h a γ (realPoint x)).1 =
      p.eval (realPoint (x + h)) * γ⁻¹ := by
    change a * (a⁻¹ * p.eval (realPoint x + realPoint h) * γ⁻¹) = _
    rw [show realPoint x + realPoint h = realPoint (x + h) by
      ext i
      simp [realPoint]]
    group
  dsimp only
  rw [hleft, QuotientGroup.mk_mul_of_mem _ (M.lattice.inv_mem hγ)]
  rfl

private theorem exp_commute_of_lie {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) {z w : N.Algebra} (h : ⁅z, w⁆ = 0) :
    Commute (N.exp z) (N.exp w) := by
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have h' : ⁅w, z⁆ = 0 := by rw [← lie_skew, h, neg_zero]
  change N.exp z * N.exp w = N.exp w * N.exp z
  rw [← BchPolynomial.exponential N s hs, ← BchPolynomial.exponential N s hs,
    law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality hs' h,
    law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality hs' h', add_comm]

private theorem phase_norm (x : ℝ) : ‖additivePhase x‖ = 1 := by
  unfold additivePhase
  rw [Complex.norm_exp]
  simp

private theorem pairObservable_central {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    {M : FilteredNilmanifold N k} (hs : N.lowerCentral (s + 1) = ⊥)
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ} {F : M.Quotient → ℂ}
    (hF : HasVerticalFrequency M η F) (a : N.G) (z : N.G × N.G)
    (u v : (N.lowerCentral s).toSubmodule) (huv : η (u - v) = 0) :
    F (QuotientGroup.mk (a * (z.1 * N.exp u.val))) *
        star (F (QuotientGroup.mk (z.2 * N.exp v.val))) =
      F (QuotientGroup.mk (a * z.1)) * star (F (QuotientGroup.mk z.2)) := by
  have hm (w : (N.lowerCentral s).toSubmodule) (g : N.G) :
      N.exp w.val * g = g * N.exp w.val := by
    rw [← (LocalUniformity.Bch.diffeomorphism N).2.1 g]
    exact exp_commute_of_lie hs (hF.1 w (N.log g))
  rw [← mul_assoc, ← hm u (a * z.1), ← hm v z.2]
  have hphase (w : (N.lowerCentral s).toSubmodule) (g : N.G) :
      F (QuotientGroup.mk (N.exp w.val * g)) = additivePhase (η w) * F (QuotientGroup.mk g) :=
    hF.2.2 w (QuotientGroup.mk g)
  rw [hphase, hphase]
  have heq : η u = η v := sub_eq_zero.mp (by simpa only [map_sub] using huv)
  rw [heq, star_mul']
  have hunit := Complex.mul_conj (additivePhase (η v))
  have habs : Complex.normSq (additivePhase (η v)) = 1 := by
    rw [← Complex.sq_norm, phase_norm, one_pow]
  rw [habs, Complex.ofReal_one] at hunit
  calc
    _ = (additivePhase (η v) * star (additivePhase (η v))) *
        (F (QuotientGroup.mk (a * z.1)) * star (F (QuotientGroup.mk z.2))) := by ring
    _ = _ := by rw [show additivePhase (η v) * star (additivePhase (η v)) = 1 from hunit, one_mul]

/-- If the kernel elements lift to the exponential of the specified central
kernel, the product test descends through the quotient of the actual lattice. -/
theorem descend_pairObservable {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    {M : FilteredNilmanifold N k} (hs : N.lowerCentral (s + 1) = ⊥)
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ} {F : M.Quotient → ℂ}
    (hF : HasVerticalFrequency M η F) {G R : Type v} [Group G] [Group R]
    (f : G →* N.G × N.G) (q : G →* R) (hq : Function.Surjective q)
    (Γ : Subgroup G) (hΓ : Γ ≤ (productLattice M).comap f)
    (hker : ∀ z ∈ q.ker, ∃ u v : (N.lowerCentral s).toSubmodule,
      f z = (N.exp u.val, N.exp v.val) ∧ η (u - v) = 0) (a : N.G) :
    ∃ H : R ⧸ Γ.map q → ℂ, ∀ z : G,
      H (QuotientGroup.mk (q z)) =
        F (QuotientGroup.mk (a * (f z).1)) * star (F (QuotientGroup.mk (f z).2)) := by
  let test (z : G) := F (QuotientGroup.mk (a * (f z).1)) * star (F (QuotientGroup.mk (f z).2))
  let π (z : G) : R ⧸ Γ.map q := QuotientGroup.mk (q z)
  have hπ : Function.Surjective π := (QuotientGroup.mk_surjective (s := Γ.map q)).comp hq
  have hconst (x y : G) (he : π x = π y) : test x = test y := by
    have hyx : q (x⁻¹ * y) ∈ Γ.map q := by simpa [π] using QuotientGroup.eq.mp he
    obtain ⟨g, hg, hgq⟩ := hyx
    let z := x⁻¹ * y * g⁻¹
    have hz : z ∈ q.ker := by simp [z, hgq]
    obtain ⟨u, v, hzexp, huv⟩ := hker z hz
    have hright : test (x * z * g) = test (x * z) := by
      have hg' : f g ∈ productLattice M := hΓ hg
      obtain ⟨h₁, h₂⟩ := Subgroup.mem_prod.mp hg'
      simp only [test, map_mul, Prod.fst_mul, Prod.snd_mul, ← mul_assoc]
      rw [QuotientGroup.mk_mul_of_mem _ h₁, QuotientGroup.mk_mul_of_mem _ h₂]
    have hcenter : test (x * z) = test x := by
      simp only [test, map_mul, hzexp, Prod.fst_mul, Prod.snd_mul]
      exact pairObservable_central hs hF a (f x) u v huv
    have hy : y = x * z * g := by dsimp [z]; group
    rw [hy, hright, hcenter]
  exact ⟨fun w => test (Function.surjInv hπ w), fun z =>
    hconst _ _ (Function.rightInverse_surjInv hπ (π z))⟩

theorem projectAdaptedPolynomial {P R : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {X : FilteredLieGroup P k} {Y : FilteredLieGroup R k}
    (q : P.G →* R.G) (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    (hexp : ∀ z, q (P.exp z) = R.exp (L z))
    (hY : ∀ i, Y.layer i = (X.layer i).map q)
    (p : AdaptedPolynomial X r) : IsAdapted Y (fun x => q (p.eval x)) := by
  refine ⟨⟨fun j => L (p.coefficient j), fun j => ?_⟩, ?_⟩
  · change R.exp (L (p.coefficient j)) ∈ Y.layer _
    rw [← hexp, hY]
    exact Subgroup.mem_map_of_mem _ (p.mem_layer j)
  · funext x
    simp only [AdaptedPolynomial.eval, hexp, AdaptedPolynomial.logPolynomial, map_sum, map_smul]

private theorem lift_pairKernel {N P R : NilpotentLieGroup.{u,v}} {s : ℕ}
    {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)} (U : Subgroup (N.G × N.G))
    (f : P.G ≃* U) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (q : P.G →* R.G) (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ}
    (he : ∀ z, (f (P.exp z)).val = (N.exp (l z).val.1, N.exp (l z).val.2))
    (hq : ∀ z, q (P.exp z) = R.exp (L z))
    (hL : ∀ z, L z = 0 ↔ (l z).val ∈ centralKernel N s η)
    (z : P.G) (hz : z ∈ q.ker) :
    ∃ a b : (N.lowerCentral s).toSubmodule, (f z).val = (N.exp a, N.exp b) ∧ η (a - b) = 0 := by
  obtain ⟨x, rfl⟩ := (LocalUniformity.Bch.diffeomorphism P).2.1.surjective z
  have hg : R.exp (L x) = R.exp 0 := by
    rw [← hq, (ExpDerivative.exponential R).1.1]
    exact hz
  obtain ⟨a, b, hl, hη⟩ := (hL x).mp ((LocalUniformity.Bch.diffeomorphism R).1.injective hg)
  exact ⟨a, b, by rw [he, hl], hη⟩

private theorem phase_sub (a b : ℝ) :
    additivePhase (a - b) = additivePhase a * star (additivePhase b) := by
  unfold additivePhase
  rw [show star (Complex.exp (↑(2 * Real.pi * b) * Complex.I)) =
      Complex.exp (-(↑(2 * Real.pi * b) * Complex.I)) by
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj]
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]]
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem exp_add_of_lie {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) {x y : N.Algebra} (hxy : ⁅x, y⁆ = 0) :
    N.exp (x + y) = N.exp x * N.exp y := by
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  rw [← law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality hs' hxy]
  exact BchPolynomial.exponential N s hs _ _

/-- The descended test has an integral character on the image of both central
terms. Integrality uses the actual image lattice, including lifts that may have
an arbitrary component in the central kernel. -/
theorem descendedPairFrequency {N P R : NilpotentLieGroup.{u,v}} {k s : ℕ}
    {M : FilteredNilmanifold N k} {X : FilteredNilmanifold P k}
    {Y : FilteredNilmanifold R k} {U : Subgroup (N.G × N.G)}
    {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)}
    (f : P.G ≃* U) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (q : P.G →* R.G) (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    (hs : N.lowerCentral (s + 1) = ⊥) (hq : Function.Surjective q)
    (hLs : Function.Surjective L)
    (he : ∀ z, (f (P.exp z)).val = (N.exp (l z).val.1, N.exp (l z).val.2))
    (hqexp : ∀ z, q (P.exp z) = R.exp (L z))
    (hΓ : X.lattice.map f.toMonoidHom = (productLattice M).subgroupOf U)
    (hΛ : Y.lattice = X.lattice.map q)
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ}
    {F : M.Quotient → ℂ} (hF : HasVerticalFrequency M η F)
    (hL : ∀ z, L z = 0 ↔ (l z).val ∈ centralKernel N s η)
    {T : Submodule ℝ R.Algebra} {ξ : T →ₗ[ℝ] ℝ}
    (hT : (T : Set R.Algebra) = {w | ∃ z : P.Algebra,
      (l z).val.1 ∈ (N.lowerCentral s).toSubmodule ∧
      (l z).val.2 ∈ (N.lowerCentral s).toSubmodule ∧ L z = w})
    (hξ : ∀ (z : P.Algebra) (a b : (N.lowerCentral s).toSubmodule) (hw : L z ∈ T),
      (l z).val = (a.val, b.val) → ξ ⟨L z, hw⟩ = η (a - b))
    (a : N.G) {H : Y.Quotient → ℂ}
    (hH : ∀ z, H (QuotientGroup.mk (q z)) =
      F (QuotientGroup.mk (a * (f z).val.1)) * star (F (QuotientGroup.mk (f z).val.2))) :
    HasVerticalFrequency Y ξ H := by
  have hlift (w : T) : ∃ z : P.Algebra, ∃ u v : (N.lowerCentral s).toSubmodule,
      L z = w.val ∧ (l z).val = (u.val, v.val) ∧ ξ w = η (u - v) := by
    have hw := w.property
    change w.val ∈ (T : Set R.Algebra) at hw
    rw [hT] at hw
    obtain ⟨z, hu, hv, hz⟩ := hw
    refine ⟨z, ⟨_, hu⟩, ⟨_, hv⟩, hz, rfl, ?_⟩
    have hzT : L z ∈ T := hz.symm ▸ w.property
    exact (congrArg ξ (show (⟨L z, hzT⟩ : T) = w from Subtype.ext hz)).symm.trans
      (hξ z ⟨_, hu⟩ ⟨_, hv⟩ hzT rfl)
  constructor
  · intro w y
    obtain ⟨z, u, v, hz, hz', _⟩ := hlift w
    obtain ⟨x, rfl⟩ := hLs y
    rw [← hz, ← LieHom.map_lie]
    suffices ⁅z, x⁆ = 0 by rw [this, map_zero]
    apply l.injective
    change l ⁅z, x⁆ = l 0
    rw [LieEquiv.map_lie, map_zero]
    apply Subtype.ext
    change ⁅(l z).val, (l x).val⁆ = 0
    rw [hz']
    exact Prod.ext (hF.1 u _) (hF.1 v _)
  constructor
  · intro w hw
    obtain ⟨z, u, v, hz, hz', hfreq⟩ := hlift w
    have hmem : q (P.exp z) ∈ X.lattice.map q := by rwa [hqexp, hz, ← hΛ]
    obtain ⟨γ, hγ, hγq⟩ := hmem
    let x := (P.exp z)⁻¹ * γ
    have hx : x ∈ q.ker := by simp [x, hγq]
    obtain ⟨b₁, b₂, hxpair, hker⟩ := lift_pairKernel U f l q L he hqexp hL x hx
    have hγeq : γ = P.exp z * x := by dsimp [x]; group
    have hlattice : (f γ).val ∈ productLattice M := by
      have hg : f γ ∈ X.lattice.map f.toMonoidHom := Subgroup.mem_map_of_mem _ hγ
      rw [hΓ] at hg
      exact hg
    have hexps : (f γ).val = (N.exp (u + b₁).val, N.exp (v + b₂).val) := by
      rw [hγeq, map_mul, Subgroup.coe_mul, he, hz', hxpair]
      exact Prod.ext (exp_add_of_lie hs (hF.1 u _)).symm
        (exp_add_of_lie hs (hF.1 v _)).symm
    obtain ⟨hu, hv⟩ := Subgroup.mem_prod.mp (hexps ▸ hlattice)
    obtain ⟨n₁, hn₁⟩ := hF.2.1 (u + b₁) hu
    obtain ⟨n₂, hn₂⟩ := hF.2.1 (v + b₂) hv
    refine ⟨n₁ - n₂, ?_⟩
    simp only [hfreq, Int.cast_sub, ← hn₁, ← hn₂, map_sub, map_add] at *
    linarith
  · intro w y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g, rfl⟩ := hq x
    obtain ⟨z, u, v, hz, hz', hfreq⟩ := hlift w
    change H (QuotientGroup.mk (R.exp w.val * q g)) = _
    rw [← hz, ← hqexp, ← map_mul, hH, hH, map_mul, Subgroup.coe_mul, he, hz']
    have hcomm : a * N.exp u.val = N.exp u.val * a := by
      rw [← (LocalUniformity.Bch.diffeomorphism N).2.1 a]
      exact (exp_commute_of_lie hs (hF.1 u (N.log a))).eq.symm
    simp only [Prod.fst_mul, Prod.snd_mul]
    rw [← mul_assoc, hcomm, mul_assoc]
    have hphase (w : (N.lowerCentral s).toSubmodule) (g : N.G) :
        F (QuotientGroup.mk (N.exp w.val * g)) = additivePhase (η w) * F (QuotientGroup.mk g) :=
      hF.2.2 w (QuotientGroup.mk g)
    rw [hphase, hphase, hfreq, map_sub, phase_sub, star_mul']
    ring

open private chainDistance_comm chainDistance_mul_le chainDistance_self quotientDistance_approx quotientDistance_nonneg
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

/-- A bound on the lifted basis directions suffices to transport a scalar
Lipschitz bound through the quotient. The section is used on the factors of
each ordered step and does not need to be a group homomorphism. -/
theorem quotientLipschitz_of_radialSection {P R : NilpotentLieGroup.{u,v}} {k d e : ℕ}
    {X : FilteredNilmanifold P k} {Y : FilteredNilmanifold R k}
    (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e)
    (q : P.G →* R.G) (J : R.Algebra →ₗ[ℝ] P.Algebra)
    (hq : Function.Surjective q)
    (hJ : ∀ z, q (P.exp (J z)) = R.exp z)
    (K L : ℝ) (hK : 0 ≤ K) (hL : 0 < L)
    (hradial : ∀ i : Fin e, ∀ t : ℝ,
      B.chainDistance 1 (P.exp (t • J (E.basis i))) ≤ K * |t|)
    (H : Y.Quotient → ℂ)
    (hH : ∀ x y : P.G, ‖H (QuotientGroup.mk (q x)) - H (QuotientGroup.mk (q y))‖
      ≤ L * B.chainDistance x y) :
    ∀ x y, ‖H x - H y‖ ≤ (L * ((e : ℝ) * K)) * E.quotientDistance x y := by
  let D := L * ((e : ℝ) * K)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let H₀ (x : R.G) := H (QuotientGroup.mk x)
  have hordered (x y : R.G) :
      ‖H₀ x - H₀ y‖ ≤ D * ‖E.orderedChart (y * x⁻¹)‖ := by
    let v := y * x⁻¹
    let w := E.orderedChart v
    let g := orderedExponential (fun i => J (E.basis i)) w
    have hgv : q g = v := by
      unfold g orderedExponential
      rw [map_list_prod, List.map_ofFn]
      have heq : (⇑q ∘ fun j : Fin e => P.exp (w j • J (E.basis j))) =
          fun j => R.exp (w j • E.basis j) := by
        funext j
        exact (congrArg (fun z => q (P.exp z)) (J.map_smul (w j) (E.basis j)).symm).trans (hJ _)
      rw [heq]
      exact E.orderedChart.symm_apply_apply v
    have hl (is : List (Fin e)) :
        B.chainDistance 1 (is.map (fun i => P.exp (w i • J (E.basis i)))).prod ≤
          (is.length : ℝ) * (K * ‖w‖) := by
      induction is with
      | nil => simp [chainDistance_self]
      | cons i is ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
        exact (chainDistance_mul_le B _ _).trans (add_le_add ((hradial i _).trans
          (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i) hK)) ih)
    have hg : B.chainDistance 1 g ≤ (e : ℝ) * (K * ‖w‖) := by
      simpa [g, orderedExponential, List.ofFn_eq_map] using hl (List.finRange e)
    obtain ⟨z, hz⟩ := hq x
    have hz' : q (g * z) = y := by rw [map_mul, hgv, hz]; dsimp [v]; group
    have hh := hH z (g * z)
    have hdr := ChainMetric.chainDistance_mul_right B 1 g z
    rw [one_mul] at hdr
    rw [hz, hz', hdr] at hh
    exact hh.trans (by simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_left hg hL.le)
  have hstep (x y : R.G) : ‖H₀ x - H₀ y‖ ≤ D * E.stepCost x y := by
    rw [AdaptedIntegralBasis.stepCost, mul_min_of_nonneg _ _ hD]
    exact le_min (by rw [norm_sub_rev]; exact hordered y x) (hordered x y)
  have hchain (vs : List R.G) (x y : R.G) : ‖H₀ x - H₀ y‖ ≤ D * E.chainCost x vs y := by
    induction vs generalizing x with
    | nil => exact hstep x y
    | cons z vs ih =>
      calc
        _ = ‖(H₀ x - H₀ z) + (H₀ z - H₀ y)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by
          simpa only [AdaptedIntegralBasis.chainCost, mul_add] using add_le_add (hstep x z) (ih z)
  have hg (x y : R.G) : ‖H₀ x - H₀ y‖ ≤ D * E.chainDistance x y := by
    by_cases h : D = 0
    · simpa [h] using hstep x y
    have hp : 0 < D := lt_of_le_of_ne hD (Ne.symm h)
    apply (div_le_iff₀ hp).mp ?_ |>.trans_eq (mul_comm _ _)
    exact le_ciInf (fun vs => (div_le_iff₀ hp).mpr ((hchain vs x y).trans_eq (mul_comm _ _)))
  intro x y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  change ‖H₀ x - H₀ y‖ ≤ D * E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y)
  by_cases h : D = 0
  · simpa [h] using hg x y
  have hp := lt_of_le_of_ne hD (Ne.symm h)
  by_contra! hb
  have hlt : E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) <
      ‖H₀ x - H₀ y‖ / D := (lt_div_iff₀ hp).mpr (by simpa [mul_comm] using hb)
  obtain ⟨γ, hγ⟩ := quotientDistance_approx E x y _ hlt
  have hh := hg x (y * γ)
  have hy : H₀ (y * γ) = H₀ y := by
    dsimp [H₀]
    rw [QuotientGroup.mk_mul_of_mem _ γ.property]
  rw [hy] at hh
  exact ((lt_div_iff₀ hp).mp hγ).not_ge (by simpa [mul_comm] using hh)

open private chainDistance_le_stepCost quotientDistance_le chainDistance_nonneg
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem abs_le_of_entryHeight {x H : ℝ} (h : RationalEntryHeightAtMost x H) :
    |x| ≤ H := by
  obtain ⟨a, rfl, ha⟩ := h
  have hd : (1 : ℝ) ≤ (a.den : ℝ) := by exact_mod_cast a.pos
  calc
    |(a : ℝ)| = (a.num.natAbs : ℝ) / (a.den : ℝ) := by
      rw [Rat.cast_def, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (a.den : ℝ) from Nat.cast_nonneg _), ← Int.cast_abs,
        ← Int.natCast_natAbs, Int.cast_natCast]
    _ ≤ (a.num.natAbs : ℝ) := div_le_self (Nat.cast_nonneg _) hd
    _ ≤ H := (Nat.cast_le.mpr (le_max_left _ _)).trans ha

private theorem norm_basisCoords_le {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (z : N.Algebra) {H : ℝ}
    (hH : 0 ≤ H) (h : ∀ j, RationalEntryHeightAtMost (B.repr z j) H) :
    ‖B.equivFun z‖ ≤ H :=
  (pi_norm_le_iff_of_nonneg hH).mpr fun j => by
    simpa only [Module.Basis.equivFun_apply, Real.norm_eq_abs] using abs_le_of_entryHeight (h j)

private theorem opNorm_le_of_basisColumns {e d : ℕ}
    (F : (Fin e → ℝ) →L[ℝ] (Fin d → ℝ)) (H : ℝ) (hH : 0 ≤ H)
    (h : ∀ i, ‖F (Pi.single i 1)‖ ≤ H) : ‖F‖ ≤ (e : ℝ) * H := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hz : (∑ i : Fin e, z i • Pi.single i (1 : ℝ)) = z := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [← hz]
  rw [map_sum]
  calc
    _ ≤ ∑ i : Fin e, ‖F (z i • Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin e, H * ‖z‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, norm_smul, mul_comm H]
      exact mul_le_mul (norm_le_pi_norm z i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

private theorem radialBound {P : NilpotentLieGroup.{u,v}} {k e : ℕ}
    {X : FilteredNilmanifold P k} (BX : AdaptedIntegralBasis X e)
    (z : P.Algebra) {H K : ℝ} (hH : 0 < H) (hK : 0 ≤ K)
    (hz : ‖BX.basis.equivFun z‖ ≤ H)
    (hstep : ∀ g : P.G, ‖ChartSpec.logCoords BX.basis g‖ ≤ 1 →
      BX.stepCost 1 g ≤ K * ‖ChartSpec.logCoords BX.basis g‖)
    (r : ℝ) : BX.chainDistance 1 (P.exp (r • z)) ≤ (K * H) * |r| := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|r| * H)
  have hn' : (0 : ℝ) < n := (mul_nonneg (abs_nonneg _) hH.le).trans_lt hn
  let t := r / (n : ℝ)
  have ht : |t| * H ≤ 1 := by
    rw [show |t| = |r| / n by simp [t, abs_div, abs_of_pos hn'], div_mul_eq_mul_div,
      div_le_one hn']
    exact hn.le
  have hnorm : ‖ChartSpec.logCoords BX.basis (P.exp (t • z))‖ ≤ |t| * H := by
    change ‖BX.basis.equivFun (P.log (P.exp (t • z)))‖ ≤ _
    rw [(Bch.diffeomorphism P).1 _, map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  let g := P.exp (t • z)
  have hg : BX.chainDistance 1 g ≤ (K * H) * |t| := by
    calc
      _ ≤ BX.stepCost 1 g := chainDistance_le_stepCost BX _ _
      _ ≤ K * ‖ChartSpec.logCoords BX.basis g‖ := hstep g (hnorm.trans ht)
      _ ≤ _ := by
        rw [mul_assoc, mul_comm H]
        exact mul_le_mul_of_nonneg_left hnorm hK
  have h_exp (m : ℕ) : P.exp (((m : ℝ) * t) • z) = g ^ m := by
    induction m with
    | zero => simp [(ExpDerivative.exponential P).1.1]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, (ExpDerivative.oneParameter P z).2, ih, pow_succ]
  have h_pow (m : ℕ) : BX.chainDistance 1 (g ^ m) ≤ (m : ℝ) * ((K * H) * |t|) := by
    induction m with
    | zero => simp [chainDistance_self]
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (chainDistance_mul_le BX ..).trans (add_le_add ih hg)
  have he := h_exp n
  rw [show (n : ℝ) * t = r by dsimp [t]; field_simp] at he
  rw [he]
  calc
    _ ≤ (n : ℝ) * ((K * H) * |t|) := h_pow n
    _ = _ := by dsimp [t]; rw [abs_div, abs_of_pos hn']; field_simp

private theorem productDifference {a b c d : ℂ} {W U V : ℝ}
    (ha : ‖a‖ ≤ W) (hd : ‖d‖ ≤ W) (hU : 0 ≤ U) (_hV : 0 ≤ V)
    (h₁ : ‖a - b‖ ≤ U) (h₂ : ‖c - d‖ ≤ V) :
    ‖a * star c - b * star d‖ ≤ W * (U + V) := by
  have hW := (norm_nonneg a).trans ha
  calc
    _ = ‖a * star (c - d) + (a - b) * star d‖ := by rw [star_sub]; congr 1; ring
    _ ≤ ‖a‖ * ‖c - d‖ + ‖a - b‖ * ‖d‖ := by
      simpa only [norm_mul, norm_star] using norm_add_le (a * star (c - d)) ((a - b) * star d)
    _ ≤ _ := by
      rw [mul_add, mul_comm W U, add_comm (U * W)]
      exact add_le_add (mul_le_mul ha h₂ (norm_nonneg _) hW) (mul_le_mul h₁ hd (norm_nonneg _) hU)

private theorem height_mono {x H K : ℝ} (h : H ≤ K) :
    RationalEntryHeightAtMost x H → RationalEntryHeightAtMost x K :=
  fun ⟨z, hz, hb⟩ => ⟨z, hz, hb.trans h⟩

private theorem one_le_Q (A : ℝ) (C : ℕ) (hA : 2 ≤ A) : 1 ≤ Q A C :=
  Real.one_le_exp (pow_nonneg (by linarith) _)

private theorem square_Q_le (A : ℝ) (C : ℕ) (hA : 2 ≤ A) :
    Q A C ^ 2 ≤ Q A (C + 1) := by
  unfold Q power
  rw [pow_two, ← Real.exp_add, Real.exp_le_exp, pow_succ]
  nlinarith [pow_nonneg (show 0 ≤ A by linarith) C]

private theorem power_le_Q (A : ℝ) (C : ℕ) : power A C ≤ Q A C :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

set_option maxHeartbeats 1200000 in
theorem observable_conditional
    (quotient : InvPairCentralQuotientSpec.quotientStatement.{u,v}) :
    InvPairObservableSpec.observableStatement.{u,v} := by
  classical
  change InvPairSpec.geometryStatement.{u,v}
  intro k r C
  obtain ⟨C₁, model⟩ := InvPairModel.model.{u,v} k r C
  obtain ⟨C₂, centralQuotient⟩ := quotient k (max C C₁)
  let C₀ := max (max C C₁) C₂
  choose bstep step using fun j : Fin (k + 1) => ChainMetric.singleStep.{u,v} j.val k
  choose bmap comparison using fun j : Fin (k + 1) =>
    ChainMetric.lieMapComparison.{u,v} j.val j.val k k
  choose btrans translation using fun j : Fin (k + 1) => ChainMetric.translationComparison.{u,v} j.val k
  choose Estep hEstep using fun j : Fin (k + 1) => Grids.budget.2.2 (bstep j) (C₀ + 1) (C₀ + 3)
  choose Emap hEmap using fun j : Fin (k + 1) => Grids.budget.2.2 (bmap j) (C₀ + 1) (C₀ + 3)
  choose Etrans hEtrans using fun j : Fin (k + 1) => Grids.budget.2.2 (btrans j) (C₀ + 1) (C₀ + 3)
  let E := max (C₀ + 3) (max (Finset.univ.sup Estep)
    (max (Finset.univ.sup Emap) (Finset.univ.sup Etrans)))
  let D := E + 4
  refine ⟨D, ?_⟩
  intro A N d s M B hA hd hs hN hB p η F hp hcoef hη hηnorm hF hFnorm
  have hsk := InvPairModel.class_le_degree_of_frequency M (by omega : 0 < s) η hη
  let j : Fin (k + 1) := ⟨s, by omega⟩
  have hmono {a b : ℕ} (h : a ≤ b) := InvSize.boundsMonotone A a b hA h
  have hCQ : C ≤ max C C₁ := le_max_left ..
  have hMQ : max C C₁ ≤ C₀ := le_max_left ..
  have hQ₀ : C₀ ≤ E := by dsimp [E]; omega
  have h₀D : C₀ ≤ D := by dsimp [D]; omega
  have h₁D : C₁ ≤ D := (le_max_right C C₁).trans (hMQ.trans h₀D)
  have h₂D : C₂ ≤ D := (le_max_right _ _).trans h₀D
  obtain ⟨S, U, P, X, e, BX, f, l, J₀, hS, hf, hfs, hP, he, hBX, hl, hJ₀, hJ₀eq,
    hfexp, hΓ, hXlayer, rep⟩ := model A N d s M B hA hd hs hN hB p η hp hcoef hη
  obtain ⟨I, m, b, R, Y, t, BY, q, L, J, T, ξ, _, _, _, _, hq, hqs, hLs, hR, _, ht,
    hBY, hLmat, hJmat, hJL, _, hqexp, hker, hΛ, hYlayer, hT, hξ, hξnorm⟩ :=
    centralQuotient A N P d e s M B X BX S l J₀ η hA
      (hd.trans (hmono hCQ).1) (he.trans (hmono (le_max_right C C₁)).1)
      hs hN hP (fun i j l => height_mono (hmono hCQ).2 (hB i j l))
      (fun i j l => height_mono (hmono (le_max_right C C₁)).2 (hBX i j l)) hS
      (fun j i => ⟨height_mono (hmono (le_max_right C C₁)).2 (hJ₀ j i).1,
        height_mono (hmono (le_max_right C C₁)).2 (hJ₀ j i).2⟩) hJ₀eq hη
      (fun z => (hηnorm z).trans (mul_le_mul_of_nonneg_right (hmono hCQ).2 (norm_nonneg _))) hF.2.1
  refine ⟨S, U, P, R, X, Y, e, t, BX, BY, f, l, q, L, T, ξ, hS, hf, hfs, hq, hqs, hLs,
    hP, hR, he.trans (hmono h₁D).1, ht.trans (hmono h₂D).1,
    (fun i j l => height_mono (hmono h₁D).2 (hBX i j l)),
    (fun i j l => height_mono (hmono h₂D).2 (hBY i j l)),
    (fun i j => ⟨height_mono (hmono h₁D).2 (hl i j).1, height_mono (hmono h₁D).2 (hl i j).2⟩),
    (fun i j => height_mono (hmono h₂D).2 (hLmat i j)), hfexp, hqexp, hker, hΓ, hΛ, hYlayer,
    hXlayer, hT, hξ,
    (fun z => (hξnorm z).trans (mul_le_mul_of_nonneg_right (hmono h₂D).2 (norm_nonneg _))), ?_⟩
  let H₀ := ⌊Q A C₀⌋₊
  let M₀ := (e + 1) * H₀ + 1
  let W := Q A E
  have hW : 1 ≤ W := one_le_Q _ _ hA
  have hQnonneg (c : ℕ) : 0 ≤ Q A c := zero_le_one.trans (one_le_Q _ _ hA)
  have hAone : 1 ≤ A := by linarith
  have hM₀ : 1 ≤ M₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hH₀prod : H₀ ≤ (e + 1) * H₀ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hH₀M : H₀ ≤ M₀ := hH₀prod.trans (Nat.le_succ _)
  have hMbound {x : ℝ} (hx : x ≤ Q A C₀) : x ≤ (M₀ : ℝ) := by
    refine hx.trans (le_of_lt ((Nat.lt_floor_add_one (Q A C₀)).trans_le ?_))
    exact_mod_cast (show H₀ + 1 ≤ M₀ from Nat.succ_le_succ hH₀prod)
  have hde : (e : ℝ) + d ≤ power A (C₀ + 1) := by
    have hd' := hd.trans (hmono (hCQ.trans hMQ)).1
    have he' := he.trans (hmono ((le_max_right C C₁).trans hMQ)).1
    unfold power at *
    rw [pow_succ]
    nlinarith [mul_nonneg (pow_nonneg (show 0 ≤ A by linarith) C₀) (show 0 ≤ A - 2 by linarith)]
  have hMsize : (M₀ : ℝ) ≤ Q A (C₀ + 3) := by
    have he' := he.trans (hmono ((le_max_right C C₁).trans hMQ)).1
    have hep : (e : ℝ) + 1 ≤ power A (C₀ + 1) := by
      have hpow : 1 ≤ A ^ C₀ := one_le_pow₀ hAone
      unfold ControlledCount power at he'
      unfold power
      rw [pow_succ]
      nlinarith [mul_nonneg (pow_nonneg (show 0 ≤ A by linarith) C₀) (show 0 ≤ A - 2 by linarith)]
    have hprod : (((e + 1) * H₀ : ℕ) : ℝ) ≤ Q A (C₀ + 2) := by
      refine le_trans ?_ (square_Q_le A (C₀ + 1) hA)
      push_cast
      rw [pow_two]
      exact mul_le_mul (hep.trans (power_le_Q ..))
        ((Nat.floor_le (hQnonneg C₀)).trans (hmono (by omega : C₀ ≤ C₀ + 1)).2)
        (Nat.cast_nonneg _) (hQnonneg (C₀ + 1))
    calc
      _ ≤ Q A (C₀ + 2) + 1 := by simpa only [M₀, Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_right hprod (1 : ℝ)
      _ ≤ Q A (C₀ + 2) ^ 2 := by
        have htwo : 2 ≤ Q A (C₀ + 2) := by
          have hpow : 1 ≤ power A (C₀ + 2) := one_le_pow₀ hAone
          have hh := Real.add_one_le_exp (power A (C₀ + 2))
          unfold Q
          linarith
        nlinarith [sq_nonneg (Q A (C₀ + 2) - 2)]
      _ ≤ _ := square_Q_le A (C₀ + 2) hA
  have hMW : (M₀ : ℝ) ≤ W := hMsize.trans (hmono (le_max_left .. : C₀ + 3 ≤ E)).2
  have hheight {x : ℝ} (hx : RationalEntryHeightAtMost x (Q A C₀)) :
      RationalEntryHeightAtMost x (M₀ : ℝ) := by
    obtain ⟨a, rfl, ha⟩ := hx
    refine ⟨a, rfl, ?_⟩
    exact_mod_cast ((Nat.le_floor_iff (hQnonneg C₀)).mpr ha).trans hH₀M
  have hB₀ : ChartSpec.RationalBasis B.basis M₀ :=
    fun i j l => hheight (height_mono (hmono (hCQ.trans hMQ)).2 (hB i j l))
  have hBX₀ : ChartSpec.RationalBasis BX.basis M₀ :=
    fun i j l => hheight (height_mono (hmono ((le_max_right C C₁).trans hMQ)).2 (hBX i j l))
  have hEstepE : Estep j ≤ E :=
    (Finset.le_sup (f := Estep) (Finset.mem_univ j)).trans (by dsimp [E]; omega)
  have hEmapE : Emap j ≤ E :=
    (Finset.le_sup (f := Emap) (Finset.mem_univ j)).trans (by dsimp [E]; omega)
  have hEtransE : Etrans j ≤ E :=
    (Finset.le_sup (f := Etrans) (Finset.mem_univ j)).trans (by dsimp [E]; omega)
  have hstepW : ChainMetricSpec.budget e M₀ (bstep j) ≤ W :=
    (hEstep j A e M₀ hA hM₀ ((le_add_of_nonneg_right (Nat.cast_nonneg d)).trans hde) hMsize).trans
      (hmono hEstepE).2
  have hmapW : ChainMetricSpec.budget (e + d) M₀ (bmap j) ≤ W :=
    (hEmap j A (e + d) M₀ hA hM₀ (by exact_mod_cast hde) hMsize).trans (hmono hEmapE).2
  have htransW : ChainMetricSpec.budget d M₀ (btrans j) ≤ W :=
    (hEtrans j A d M₀ hA hM₀ ((le_add_of_nonneg_left (Nat.cast_nonneg e)).trans hde) hMsize).trans
      (hmono hEtransE).2
  let f₀ : P.G →* N.G × N.G := U.subtype.comp f.toMonoidHom
  have hlat : X.lattice ≤ (productLattice M).comap f₀ := by
    intro z hz
    have hfz : f z ∈ X.lattice.map f.toMonoidHom := Subgroup.mem_map_of_mem _ hz
    rw [hΓ] at hfz
    exact hfz
  have hproj (g : (N.G × N.G) →* N.G)
      (φ : (N.Algebra × N.Algebra) →ₗ[ℝ] N.Algebra)
      (hg : ∀ z : N.Algebra × N.Algebra, g (N.exp z.1, N.exp z.2) = N.exp (φ z))
      (hφ : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (φ (l (BX.basis i)).val) j)
        (Q A C₁))
      (hgl : productLattice M ≤ M.lattice.comap g) :
      ∀ x y, B.chainDistance (g (f₀ x)) (g (f₀ y)) ≤ W * BX.chainDistance x y := by
    let Fₗ := B.basis.equivFun.toLinearMap.comp
      (φ.comp (S.toSubmodule.subtype.comp (l.toLinearEquiv.toLinearMap.comp
        BX.basis.equivFun.symm.toLinearMap)))
    let Fcoord := Fₗ.toContinuousLinearMap
    have hcols (i : Fin e) : ‖Fcoord (Pi.single i 1)‖ ≤ (H₀ : ℝ) := by
      have hsingle : BX.basis.equivFun.symm (Pi.single i 1) = BX.basis i := by
        apply BX.basis.equivFun.injective
        ext j
        simp [Module.Basis.equivFun_apply, Pi.single_apply, eq_comm]
      change ‖B.basis.equivFun (φ (l (BX.basis.equivFun.symm (Pi.single i 1))).val)‖ ≤ _
      rw [hsingle]
      apply norm_basisCoords_le B.basis _ (Nat.cast_nonneg _)
      intro j
      obtain ⟨a, ha, hb⟩ := hφ i j
      refine ⟨a, ha, ?_⟩
      have hab := (Nat.le_floor_iff (hQnonneg C₀)).mpr
        (hb.trans (hmono ((le_max_right C C₁).trans hMQ)).2)
      exact_mod_cast hab
    have hnorm : ‖Fcoord‖ ≤ (M₀ : ℝ) :=
      (opNorm_le_of_basisColumns Fcoord _ (Nat.cast_nonneg _) hcols).trans (by
        simp only [M₀, Nat.cast_add, Nat.cast_mul, Nat.cast_one]; nlinarith [show (0 : ℝ) ≤ H₀ by positivity])
    have hlog (x : P.G) : ChartSpec.logCoords B.basis ((g.comp f₀) x) =
        Fcoord (ChartSpec.logCoords BX.basis x) := by
      obtain ⟨z, rfl⟩ := (Bch.diffeomorphism P).2.1.surjective x
      change B.basis.equivFun (N.log (g (f (P.exp z)).val)) =
        Fcoord (BX.basis.equivFun (P.log (P.exp z)))
      rw [hfexp, hg, (Bch.diffeomorphism P).1 _, (Bch.diffeomorphism N).1 _]
      change _ = B.basis.equivFun (φ (l (BX.basis.equivFun.symm (BX.basis.equivFun z))).val)
      rw [LinearEquiv.symm_apply_apply]
    have hlat' : X.lattice ≤ M.lattice.comap (g.comp f₀) :=
      fun _ hx => hgl (hlat hx)
    have hp := (comparison j P N e d M₀ X M BX B hP hN hM₀ hBX₀ hB₀
      (g.comp f₀) Fcoord hnorm hlog hlat').1
    intro x y
    exact (hp x y).trans (mul_le_mul_of_nonneg_right hmapW (chainDistance_nonneg BX x y))
  have hf₁ := hproj (MonoidHom.fst N.G N.G) (LinearMap.fst ℝ N.Algebra N.Algebra)
    (fun _ => rfl) (fun i j => (hl i j).1) (fun _ hz => (Subgroup.mem_prod.mp hz).1)
  have hf₂ := hproj (MonoidHom.snd N.G N.G) (LinearMap.snd ℝ N.Algebra N.Algebra)
    (fun _ => rfl) (fun i j => (hl i j).2) (fun _ hz => (Subgroup.mem_prod.mp hz).2)
  have hsection z : q (P.exp (J z)) = R.exp z := by rw [hqexp, hJL z]
  have hradial (i : Fin t) (r : ℝ) :
      BX.chainDistance 1 (P.exp (r • J (BY.basis i))) ≤ (W * W) * |r| := by
    apply radialBound BX _ (lt_of_lt_of_le zero_lt_one hW) (zero_le_one.trans hW)
    · exact (norm_basisCoords_le BX.basis _ (Nat.cast_nonneg _)
        (fun j => hheight (height_mono (hmono (le_max_right _ _ : C₂ ≤ C₀)).2 (hJmat i j)))).trans hMW
    · intro g hg
      exact (step j P e M₀ X BX hP hM₀ hBX₀ g hg).trans
        (mul_le_mul_of_nonneg_right hstepW (norm_nonneg _))
  intro h
  obtain ⟨a, γ, gₕ, ha, hγ, hpg, hab, haf, hg0, hgtraj⟩ := rep h
  obtain ⟨H, hH⟩ := descend_pairObservable hN hF f₀ q hqs X.lattice hlat
    (lift_pairKernel U f l q L hfexp hqexp hker) a
  let H' : Y.Quotient → ℂ := fun x => H (cast (congrArg (fun K : Subgroup R.G => R.G ⧸ K) hΛ) x)
  have hH' (z : P.G) : H' (QuotientGroup.mk (q z)) =
      F (QuotientGroup.mk (a * (f z).val.1)) * star (F (QuotientGroup.mk (f z).val.2)) := by
    have hcast {K K' : Subgroup R.G} (h : K = K') (g : R.G) :
        cast (congrArg (fun K : Subgroup R.G => R.G ⧸ K) h) (QuotientGroup.mk g) =
          QuotientGroup.mk g := by cases h; rfl
    unfold H'
    rw [hcast hΛ]
    exact hH z
  refine ⟨a, γ, gₕ, H', ha, hγ, hpg, hab.trans (hmono h₁D).2, haf, hg0, hgtraj,
    projectAdaptedPolynomial q L hqexp hYlayer gₕ,
    descendedPairFrequency f l q L hN hqs hLs hfexp hqexp hΓ hΛ hF hker hT hξ a hH',
    ?_, hH'⟩
  have hFsup (x) : ‖F x‖ ≤ W := (hFnorm.1 x).trans (hmono (hCQ.trans (hMQ.trans hQ₀))).2
  have hFlip (x y : N.G) : ‖F (QuotientGroup.mk x) - F (QuotientGroup.mk y)‖ ≤
      W * B.chainDistance x y := by
    refine (hFnorm.2 _ _).trans ?_
    exact mul_le_mul ((hmono (hCQ.trans (hMQ.trans hQ₀))).2) (quotientDistance_le B x y)
      (quotientDistance_nonneg B _ _) (zero_le_one.trans hW)
  have htrans := (translation j N d M₀ M B hN hM₀ hB₀ a
    (hMbound (hab.trans (hmono ((le_max_right C C₁).trans hMQ)).2))).1
  have hprodLip (x y : P.G) :
      ‖H' (QuotientGroup.mk (q x)) - H' (QuotientGroup.mk (q y))‖ ≤
        (2 * W ^ 4) * BX.chainDistance x y := by
    rw [hH', hH']
    let dist := BX.chainDistance x y
    have hd0 : 0 ≤ dist := chainDistance_nonneg BX _ _
    have h₁ : ‖F (QuotientGroup.mk (a * (f x).val.1)) -
        F (QuotientGroup.mk (a * (f y).val.1))‖ ≤ W ^ 3 * dist := by
      have hg := (htrans (f x).val.1 (f y).val.1).1
      have hle : B.chainDistance (a * (f x).val.1) (a * (f y).val.1) ≤ W * (W * dist) :=
        hg.trans (mul_le_mul htransW (hf₁ x y) (chainDistance_nonneg B _ _) (zero_le_one.trans hW))
      exact (hFlip _ _).trans (by
        convert mul_le_mul_of_nonneg_left hle (zero_le_one.trans hW) using 1; ring)
    have h₂ : ‖F (QuotientGroup.mk (f x).val.2) - F (QuotientGroup.mk (f y).val.2)‖ ≤
        W ^ 2 * dist := by
      have hle : B.chainDistance (f x).val.2 (f y).val.2 ≤ W * dist := hf₂ x y
      exact (hFlip _ _).trans (by
        simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left hle (zero_le_one.trans hW))
    refine (productDifference (hFsup _) (hFsup _) (by positivity) (by positivity) h₁ h₂).trans ?_
    have hWpow : W ^ 2 ≤ W ^ 3 := pow_le_pow_right₀ hW (by omega)
    calc
      _ ≤ W * (W ^ 3 * dist + W ^ 3 * dist) := by gcongr
      _ = _ := by ring
  have htW : (t : ℝ) ≤ W := (ht.trans (power_le_Q ..)).trans (hmono ((le_max_right _ _).trans hQ₀)).2
  have hsize : 2 * W ^ 7 ≤ Q A D := by
    have hW8 : W ^ 8 ≤ Q A (E + 3) := by
      calc
        W ^ 8 = ((W ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ ((Q A (E + 1)) ^ 2) ^ 2 := by gcongr; exact square_Q_le A E hA
        _ ≤ (Q A (E + 2)) ^ 2 := by gcongr; exact square_Q_le A (E + 1) hA
        _ ≤ _ := square_Q_le A (E + 2) hA
    have hW7 : W ^ 7 ≤ W ^ 8 := pow_le_pow_right₀ hW (by omega)
    calc
      _ ≤ 2 * Q A (E + 3) := by gcongr; exact hW7.trans hW8
      _ ≤ (Q A (E + 3)) ^ 2 := by
        have htwo : 2 ≤ Q A (E + 3) := by
          have hAexp : A ≤ power A (E + 3) := by
            simpa [power] using (pow_le_pow_right₀ (by linarith : 1 ≤ A)
              (show 1 ≤ E + 3 by omega) : A ^ 1 ≤ A ^ (E + 3))
          exact hA.trans (hAexp.trans (power_le_Q ..))
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right htwo (by positivity)
      _ ≤ _ := square_Q_le A (E + 3) hA
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨z, rfl⟩ := hqs y
    rw [hH', norm_mul, norm_star]
    calc
      _ ≤ W ^ 2 := by rw [pow_two]; gcongr <;> apply hFsup
      _ ≤ 2 * W ^ 7 := by
        have hp : W ^ 2 ≤ W ^ 7 := pow_le_pow_right₀ hW (by omega)
        exact hp.trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hW) _) (by norm_num))
      _ ≤ _ := hsize
  · intro x y
    have hdist := quotientLipschitz_of_radialSection BX BY q J hqs hsection (W * W) (2 * W ^ 4)
      (by positivity) (by positivity) hradial H' hprodLip x y
    have hconst : (2 * W ^ 4) * ((t : ℝ) * (W * W)) ≤ Q A D := by
      calc
        _ ≤ (2 * W ^ 4) * (W * (W * W)) := by gcongr
        _ = 2 * W ^ 7 := by ring
        _ ≤ _ := hsize
    exact hdist.trans (mul_le_mul_of_nonneg_right hconst (quotientDistance_nonneg BY x y))

end

end LocalUniformity.InvPairObservable

universe v8_closure_afa4270a3dbcd0b2_u0 v8_closure_afa4270a3dbcd0b2_u1
theorem _root_.«LocalUniformity».«InvPairObservable».«observable» : _root_.«LocalUniformity».«InvPairObservableSpec».«observableStatement».{v8_closure_afa4270a3dbcd0b2_u0, v8_closure_afa4270a3dbcd0b2_u1} :=
  @_root_.«LocalUniformity».«InvPairObservable».«observable_conditional».{v8_closure_afa4270a3dbcd0b2_u0, v8_closure_afa4270a3dbcd0b2_u1} (@_root_.«LocalUniformity».«InvPairCentralQuotient».«quotient».{v8_closure_afa4270a3dbcd0b2_u0, v8_closure_afa4270a3dbcd0b2_u1})
