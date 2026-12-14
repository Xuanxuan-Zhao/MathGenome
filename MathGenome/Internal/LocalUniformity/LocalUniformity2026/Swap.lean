import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CentralFactorization
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvObstruction
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Lower
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Swap

open scoped BigOperators

namespace LocalUniformity.Swap

open InvPolySpec InvSizeSpec InvPairSpec InvOutsideSpec InvFreezeSpec LowerSpec
  CentralFactorizationSpec InvVerticalSpec InvObstructionSpec

noncomputable section

private theorem vanishes_of_scaled {N : NilpotentLieGroup} {T : Submodule ℝ N.Algebra}
    {ξ ζ : T →ₗ[ℝ] ℝ} {H : Subgroup N.G} (a : ℝ)
    (h : ∀ z : T, ζ z = ξ z / a)
    (hξ : ∀ z : T, N.exp (z : N.Algebra) ∈ H → ξ z = 0) :
    ∀ z : T, N.exp (z : N.Algebra) ∈ H → ζ z = 0 := by
  intro z hz
  rw [h, hξ z hz, zero_div]

private theorem integerBox_eq_cube {r : ℕ} (v : Point r) (m : ℕ) :
    integerBox v m = cube (v - fun _ => 1) m := by
  ext x
  simp only [integerBox, cube, box, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_Icc,
    Pi.sub_apply]
  constructor <;> intro h i <;> specialize h i <;> omega

private theorem mean_cube_translate {r m : ℕ} (b : Point r) (f : Point r → ℂ) :
    mean (cube b m) f = mean (cube 0 m) (fun x => f (x + b)) := by
  classical
  let e : Point r ≃ Point r := Equiv.addRight b
  have he : (cube (0 : Point r) m).map e.toEmbedding = cube b m := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      simp only [cube, box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_add] at hy ⊢
      intro i
      change b i + 1 ≤ y i + b i ∧ y i + b i ≤ b i + (m : ℤ)
      have := hy i
      omega
    · intro hx
      simp only [cube, box, Fintype.mem_piFinset, Finset.mem_Icc] at hx
      refine Finset.mem_map.mpr ⟨x - b, ?_, sub_add_cancel x b⟩
      simp only [cube, box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_add, Pi.sub_apply]
      intro i
      have := hx i
      omega
  rw [← he, mean, mean, Finset.card_map, Finset.sum_map]
  rfl

private theorem finiteAverage_eq_mean {r : ℕ} (s : Finset (Point r)) (f : Point r → ℂ) :
    finiteAverage s f = mean s f := by
  exact Finset.expect_eq_sum_div_card s f

private theorem Q_mono' {A : ℝ} (hA : 2 ≤ A) {C E : ℕ} (hCE : C ≤ E) :
    Q A C ≤ Q A E := by
  exact Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) hCE)

private theorem Q_one {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : 1 ≤ Q A C := by
  apply Real.one_le_exp
  exact pow_nonneg (by linarith) _

private theorem sufficientlyLongSubbox {A : ℝ} (hA : 2 ≤ A) {C L N m : ℕ}
    (hN : LongEnough A (max C L + 1) N) (hm : (N : ℝ) / Q A C ≤ m) :
    LongEnough A L m := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.1
  have hQ : 0 < Q A C := Real.exp_pos _
  have hmpos : (0 : ℝ) < m := (div_pos hNpos hQ).trans_le hm
  have hlong : A ^ (max C L + 1) ≤ Real.log (N : ℝ) := hN.2
  have hpC : A ^ C ≤ A ^ max C L := pow_le_pow_right₀ (by linarith) (le_max_left ..)
  have hpL : A ^ L ≤ A ^ max C L := pow_le_pow_right₀ (by linarith) (le_max_right ..)
  have hpow : 0 ≤ A ^ max C L := pow_nonneg (by linarith) _
  have hlog := Real.log_le_log (div_pos hNpos hQ) hm
  rw [Real.log_div hNpos.ne' hQ.ne'] at hlog
  unfold Q power at hlog
  rw [Real.log_exp] at hlog
  rw [pow_succ] at hlong
  have := mul_le_mul_of_nonneg_left hA hpow
  exact ⟨by exact_mod_cast hmpos, by unfold power; linarith⟩

private theorem forwardTranslation {G : NilpotentLieGroup} {k r : ℕ}
    {X : FilteredNilmanifold G k} (g : AdaptedPolynomial X.toFilteredLieGroup r)
    (b : Point r) :
    ∃ p : AdaptedPolynomial X.toFilteredLieGroup r, ∀ x, p.eval x = g.eval (x + realPoint b) := by
  obtain ⟨p, _, hp⟩ := InvOutside.reverseAdapted G k r X.toFilteredLieGroup g 1 0 b (by decide)
  refine ⟨p, fun x => (hp x).trans (congrArg g.eval ?_)⟩
  funext i
  simp [InvOutsideSpec.reversePoint, realPoint, Pi.add_apply]

private theorem backwardTranslation {G : NilpotentLieGroup} {k r : ℕ}
    {X : FilteredNilmanifold G k} (g : AdaptedPolynomial X.toFilteredLieGroup r)
    (b : Point r) :
    ∃ p : AdaptedPolynomial X.toFilteredLieGroup r, ∀ x, p.eval x = g.eval (x - realPoint b) := by
  obtain ⟨p, _, hp⟩ := InvOutside.reverseAdapted G k r X.toFilteredLieGroup g 1 b 0 (by decide)
  refine ⟨p, fun x => (hp x).trans (congrArg g.eval ?_)⟩
  funext i
  simp [InvOutsideSpec.reversePoint, realPoint, Pi.sub_apply]

/-- Factor on the retained box, translate all three factors back, and lower
the degree of a second observable whose real top frequency is proportional
to that of the factored observable. -/
private theorem lowerFromLargeBox (s k r C : ℕ) (hk : 2 ≤ k) :
    ∃ E D : ℕ,
      ∀ (G : NilpotentLieGroup.{0,0}) (d e N m : ℕ)
        (X : FilteredNilmanifold G k) (B : AdaptedIntegralBasis X d)
        (T : Submodule ℝ G.Algebra) (a : Module.Basis (Fin e) ℝ T)
        (ξ ζ : T →ₗ[ℝ] ℝ) (F V : X.Quotient → ℂ)
        (g : AdaptedPolynomial X.toFilteredLieGroup r) (v : Point r) (A aReal : ℝ),
        2 ≤ A → LongEnough A D N → G.lowerCentral (s + 1) = ⊥ →
        CentralBasisBounds B a A C → FrequencyHeight a (Q A C) ξ →
        (T : Set G.Algebra) = X.lieLayer k → IsRationalCentralSpace X T →
        HasVerticalFrequency X ξ F → InvPairSpec.ControlledObservable B A C F →
        HasVerticalFrequency X ζ V → (∀ z, ζ z = ξ z / aReal) →
        B.LipschitzObservable V → B.lipschitzNorm V ≤ Q A C →
        (N : ℝ) / Q A C ≤ m → (∀ i, |v i| ≤ (N : ℤ)) →
        LargeMean A C (finiteAverage (integerBox v m)
          (fun x => F (QuotientGroup.mk (g.eval (realPoint x))))) →
        ∃ (P : NilpotentLieGroup.{0,0}) (h : ℕ) (Y : FilteredNilmanifold P (k - 1))
          (E' : AdaptedIntegralBasis Y h) (p : AdaptedPolynomial Y.toFilteredLieGroup r)
          (W : Y.Quotient → ℂ),
          ControlledCount A E h ∧ E'.structureConstantsHeightAtMost (Q A E) ∧
          E'.LipschitzObservable W ∧ E'.lipschitzNorm W ≤ Q A E ∧
          ∀ x : Point r, (∀ i, |(x i : ℝ)| ≤ 3 * N) →
            V (QuotientGroup.mk (g.eval (realPoint x))) =
              W (QuotientGroup.mk (p.eval (realPoint x))) := by
  obtain ⟨Cfactor, Lfactor, hfactor⟩ := CentralFactorization.factorization.{0,0} k r C
  obtain ⟨Crat, hrat⟩ := InvOutside.rationalReverseControlled.{0,0} k r Cfactor
  let K := max (max C Cfactor) Crat
  obtain ⟨E, hlower⟩ := Lower.lower.{0,0} s k r K 3 hk
  refine ⟨E, max C Lfactor + 1, ?_⟩
  intro G d e N m X B T a ξ ζ F V g v A aReal hA hN hclass hcb hheight hT hratT
    hF hFc hV hscale hVL hVN hm hv hmean
  let b : Point r := v - fun _ => 1
  obtain ⟨g', hg'⟩ := forwardTranslation g b
  rw [finiteAverage_eq_mean, integerBox_eq_cube, mean_cube_translate] at hmean
  have hmean' : LargeMean A C (mean (cube 0 m)
      (fun x => F (QuotientGroup.mk (g'.eval (realPoint x))))) := by
    have h (x : Point r) : g'.eval (realPoint x) = g.eval (realPoint (x + b)) := by
      rw [hg']
      congr 1
      ext i
      simp [realPoint, Pi.add_apply]
    simpa only [h] using hmean
  obtain ⟨J, ε₀, w₀, γ₀, hJ, hε₀, hγ₀, hprod, hw₀, hξ, _⟩ :=
    hfactor A m G d e X B T a ξ F g' hA
      (sufficientlyLongSubbox hA hN hm) hratT hcb hheight hF hFc hmean'
  obtain ⟨ε, hε⟩ := backwardTranslation ε₀ b
  obtain ⟨w, hw⟩ := backwardTranslation w₀ b
  obtain ⟨γ, hγ, hγrat⟩ := hrat G X d B A γ₀ 1 b 0 hA (by decide)
    (by simpa using Q_one hA Cfactor) hγ₀
  have hγeval x : γ.eval x = γ₀.eval (x - realPoint b) := by
    refine (hγ x).trans (congrArg γ₀.eval ?_)
    funext i
    simp [InvOutsideSpec.reversePoint, realPoint, Pi.sub_apply]
  have hsplit x : g.eval x = ε.eval x * w.eval x * γ.eval x := by
    rw [hε, hw, hγeval, ← hprod, hg', sub_add_cancel]
  have hCK : C ≤ K := le_trans (le_max_left ..) (le_max_left ..)
  have hfK : Cfactor ≤ K := le_trans (le_max_right ..) (le_max_left ..)
  have hqCK := Q_mono' hA hCK
  have hqfK := Q_mono' hA hfK
  have hsmooth : SmoothOnSubbox B A K m (toReal 0 + realPoint b) ε := by
    refine ⟨ε₀, by exact_mod_cast hε₀.1, fun β i => (hε₀.2 β i).trans ?_, ?_⟩
    · gcongr
    · intro x
      rw [hε]
      congr 1
      ext i
      simp [toReal, Pi.add_apply, Pi.sub_apply]
  have hγK : RationalPolynomial B A K γ := by
    obtain ⟨q, hq, hq', hwit⟩ := hγrat
    exact ⟨q, hq, hq'.trans (Q_mono' hA (le_max_right _ _)), hwit⟩
  have hbo i : |realPoint b i| ≤ (3 : ℝ) * N := by
    have hbi : |b i| ≤ 3 * (N : ℤ) := by
      have hn : (1 : ℤ) ≤ N := by exact_mod_cast hN.1
      have hh := abs_le.mp (hv i)
      apply abs_le.mpr
      change -(3 * (N : ℤ)) ≤ v i - 1 ∧ v i - 1 ≤ 3 * (N : ℤ)
      omega
    change |((b i : ℤ) : ℝ)| ≤ 3 * (N : ℝ)
    exact_mod_cast hbi
  have hJ' : B.subgroupHeightAtMost J (Q A K) := by
    obtain ⟨hrat, S, j, basis, hS, hcoords⟩ := hJ
    exact ⟨hrat, S, j, basis, hS, fun i l => by
      obtain ⟨a, ha, hh⟩ := hcoords i l
      exact ⟨a, ha, hh.trans hqfK⟩⟩
  have hc' : B.structureConstantsHeightAtMost (Q A K) := by
    intro i l j
    obtain ⟨a, ha, hh⟩ := hcb.2.1 i l j
    exact ⟨a, ha, hh.trans hqCK⟩
  have hd' : ControlledCount A K d :=
    hcb.1.trans (pow_le_pow_right₀ (by linarith) hCK)
  have hm' : (N : ℝ) / Q A K ≤ m :=
    (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hqCK).trans hm
  obtain ⟨P, h, Y, E', p, W, hc, hst, hL, hn, heval⟩ :=
    hlower G d N m X B A 0 (realPoint b) J g ε w γ T ζ V hclass hA hN.1
      hd' hc' hJ' hT hV (vanishes_of_scaled aReal hscale hξ) hVL (hVN.trans hqCK)
      hsplit (fun x => by rw [hw]; exact hw₀ _) hγK hm' hbo hsmooth
  exact ⟨P, h, Y, E', p, W, hc, hst, hL, hn, fun x hx => by
    have he := heval x hx
    rw [zero_add] at he
    exact he⟩


open InvMultiSpec InvMultidegreeDataSpec InvPolarizeSpec InvMixedDataSpec PolarSpec SwapSpec

open private fixedFactor monomial_substitute from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

/-- Substituting zero in the omitted slots preserves the original ordinary
filtration. The only nonzero contributions are the monomials supported in
retained slots. -/
private theorem specializeZero {G : NilpotentLieGroup} {k r t : ℕ}
    (X : FilteredNilmanifold G k) (g : AdaptedPolynomial X.toFilteredLieGroup r)
    (ρ : Fin r → Option (Fin t)) :
    ∃ p : AdaptedPolynomial X.toFilteredLieGroup t, ∀ x,
      p.eval x = g.eval (substitute ρ 0 x) := by
  classical
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration G k X.toFilteredLieGroup
  have degree_eq (α : Fin r → ℕ) (h : fixedFactor ρ 0 α ≠ 0) :
      totalDegree (projectedIndex ρ α) = totalDegree α := by
    rw [InvMulti.totalDegree_projectedIndex]
    unfold totalDegree
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hρ : ρ i = none
    · suffices α i = 0 by simp [hρ, this]
      by_contra hn
      apply h
      unfold fixedFactor
      apply Finset.prod_eq_zero hi
      simp [hρ, zero_pow hn]
    · simp [hρ]
  let coeff (β : MultiIndex t k) : G.Algebra :=
    ∑ α : MultiIndex r k,
      if β.val = projectedIndex ρ α.val then fixedFactor ρ 0 α.val • g.coefficient α else 0
  let p : AdaptedPolynomial X.toFilteredLieGroup t :=
    { coefficient := coeff
      mem_layer := fun β => by
        rw [← (hL _).1]
        apply (L.layer (totalDegree β.val)).toSubmodule.sum_mem
        intro α _
        by_cases hβ : β.val = projectedIndex ρ α.val
        · rw [ite_eq_left hβ]
          by_cases h : fixedFactor ρ 0 α.val = 0
          · simp [h]
          · rw [hβ, degree_eq α.val h]
            apply (L.layer _).smul_mem
            change g.coefficient α ∈ (L.layer (totalDegree α.val) : Set G.Algebra)
            rw [(hL _).1]
            exact g.mem_layer α
        · simp [hβ] }
  refine ⟨p, fun x => congrArg G.exp ?_⟩
  change (∑ β : MultiIndex t k, monomial β.val x • coeff β) =
    ∑ α : MultiIndex r k, monomial α.val (substitute ρ 0 x) • g.coefficient α
  simp only [coeff, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  let β : MultiIndex t k :=
    ⟨projectedIndex ρ α.val, (InvMulti.totalDegree_projectedIndex_le ρ α.val).trans α.property⟩
  rw [Finset.sum_eq_single β]
  · simp only [β, ite_true, smul_smul, monomial_substitute]
  · intro u _ hne
    exact ite_eq_right (fun hu => hne (Subtype.ext hu))
  · simp

private def slotEmbedding (j : ℕ) : Fin (j + 2) ↪ Fin (freeDim j) where
  toFun := Fin.cons (yIndex j) (Fin.cons (y'Index j) (direction j))
  inj' := by
    intro i i' h
    revert h
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    all_goals
      refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => ?_) l) i' <;>
        intro h <;> simp only [Fin.cons_zero, Fin.cons_succ] at h
    all_goals
      first
      | rfl
      | have hv := congrArg Fin.val h
        simp only [yIndex, y'Index, direction] at hv
        first | omega | congr 2; apply Fin.ext; omega

private noncomputable def retainSlot (j : ℕ) (i : Fin (freeDim j)) : Option (Fin (j + 2)) :=
  if i ∈ Set.range (slotEmbedding j) then some (Function.invFun (slotEmbedding j) i) else none

private theorem retainSlot_embedding (j : ℕ) (i : Fin (j + 2)) :
    retainSlot j (slotEmbedding j i) = some i := by
  classical
  unfold retainSlot
  rw [ite_eq_left (Set.mem_range_self i)]
  exact congrArg some (Function.leftInverse_invFun (slotEmbedding j).injective i)

private theorem eval_coordForm {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    (coordForm i).eval x = x i := by
  simp [coordForm, AffineForm.eval, apply_ite, Finset.sum_ite_eq']

private def substituteInt {r t : ℕ} (ρ : Fin r → Option (Fin t)) (x : Point t) : Point r :=
  fun i => (ρ i).elim 0 x

private theorem substitute_cast_int {r t : ℕ} (ρ : Fin r → Option (Fin t)) (x : Point t) :
    realPoint (substituteInt ρ x) = substitute ρ 0 (realPoint x) := by
  funext i
  cases h : ρ i <;> simp [substituteInt, substitute, realPoint, h]
private theorem integerPoint_bound {r t : ℕ} {ρ : Fin r → Option (Fin t)} {N : ℕ}
    {x : Point t} (hx : ∀ i, |x i| ≤ 3 * (N : ℤ)) :
    ∀ i, |(substituteInt ρ x i : ℝ)| ≤ 3 * (N : ℝ) := by
  intro i
  cases h : ρ i with
  | none => simp [substituteInt, h]
  | some j =>
    simp only [substituteInt, h, Option.elim_some]
    exact_mod_cast hx j


private theorem controlledObservable_mono {G : NilpotentLieGroup} {k d : ℕ}
    {Y : FilteredNilmanifold G k} (B : AdaptedIntegralBasis Y d)
    {A : ℝ} {C D : ℕ} {F : Y.Quotient → ℂ}
    (hA : 2 ≤ A) (hCD : C ≤ D)
    (hF : InvMultidegreeDataSpec.ControlledObservable B A C F) :
    InvMultidegreeDataSpec.ControlledObservable B A D F := by
  obtain ⟨s, l, hs, hl, h, hsup, hlip⟩ := hF
  exact ⟨s, l, hs, hl, h.trans (Q_mono' hA hCD), hsup, hlip⟩

open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem controlledObservable_conversions {G : NilpotentLieGroup} {k d : ℕ}
    {Y : FilteredNilmanifold G k} (B : AdaptedIntegralBasis Y d)
    {A : ℝ} {C : ℕ} {F : Y.Quotient → ℂ}
    (hF : InvMultidegreeDataSpec.ControlledObservable B A C F) :
    InvPairSpec.ControlledObservable B A C F ∧ B.LipschitzObservable F ∧ B.lipschitzNorm F ≤ Q A C := by
  obtain ⟨s, l, hs, hl, h, hsup, hlip⟩ := hF
  refine ⟨⟨fun x => (hsup x).trans (by linarith), fun x y => (hlip x y).trans ?_⟩,
    ⟨l, hl, hlip⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (quotientDistance_nonneg B x y)
  · unfold AdaptedIntegralBasis.lipschitzNorm
    refine (add_le_add (ciSup_le hsup) (csInf_le ⟨0, fun x hx => hx.1⟩ ?_)).trans h
    exact ⟨hl, hlip⟩

private theorem count_mono {A : ℝ} (hA : 2 ≤ A) {C D d : ℕ} (h : C ≤ D)
    (hd : ControlledCount A C d) : ControlledCount A D d :=
  hd.trans (pow_le_pow_right₀ (by linarith) h)

private theorem height_mono {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} (h : C ≤ D) {x : ℝ}
    (hx : RationalEntryHeightAtMost x (Q A C)) : RationalEntryHeightAtMost x (Q A D) := by
  obtain ⟨q, hq, hh⟩ := hx
  exact ⟨q, hq, hh.trans (Q_mono' hA h)⟩

private theorem largeMean_mono {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} (h : C ≤ D) {z : ℂ}
    (hz : LargeMean A C z) : LargeMean A D z :=
  (div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) (Q_mono' hA h)).trans hz

open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word

private def swapSlots (j : ℕ) (i : Fin (freeDim j)) : Option (Fin (j + 2)) :=
  (retainSlot j i).map (Equiv.swap 0 1)

private theorem eval_polarizedForms (j : ℕ) (sw : Bool) (x : Fin (j + 2) → ℝ) :
    (fun i => (polarizedForms j sw i).eval (substitute (swapSlots j) 0 x)) =
      (fun i => x (if sw then i else Equiv.swap 0 1 i)) := by
  funext i
  have h (l : Fin (j + 2)) :
      substitute (swapSlots j) 0 x (slotEmbedding j l) = x (Equiv.swap 0 1 l) := by
    simp [substitute, swapSlots, retainSlot_embedding]
  have htail (u : Fin j) : Equiv.swap (0 : Fin (j + 2)) 1 u.succ.succ = u.succ.succ := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro e
      have e' := congrArg Fin.val e
      simp at e'
    · intro e
      have e' := congrArg Fin.val e
      change u.val + 1 + 1 = 1 at e'
      omega
  cases sw <;> refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun u => ?_) i) i
  all_goals
    simp only [polarizedForms, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ite_false,
      ite_true, eval_coordForm, Equiv.swap_apply_left, htail]
  · exact (h 0).trans (congrArg x (Equiv.swap_apply_left 0 1))
  · exact (h 1).trans (congrArg x (Equiv.swap_apply_right 0 1))
  · exact (h u.succ.succ).trans (congrArg x (htail u))
  · exact (h 1).trans (congrArg x (Equiv.swap_apply_right 0 1))
  · exact (h 0).trans (congrArg x (Equiv.swap_apply_left 0 1))
  · exact (h u.succ.succ).trans (congrArg x (htail u))

private theorem controlledFiltration_mono {G : NilpotentLieGroup} {k d r : ℕ}
    {Y : FilteredNilmanifold G k} {D : DegreeSet r} {L : Filtration G D}
    (B : AdaptedIntegralBasis Y d) {A : ℝ} {C E : ℕ} (hA : 2 ≤ A) (hCE : C ≤ E)
    (h : ControlledFiltration B A C L) : ControlledFiltration B A E L := by
  refine ⟨count_mono hA hCE h.1, fun i l t => height_mono hA hCE (h.2.1 i l t), ?_⟩
  intro α hα
  obtain ⟨m, W, hd, hm, hht, hind, hspan⟩ := h.2.2 α hα
  exact ⟨m, W, count_mono hA hCE hd, count_mono hA hCE hm,
    fun i t => (hht i t).trans (Q_mono' hA hCE), hind, hspan⟩

private theorem largeMixedMean_mono {G : NilpotentLieGroup} {k t : ℕ}
    {M : FilteredNilmanifold G k} {L : Filtration G (twoVariableDegree t)}
    {φ : ScalarTest L M} {A : ℝ} {C E N : ℕ} (hA : 2 ≤ A) (hCE : C ≤ E)
    (h : HasLargeMixedMean t φ A C N) : HasLargeMixedMean t φ A E N := by
  rcases h with ⟨ht, z, y, y', hz, hy, hy', hm⟩ | ⟨ht, h, z, y, y', hh, hz, hy, hy', hm⟩
  · exact Or.inl ⟨ht, z, y, y', hz, hy, hy', largeMean_mono hA hCE hm⟩
  · exact Or.inr ⟨ht, h, z, y, y', hh, hz, hy, hy', largeMean_mono hA hCE hm⟩

private def clipReal (x : ℝ) : ℝ := min (max x (-1)) 1

private def clipComplex (z : ℂ) : ℂ := ⟨clipReal z.re, clipReal z.im⟩

private theorem clipComplex_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : clipComplex z = z := by
  have h (x : ℝ) (hx : |x| ≤ 1) : clipReal x = x := by
    obtain ⟨hl, hr⟩ := abs_le.mp hx
    simp [clipReal, max_eq_left hl, min_eq_left hr]
  exact Complex.ext (h _ ((Complex.abs_re_le_norm _).trans hz))
    (h _ ((Complex.abs_im_le_norm _).trans hz))

private theorem clipReal_abs (x : ℝ) : |clipReal x| ≤ 1 :=
  abs_le.mpr ⟨le_min (le_max_right ..) (by norm_num), min_le_right ..⟩

private theorem clipReal_dist (x y : ℝ) : |clipReal x - clipReal y| ≤ |x - y| := by
  refine (abs_min_sub_min_le_max (max x (-1)) 1 (max y (-1)) 1).trans ?_
  simpa using abs_max_sub_max_le_abs x y (-1 : ℝ)

private theorem clipComplex_controlled {G : NilpotentLieGroup} {k d : ℕ}
    {Y : FilteredNilmanifold G k} (B : AdaptedIntegralBasis Y d) {A : ℝ} {C : ℕ}
    (F : Y.Quotient → ℂ) (hA : 2 ≤ A) (hF : B.LipschitzObservable F)
    (hN : B.lipschitzNorm F ≤ Q A C) :
    InvMultidegreeDataSpec.ControlledObservable B A (C + 2) (clipComplex ∘ F) := by
  let K := {l : ℝ | 0 ≤ l ∧ ∀ x y, ‖F x - F y‖ ≤ l * B.quotientDistance x y}
  have hK : K.Nonempty := hF
  have hsup : 0 ≤ ⨆ x, ‖F x‖ := Real.iSup_nonneg (fun _ => norm_nonneg _)
  have hinf : sInf K ≤ Q A C := by
    change (⨆ x, ‖F x‖) + sInf K ≤ Q A C at hN
    linarith
  obtain ⟨l, ⟨hl, hLip⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hK (hinf.trans_lt (lt_add_one (Q A C)))
  have hBudget : 2 + 2 * l ≤ Q A (C + 2) := by
    have hQ : 1 ≤ Q A C := Q_one hA C
    have hPow : 0 ≤ A ^ C := by positivity
    have hBig : A ^ C + 3 ≤ A ^ (C + 2) := by
      have hOne : 1 ≤ A ^ C := one_le_pow₀ (by linarith)
      rw [pow_add, show A ^ (2 : ℕ) = A * A by ring]
      have h4 : 4 ≤ A * A := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 hPow]
    have hExp : 8 ≤ Real.exp 3 := by
      have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 3
      norm_num [← Real.exp_nat_mul] at h3
      exact h3
    have hGrowth : 8 * Q A C ≤ Q A (C + 2) := by
      unfold Q power
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hExp (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hBig)
    linarith
  refine ⟨2, 2 * l, by norm_num, by positivity, hBudget, ?_, ?_⟩
  · intro x
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |clipReal (F x).re| + |clipReal (F x).im| ≤ 2
    linarith [clipReal_abs (F x).re, clipReal_abs (F x).im]
  · intro x y
    have hre : |clipReal (F x).re - clipReal (F y).re| ≤ ‖F x - F y‖ :=
      (clipReal_dist ..).trans (by simpa only [Complex.sub_re] using
        (Complex.abs_re_le_norm (F x - F y)))
    have him : |clipReal (F x).im - clipReal (F y).im| ≤ ‖F x - F y‖ :=
      (clipReal_dist ..).trans (by simpa only [Complex.sub_im] using
        (Complex.abs_im_le_norm (F x - F y)))
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (hre.trans (hLip x y)) (him.trans (hLip x y))).trans (by ring_nf; rfl))


set_option maxHeartbeats 800000 in
/-- On one supplied polarization, all swapped coordinate products descend
through the same central intersection and have ordinary degree at most `t`. -/
theorem swap : swapStatement := by
  intro t k c C Ccancel Cmean ht
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  let Cinput := max c Cmean
  obtain ⟨Cobs, Dobs, hobs⟩ := InvObstruction.obstruction.{0,0} j k Cinput C Ccancel
  obtain ⟨Cout, Dout, hout⟩ :=
    lowerFromLargeBox (j + 2) (j + 2) (freeDim j) Cobs (by omega)
  refine ⟨Cout + 2, max Dobs Dout, ?_⟩
  intro A N hA hN G d M L φ η B P hφ hCancel hMean
  have hLength (D : ℕ) (hD : D ≤ max Dobs Dout) : LongEnough A D N :=
    ⟨hN.1, (pow_le_pow_right₀ (by linarith : 1 ≤ A) hD).trans hN.2⟩
  have hInput : φ.IsControlled B A Cinput :=
    ⟨controlledFiltration_mono B hA (le_max_left ..) hφ.1,
     controlledObservable_mono B hA (le_max_left ..) hφ.2⟩
  obtain ⟨_, _, _, _, v, m, X, _, _, _, hm, hv, _, _, _, hObs, hBias, hFreq,
    hHeight, hScale, _, hSwap⟩ :=
    hobs M B L A N φ η P hA (hLength _ (le_max_left ..)) hInput hCancel
      (largeMixedMean_mono hA (le_max_right ..) hMean)
  obtain ⟨LX, _⟩ := Bch.logarithmFiltration X.group (j + 2) X.space.toFilteredLieGroup
  have hDiv (z : X.top) :
      X.swapFrequency z = X.frequency z / (((j + 2) * (j + 1).factorial : ℕ) : ℝ) := by
    apply (eq_div_iff (by positivity)).2
    rw [hScale, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  intro a b
  obtain ⟨hV, hVfreq, hVval⟩ := hSwap a b
  obtain ⟨_, hVL, hVN⟩ := controlledObservable_conversions X.basis hV
  obtain ⟨H, e, Y, E, p, F, hd, hs, hFL, hFN, heval⟩ :=
    hout X.group X.dim X.topDim N m X.space X.basis X.top X.topBasis X.frequency
      X.swapFrequency X.observable (X.swapObservable a b) X.polynomial v A _
      hA (hLength _ (le_max_right ..)) (lowerCentral_trivial LX) X.topBounds hHeight
      X.top_eq X.topRational hFreq (controlledObservable_conversions X.basis hObs).1
      hVfreq hDiv hVL hVN hm hv hBias
  obtain ⟨q, hq⟩ := specializeZero Y p (swapSlots j)
  obtain ⟨Lq, hLq, _, hTrack⟩ := Graded.ordinary Y E A Cout hs hd
  obtain ⟨p', _, hp'⟩ := hTrack q
  let f := fun x => clipComplex (F (QuotientGroup.mk (p'.eval x)))
  refine ⟨f, ⟨H, e, Y, E, Lq, p', fun _ => clipComplex ∘ F,
    controlledFiltration_mono E hA (by omega) hLq,
    fun _ => clipComplex_controlled E F hA hFL hFN, fun _ _ => rfl⟩, ?_⟩
  intro x hx
  have hagree := heval (substituteInt (swapSlots j) x) (integerPoint_bound hx)
  rw [substitute_cast_int, hVval, eval_polarizedForms, eval_polarizedForms, ← hq] at hagree
  simp only [ite_true, ite_false, Bool.false_eq_true] at hagree
  have hUnit (w) (i : Fin P.m₀) : ‖P.χ₀ w i‖ ≤ 1 :=
    (PiLp.norm_apply_le (P.χ₀ w) i).trans (P.unit_χ₀ w).le
  have hval : ‖F (QuotientGroup.mk (q.eval (realPoint x)))‖ ≤ 1 := by
    rw [← hagree, norm_mul]
    unfold rescaledValue conjugate
    rw [norm_star]
    exact (mul_le_mul_of_nonneg_right (hUnit _ _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hUnit _ _)
  change clipComplex (F (QuotientGroup.mk (p'.eval (realPoint x)))) = _
  rw [show p'.eval (realPoint x) = q.eval (realPoint x) from congrArg H.exp (hp' _),
    clipComplex_eq hval, ← hagree]
  rfl

end

end LocalUniformity.Swap
