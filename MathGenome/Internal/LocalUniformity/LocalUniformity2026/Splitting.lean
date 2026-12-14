import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Splitting
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.Splitting

open InvSizeSpec InvPolySpec InvMultidegreeDataSpec SplittingSpec InvMultiSpec GradedSpec

noncomputable section

universe u v

set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false

private theorem size_mono (A : ℝ) (C C' : ℕ) (hA : 2 ≤ A) (hC : C ≤ C') :
    power A C ≤ power A C' ∧ Q A C ≤ Q A C' := by
  have h : power A C ≤ power A C' := pow_le_pow_right₀ (by linarith) hC
  exact ⟨h, Real.exp_le_exp.mpr h⟩

private def shiftFree : LowerSet (Fin 2 → ℕ) where
  carrier := {α | α 0 = 0}
  lower' := fun _ _ hab hb => Nat.eq_zero_of_le_zero ((hab 0).trans (le_of_eq hb))

private def secondDegree (k : ℕ) : LowerSet (Fin 2 → ℕ) where
  carrier := {α | α 1 ≤ k}
  lower' := fun _ _ hab hb => (hab 1).trans hb

private def splitCover (t : ℕ) : Fin 2 → LowerSet (Fin 2 → ℕ) :=
  ![shiftFree, secondDegree (t - 1)]

private theorem totalCover (t : ℕ) (ht : 1 ≤ t) (α : Fin 2 → ℕ)
    (ha : α ∈ (totalDegreeSet 2 t).indices) : ∃ j, α ∈ splitCover t j := by
  change totalDegree α ≤ t at ha
  simp only [totalDegree, Fin.sum_univ_two] at ha
  by_cases hz : α 0 = 0
  · exact ⟨0, hz⟩
  · exact ⟨1, show α 1 ≤ t - 1 by omega⟩

private def keepSecond : Fin 2 → Option (Fin 1) :=
  ![none, some 0]

private theorem projectedDegree (α : Fin 2 → ℕ) :
    totalDegree (projectedIndex keepSecond α) = α 1 := by
  simp [totalDegree, projectedIndex, Fin.sum_univ_two, keepSecond]

private theorem substituteSecond (h n : ℝ) :
    substitute keepSecond (fun _ => h) (fun _ => n) = ![h, n] := by
  funext j
  fin_cases j <;> rfl

private theorem shiftFree_eval {D : DegreeSet 2} {A : ℝ} {C : ℕ}
    {f : (Fin 2 → ℝ) → ℂ} (hf : IsMultidegreeFactor D shiftFree A C f) (h n : ℝ) :
    f ![h, n] = f ![0, n] := by
  obtain ⟨N, D', M, d, B, L, F, hD', _, _, _, rfl⟩ := hf
  have he : F.trajectory.logPolynomial ![h, n] = F.trajectory.logPolynomial ![0, n] := by
    unfold Trajectory.logPolynomial
    apply Finset.sum_congr rfl
    intro α _
    by_cases hα : α.val 0 = 0
    · simp [monomial, Fin.prod_univ_two, hα]
    · have hn : α.val ∉ D'.indices := by
        rw [hD']
        exact fun hh => hα hh.2
      have hc := F.trajectory.mem_layer α
      rw [L.trivial _ hn, Submodule.mem_bot] at hc
      rw [hc, smul_zero, smul_zero]
  change F.observable (QuotientGroup.mk (N.exp (F.trajectory.logPolynomial ![h,n]))) =
    F.observable (QuotientGroup.mk (N.exp (F.trajectory.logPolynomial ![0,n])))
  rw [he]

private theorem ordinaryFactor_mono {k C C' : ℕ} {A : ℝ} {f : ℝ → ℂ}
    (hA : 2 ≤ A) (hCC' : C ≤ C') (hf : IsOrdinaryFactor k A C f) :
    IsOrdinaryFactor k A C' f := by
  obtain ⟨N, M, d, B, p, F, hd, hB, ⟨s, l, hs, hl, hsl, hsup, hlip⟩, he⟩ := hf
  have h := size_mono A C C' hA hCC'
  refine ⟨N, M, d, B, p, F, hd.trans h.1, ?_, ⟨s,l,hs,hl,hsl.trans h.2,hsup,hlip⟩, he⟩
  intro i j n
  obtain ⟨q, hq, hq'⟩ := hB i j n
  exact ⟨q, hq, hq'.trans h.2⟩

private theorem ordinaryFactor_zero {A : ℝ} {C : ℕ} {f : ℝ → ℂ}
    (hf : IsOrdinaryFactor 0 A C f) (n : ℝ) : f n = f 0 := by
  obtain ⟨N, M, d, B, p, F, _, _, _, he⟩ := hf
  rw [← he n, ← he 0]
  have hp : p.logPolynomial (fun _ => n) = p.logPolynomial 0 := by
    unfold AdaptedPolynomial.logPolynomial
    apply Finset.sum_congr rfl
    intro α _
    have ha := α.property
    simp only [totalDegree, Fin.sum_univ_one, Nat.le_zero] at ha
    simp [monomial, ha]
  change F (QuotientGroup.mk (N.exp (p.logPolynomial (fun _ => n)))) =
    F (QuotientGroup.mk (N.exp (p.logPolynomial 0)))
  rw [hp]

/-- The degree drop is obtained by specializing and normalizing each projected
test. The exponent in the resulting ordinary test is uniform over all shifts. -/
theorem ordinary_of_splitting (split : splittingStatement.{u,v}) :
    ordinarySplittingStatement.{u,v} := by
  intro t s C p ht
  obtain ⟨C₁, hSplit⟩ := split 2 t s t 1 C p
  obtain ⟨C₂, hFirst⟩ := InvMulti.reindexRestrictTotal.{0,0,0} 2 1 t t t t C₁
  obtain ⟨C₃, hSecond⟩ := InvMulti.reindexRestrictTotal.{0,0,0} 2 1 t (t-1) t t C₁
  let C' := max C₁ (max C₂ C₃)
  refine ⟨C', ?_⟩
  intro N d M B g F A hA hs hd hB hF
  obtain ⟨L, hL, _, hTraj⟩ := Graded.ordinary M B A C hB hd
  obtain ⟨G, _, hG⟩ := hTraj g
  let T : ScalarTest L M := ⟨G,F⟩
  obtain ⟨l, f, hl, hf, happ⟩ :=
    hSplit M B L T (splitCover t) A hA le_rfl hs ⟨hL,hF⟩ (totalCover t ht)
  let b (i : Fin l) (n : ℝ) := f i 0 ![0,n]
  let c (i : Fin l) (h n : ℝ) := f i 1 ![h,n]
  have hb (i) : IsOrdinaryFactor t A C' (b i) := by
    obtain ⟨P, D', Y, e, E, W, V, hI, hD, hP, hV, heval⟩ := hf i 0
    have hDegree (α : Fin 2 → ℕ) (hα : α ∈ D'.indices) :
        totalDegree (projectedIndex keepSecond α) ≤ t := by
      rw [projectedDegree]
      rw [hI] at hα
      have hh := (totalDegreeSet 2 t).totalDegree_le α hα.1
      simp only [totalDegreeSet, totalDegree, Fin.sum_univ_two] at hh
      omega
    obtain ⟨P', Y', e', E', p', F', _, _, he', hE', hF', _, hAgree⟩ :=
      hFirst Y E W A V keepSecond hD.le hP hA hV hDegree (fun _ => 0)
    apply ordinaryFactor_mono hA (show C₂ ≤ C' by dsimp [C']; omega)
    refine ⟨P',Y',e',E',p',F',he',hE',hF', fun n => ?_⟩
    rw [hAgree, substituteSecond]
    exact congrFun heval _
  have hc (i) (h : ℝ) : IsOrdinaryFactor (t - 1) A C' (c i h) := by
    obtain ⟨P, D', Y, e, E, W, V, hI, hD, hP, hV, heval⟩ := hf i 1
    have hDegree (α : Fin 2 → ℕ) (hα : α ∈ D'.indices) :
        totalDegree (projectedIndex keepSecond α) ≤ t - 1 := by
      rw [projectedDegree]
      rw [hI] at hα
      exact hα.2
    obtain ⟨P', Y', e', E', p', F', _, _, he', hE', hF', _, hAgree⟩ :=
      hSecond Y E W A V keepSecond hD.le hP hA hV hDegree (fun _ => h)
    apply ordinaryFactor_mono hA (show C₃ ≤ C' by dsimp [C']; omega)
    refine ⟨P',Y',e',E',p',F',he',hE',hF', fun n => ?_⟩
    rw [hAgree, substituteSecond]
    exact congrFun heval _
  refine ⟨l,b,c,hl.trans (size_mono A C₁ C' hA (le_max_left ..)).2,
    hb,hc, ?_, fun h n => ?_⟩
  · intro hEq i h n
    have hp := hc i h
    rw [hEq] at hp
    exact ordinaryFactor_zero hp n
  · have hEval : T.eval ![h,n] = F (QuotientGroup.mk (g.eval ![h,n])) := by
      change F (QuotientGroup.mk (N.exp (G.logPolynomial ![h,n]))) = _
      rw [hG]
      rfl
    have htensor (i : Fin l) : (∏ j, f i j ![h,n]) = b i n * c i h n := by
      rw [Fin.prod_univ_two, shiftFree_eval (hf i 0) h n]
    simpa only [hEval, htensor] using happ ![h,n]

open InvExtensionSpec
open private Q_mul_bound Q_mono one_le_Q two_le_Q ceil_Q_bound quotientPseudoMetric
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem nilpotent_of_filtration {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) : N.lowerCentral (k + 1) = ⊥ := by
  obtain ⟨L, _⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  exact lowerCentral_eq_bot L

private theorem controlledModel_of_filtration {N : NilpotentLieGroup.{u,v}} {k r d C : ℕ}
    {D : DegreeSet r} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (L : Filtration N D) {A : ℝ} (hA : 2 ≤ A)
    (h : ControlledFiltration B A C L) : ControlledModel B A (C + 1) := by
  have hQ := one_le_Q hA C
  have hCeil := Nat.le_ceil (Q A C)
  refine ⟨h.1.trans (size_mono A C (C + 1) hA (by omega)).1,
    ⌈Q A C⌉₊, ?_, by simpa using ceil_Q_bound hA C, ?_⟩
  · exact_mod_cast hQ.trans hCeil
  · intro i j l
    obtain ⟨q, hq, hq'⟩ := h.2.1 i j l
    exact ⟨q, hq, hq'.trans hCeil⟩


/-- A controlled function on the product can be approximated by controlled
tests on the individual quotients. Sample values go into the first factor. -/
theorem tensorize (r k m C p : ℕ) : ∃ C' : ℕ,
    ∀ (D : DegreeSet r) (S : Fin (m+1) → LowerSet (Fin r → ℕ))
      (N : Fin (m+1) → NilpotentLieGroup.{0,0})
      (M : ∀ j, FilteredNilmanifold (N j) D.bound) (d : Fin (m+1) → ℕ)
      (B : ∀ j, AdaptedIntegralBasis (M j) (d j))
      (L : ∀ j, Filtration (N j) (Graded.projectedDegreeSet D (S j)))
      (P : ∀ j, Trajectory (L j)) (A : ℝ) (F : (∀ j, (M j).Quotient) → ℂ),
      D.bound = k → 2 ≤ A →
      (∀ j, ControlledFiltration (B j) A C (L j)) →
      (∀ y, ‖F y‖ ≤ Q A C) →
      (∀ y z, dist (F y) (F z) ≤ Q A C * ‖fun j => (B j).quotientDistance (y j) (z j)‖) →
      ∃ (l : ℕ) (f : Fin l → Fin (m+1) → (Fin r → ℝ) → ℂ),
        (l : ℝ) ≤ Q A C' ∧ (∀ i j, IsMultidegreeFactor D (S j) A C' (f i j)) ∧
        ∀ x, ‖F (fun j => QuotientGroup.mk ((P j).eval x)) -
          ∑ i, ∏ j, f i j x‖ ≤ precision A p := by
  obtain ⟨C₀, hTensor⟩ := InvExtension.product.{0,0} (m+1) k k (C+1) p
  let H := max C C₀
  let C' := H + 2
  refine ⟨C', ?_⟩
  intro D S N M d B L P A F hD hA hL hF hLip
  subst k
  have hn j := nilpotent_of_filtration (M j)
  have hQ := Q_mono hA (show C ≤ C+1 by omega)
  obtain ⟨l, center, w, hCard, hRange, hWlip, _, _, _, _, hApprox⟩ :=
    hTensor A hA N d M B (fun j => ⟨hn j, controlledModel_of_filtration (B j) (L j) hA (hL j)⟩)
  classical
  let I := ∀ j, Fin (l j)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let sample (i : I) (j : Fin (m+1)) : ℂ := if j = 0 then F (fun a => center a (i a)) else 1
  let G (i : I) (j : Fin (m+1)) : ScalarTest (L j) (M j) :=
    ⟨P j, fun y => sample i j * (w j (i j) y : ℂ)⟩
  let f (i : Fin (Fintype.card I)) (j : Fin (m+1)) := (G (e.symm i) j).eval
  have hH₁ : C ≤ H := le_max_left ..
  have hH₂ : C₀ ≤ H := le_max_right ..
  have hH' : H ≤ C' := by dsimp [C']; omega
  have hBound (i : I) j : ‖sample i j‖ ≤ Q A H := by
    by_cases hj : j = 0
    · simpa only [sample, ite_eq_left hj] using (hF _).trans (Q_mono hA hH₁)
    · simpa only [sample, ite_eq_right hj, norm_one] using one_le_Q hA H
  have hk : 0 ≤ Q A H := (Real.exp_pos _).le
  refine ⟨Fintype.card I, f, hCard.trans (Q_mono hA (hH₂.trans hH')), ?_, ?_⟩
  · intro i j
    let a := e.symm i
    refine ⟨N j, Graded.projectedDegreeSet D (S j), M j, d j, B j, L j, G a j, rfl, rfl, hn j,
      ?_, rfl⟩
    have hDq := Q_mono hA (hH₁.trans hH')
    have hBoundDim := (size_mono A C C' hA (hH₁.trans hH')).1
    refine ⟨⟨(hL j).1.trans hBoundDim, ?_, ?_⟩,
      Q A H, Q A H * Q A H, hk, mul_nonneg hk hk, ?_, ?_, ?_⟩
    · intro i j' z
      obtain ⟨q, hq, hq'⟩ := (hL j).2.1 i j' z
      exact ⟨q, hq, hq'.trans hDq⟩
    · intro α hα
      obtain ⟨n, U, hn₁, hn₂, hU, hI, hSpan⟩ := (hL j).2.2 α hα
      exact ⟨n,U,hn₁.trans hBoundDim,hn₂.trans hBoundDim,
        fun i a => (hU i a).trans hDq,hI,hSpan⟩
    · have hprod := Q_mul_bound hA H H
      rw [max_self] at hprod
      have hsmall := Q_mono hA (show H ≤ H + 1 by omega)
      have h2 := two_le_Q hA (H+1)
      have hlast := Q_mul_bound hA (H+1) (H+1)
      rw [max_self] at hlast
      exact (add_le_add hsmall hprod).trans
        ((by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ Q A (H+1) from (Real.exp_pos _).le)] :
          Q A (H+1) + Q A (H+1) ≤ Q A (H+1) * Q A (H+1)).trans hlast)
    · intro y
      change ‖sample a j * (w j (a j) y : ℂ)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hRange j (a j) y).1]
      exact (mul_le_mul (hBound a j) (hRange j (a j) y).2
        (hRange j (a j) y).1 hk).trans_eq (mul_one _)
    · intro y z
      change ‖sample a j * (w j (a j) y : ℂ) - sample a j * (w j (a j) z : ℂ)‖ ≤ _
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
      have hd : 0 ≤ (B j).quotientDistance y z := by
        letI inst := quotientPseudoMetric (B j)
        exact @dist_nonneg _ inst y z
      calc
        _ ≤ Q A H * (Q A C₀ * (B j).quotientDistance y z) :=
          mul_le_mul (hBound a j) (hWlip j (a j) y z) dist_nonneg hk
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Q_mono hA hH₂) hd) hk
  · intro x
    let y : ∀ j, (M j).Quotient := fun j => QuotientGroup.mk ((P j).eval x)
    have heach (i : I) :
        (∏ j, (G i j).eval x) = F (fun j => center j (i j)) * ∏ j, (w j (i j) (y j) : ℂ) := by
      change (∏ j, sample i j * (w j (i j) (y j) : ℂ)) = _
      rw [Finset.prod_mul_distrib, Finset.prod_eq_single (0 : Fin (m+1))]
      · simp [sample]
      · intro j _ hj
        simp [sample, hj]
      · simp
    have hsum : (∑ i, ∏ j, f i j x) = ∑ i : I, ∏ j, (G i j).eval x :=
      e.symm.sum_comp (fun i => ∏ j, (G i j).eval x)
    rw [hsum]
    simp_rw [heach]
    simpa only [dist_eq_norm] using hApprox F (fun y => (hF y).trans hQ)
      (fun y z => (hLip y z).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))) y

open private project_apply mem_supported from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

/-- Compatible points of the projected coordinate grids are projections of
a single point of the full grid. -/
theorem glue_projected_grids
    {N : NilpotentLieGroup.{u,v}} {r m q : ℕ} {D : DegreeSet r} {L : Filtration N D}
    (b : ComponentBases L) (S : Fin m → LowerSet (Fin r → ℕ))
    (cover : ∀ a : Tag D, ∃ j, index a ∈ S j)
    (y : ∀ j, supported L (S j : Set (Fin r → ℕ)))
    (hy : ∀ j, (y j : Model L) ∈ grid b q)
    (agree : ∀ j k a, index a ∈ S j → index a ∈ S k → (y j).val a = (y k).val a) :
    ∃ x : supported L Set.univ, x.val ∈ grid b q ∧
      ∀ j, project L (S j : Set (Fin r → ℕ)) x.val = (y j).val := by
  classical
  choose j hj using cover
  let x : Model L := fun a => (y (j a)).val a
  have hx : x ∈ supported L Set.univ :=
    mem_supported.mpr fun a ha => (ha (Set.mem_univ _)).elim
  refine ⟨⟨x,hx⟩, fun a i => hy (j a) a i, ?_⟩
  intro k
  funext a
  rw [project_apply]
  by_cases ha : index a ∈ S k
  · exact (ite_eq_left ha).trans (agree _ _ a (hj a) ha)
  · exact (ite_eq_right ha).trans ((mem_supported.mp (y k).property a ha).symm)

/-- Any disagreement between shared grid coordinates has magnitude at least
the grid spacing. -/
theorem grid_coordinate_eq_of_close
    {N : NilpotentLieGroup.{u,v}} {r q : ℕ} {D : DegreeSet r} {L : Filtration N D}
    {b : ComponentBases L} {x y : Model L} (hx : x ∈ grid b q) (hy : y ∈ grid b q)
    (a : Tag D) (h : ∀ i, |(b.basis a).repr (x a) i - (b.basis a).repr (y a) i| < (q : ℝ)) :
    x a = y a := by
  apply (b.basis a).repr.injective
  ext i
  obtain ⟨z, hz⟩ := hx a i
  obtain ⟨w, hw⟩ := hy a i
  by_contra hne
  have hzw : z ≠ w := by
    intro hEq
    exact hne (hz.trans (hEq ▸ hw.symm))
  have hGap : (1 : ℤ) ≤ |z - w| := by
    rcases lt_or_gt_of_ne hzw with hF | hF
    · rw [abs_of_neg (sub_neg.mpr hF)]
      omega
    · rw [abs_of_pos (sub_pos.mpr hF)]
      omega
  have hGap' : (1 : ℝ) ≤ |(z : ℝ) - (w : ℝ)| := by exact_mod_cast hGap
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hi := h i
  rw [hz, hw, ← mul_sub, abs_mul, abs_of_nonneg hq] at hi
  have hh := mul_le_mul_of_nonneg_left hGap' hq
  linarith

/-- A family of homomorphisms gives an injection on right cosets when their
lattices have exactly the specified common pullback. -/
theorem quotient_family_injective
    {G : NilpotentLieGroup.{u,v}} {k m : ℕ} {X : FilteredNilmanifold G k}
    {P : Fin m → NilpotentLieGroup.{0,0}}
    {Y : ∀ j, FilteredNilmanifold (P j) k}
    (f : ∀ j, G.G →* (P j).G)
    (hf : ∀ g : G.G, g ∈ X.lattice ↔ ∀ j, f j g ∈ (Y j).lattice) :
    Function.Injective
      (fun x : X.Quotient => fun j =>
        Graded.quotientMap (f j) (fun g h => (hf g).mp h j) x) := by
  intro x y
  refine Quotient.inductionOn₂' x y ?_
  intro g h hEq
  apply QuotientGroup.eq.mpr
  apply (hf _).mpr
  intro j
  simpa only [Graded.quotientMap_mk, map_mul, map_inv] using
    QuotientGroup.eq.mp (congrFun hEq j)

open private extend_bounded_real from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension

private theorem product_dist_eq {m k : ℕ} {N : Fin m → NilpotentLieGroup.{0,0}}
    {X : ∀ j, FilteredNilmanifold (N j) k} {d : Fin m → ℕ}
    (B : ∀ j, AdaptedIntegralBasis (X j) (d j)) (x y : ∀ j, (X j).Quotient) :
    letI : ∀ j, PseudoMetricSpace (X j).Quotient := fun j => quotientPseudoMetric (B j)
    dist x y = ‖fun j => (B j).quotientDistance (x j) (y j)‖ := by
  letI : ∀ j, PseudoMetricSpace (X j).Quotient := fun j => quotientPseudoMetric (B j)
  have hpos (j : Fin m) : 0 ≤ (B j).quotientDistance (x j) (y j) :=
    @dist_nonneg _ (quotientPseudoMetric (B j)) _ _
  apply le_antisymm
  · exact (dist_pi_le_iff (norm_nonneg _)).mpr (fun j => by
      change (B j).quotientDistance (x j) (y j) ≤ _
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos j)] using
        norm_le_pi_norm (fun i => (B i).quotientDistance (x i) (y i)) j)
  · exact (pi_norm_le_iff_of_nonneg dist_nonneg).mpr (fun j => by
      change ‖(B j).quotientDistance (x j) (y j)‖ ≤ dist x y
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos j)]
      exact dist_le_pi_dist x y j)

/-- Extension from a subset of the product, using the maximum of the
quotient distances. -/
theorem extend_product {m k : ℕ} {N : Fin m → NilpotentLieGroup.{0,0}}
    {X : ∀ j, FilteredNilmanifold (N j) k} {d : Fin m → ℕ}
    (B : ∀ j, AdaptedIntegralBasis (X j) (d j)) {S : Set (∀ j, (X j).Quotient)}
    (F : S → ℂ) {b L : ℝ} (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hSup : ∀ x, ‖F x‖ ≤ b)
    (hLip : ∀ x y, dist (F x) (F y) ≤ L *
      ‖fun j => (B j).quotientDistance (x.val j) (y.val j)‖) :
    ∃ G : (∀ j, (X j).Quotient) → ℂ,
      (∀ x : S, G x.val = F x) ∧ (∀ x, ‖G x‖ ≤ 2 * b) ∧
      ∀ x y, dist (G x) (G y) ≤ (2 * L) *
        ‖fun j => (B j).quotientDistance (x j) (y j)‖ := by
  letI : ∀ j, PseudoMetricSpace (X j).Quotient := fun j => quotientPseudoMetric (B j)
  let K : NNReal := ⟨L, hL⟩
  have hK : (K : ℝ) = L := rfl
  obtain ⟨R, hR, hbR, hRLip⟩ := extend_bounded_real (fun x => (F x).re) (K := K)
    (fun x => (Complex.abs_re_le_norm _).trans (hSup x))
    (fun x y => by
      rw [Real.dist_eq, ← Complex.sub_re, product_dist_eq B, hK]
      exact (Complex.abs_re_le_norm _).trans (by simpa only [dist_eq_norm] using hLip x y))
    hb
  obtain ⟨I, hI, hbI, hILip⟩ := extend_bounded_real (fun x => (F x).im) (K := K)
    (fun x => (Complex.abs_im_le_norm _).trans (hSup x))
    (fun x y => by
      rw [Real.dist_eq, ← Complex.sub_im, product_dist_eq B, hK]
      exact (Complex.abs_im_le_norm _).trans (by simpa only [dist_eq_norm] using hLip x y))
    hb
  refine ⟨fun x => (R x : ℂ) + (I x : ℂ) * Complex.I, ?_, ?_, ?_⟩
  · intro x
    simp only [hR x, hI x, Complex.re_add_im]
  · intro x
    refine (norm_add_le _ _).trans ?_
    simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, two_mul] using
      add_le_add (hbR x) (hbI x)
  · intro x y
    have h := add_le_add (hRLip.dist_le_mul x y) (hILip.dist_le_mul x y)
    rw [dist_eq_norm, dist_eq_norm, ← add_mul, product_dist_eq B, hK] at h
    rw [dist_eq_norm, show (R x : ℂ) + (I x : ℂ) * Complex.I -
        ((R y : ℂ) + (I y : ℂ) * Complex.I) =
        ((R x - R y : ℝ) : ℂ) + ((I x - I y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, two_mul] using h

private def taggedLog {N : NilpotentLieGroup.{u,v}} {r q : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {b : ComponentBases L} {S : Set (Fin r → ℕ)}
    (G : GridModel b q S) (g : G.group.G) : supported L S :=
  G.coordinates.symm (G.group.log g)

private theorem exp_taggedLog {N : NilpotentLieGroup.{u,v}} {r q : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {b : ComponentBases L} {S : Set (Fin r → ℕ)}
    (G : GridModel b q S) (g : G.group.G) : G.expCoordinates (taggedLog G g) = g := by
  simp only [GridModel.expCoordinates, taggedLog, LinearEquiv.apply_symm_apply]
  exact (Bch.diffeomorphism G.group).2.1 g

private theorem taggedLog_exp {N : NilpotentLieGroup.{u,v}} {r q : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {b : ComponentBases L} {S : Set (Fin r → ℕ)}
    (G : GridModel b q S) (x : supported L S) : taggedLog G (G.expCoordinates x) = x := by
  unfold GridModel.expCoordinates taggedLog
  rw [(Bch.diffeomorphism G.group).1 (G.coordinates x), LinearEquiv.symm_apply_apply]

/-- Local lattice matches in every projected quotient lift to a simultaneous
match when their shared logarithmic coordinates lie within half a grid spacing
of the same reference point. -/
theorem lift_projected_matches
    {N : NilpotentLieGroup.{u,v}} {r m q : ℕ} {D : DegreeSet r} {L : Filtration N D}
    {b : ComponentBases L} (S : Fin m → LowerSet (Fin r → ℕ))
    (G : GridModel b q Set.univ) (P : ∀ j, GridModel b q (S j : Set (Fin r → ℕ)))
    (f : ∀ j, G.group.G →* (P j).group.G)
    (hf : ∀ j g, (taggedLog (P j) (f j g)).val =
      project L (S j : Set (Fin r → ℕ)) (taggedLog G g).val)
    (cover : ∀ a : Tag D, ∃ j, index a ∈ S j)
    (τ : Model L) (γ : ∀ j, (P j).space.lattice) {ε : ℝ}
    (hε : 2 * ε < (q : ℝ))
    (hNear : ∀ j a, index a ∈ S j → ∀ i,
      |(b.basis a).repr ((taggedLog (P j) (γ j)).val a) i -
        (b.basis a).repr (τ a) i| ≤ ε) :
    ∃ δ : G.space.lattice, ∀ j, f j δ = γ j := by
  let y (j : Fin m) := taggedLog (P j) (γ j)
  have hy (j) : (y j : Model L) ∈ grid b q := by
    apply ((P j).lattice_coordinates (y j)).mp
    change (P j).expCoordinates (taggedLog (P j) (γ j)) ∈ _
    rw [exp_taggedLog]
    exact (γ j).property
  have agree (j k) (a : Tag D) (hj : index a ∈ S j) (hk : index a ∈ S k) :
      (y j).val a = (y k).val a := by
    apply grid_coordinate_eq_of_close (hy j) (hy k) a
    intro i
    let z := (b.basis a).repr (τ a) i
    let v := (b.basis a).repr ((y j).val a) i
    let w := (b.basis a).repr ((y k).val a) i
    change |v - w| < (q : ℝ)
    calc
      _ = |(v - z) + -(w - z)| := by congr 1; ring
      _ ≤ |v - z| + |w - z| := by
        simpa only [abs_neg] using abs_add_le (v - z) (-(w - z))
      _ ≤ ε + ε := add_le_add (hNear j a hj i) (hNear k a hk i)
      _ < _ := by linarith
  obtain ⟨x,hx,hProj⟩ := glue_projected_grids b S cover y hy agree
  let δ : G.space.lattice := ⟨G.expCoordinates x, (G.lattice_coordinates x).mpr hx⟩
  refine ⟨δ, fun j => ?_⟩
  have hEq : taggedLog (P j) (f j δ) = y j := Subtype.ext (by
    rw [hf, show taggedLog G (δ : G.group.G) = x from taggedLog_exp G x, hProj])
  exact ((exp_taggedLog (P j) (f j δ)).symm.trans (congrArg (P j).expCoordinates hEq)).trans
    (exp_taggedLog (P j) (γ j))

open private TaggedRealization TaggedRealization.mk referenceBasis packedDim ComponentIndex reference_height reference_group_grid
  reference_repr rational_reference_filtration reference_support_span controlled_reference_span
  cutoffMonotone card_control height_weaken count_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private abbrev gridRealization {N : NilpotentLieGroup.{u,v}} {r q : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {b : ComponentBases L} {S : Set (Fin r → ℕ)}
    (G : GridModel b q S) : TaggedRealization L S :=
  TaggedRealization.mk G.group G.space.toFilteredLieGroup G.coordinates
    (nilpotent_of_filtration G.space) G.ordinary_coordinates G.bracket_coordinates

private theorem nilmanifold_eq_of_lattice_layers
    {N : NilpotentLieGroup.{u,v}} {k : ℕ} {X Y : FilteredNilmanifold N k}
    (hΓ : X.lattice = Y.lattice) (hLayers : X.layer = Y.layer) : X = Y := by
  cases X
  cases Y
  cases hΓ
  cases hLayers
  rfl

/-- Choose the integral basis together with quantitative changes of basis
to and from the original tagged coordinates. -/
private theorem tagged_integral_basis (K C : ℕ) : ∃ E : ℕ, C ≤ E ∧
    ∀ {N : NilpotentLieGroup.{u,v}} {r k d q : ℕ} {D : DegreeSet r}
      {L : Filtration N D} {S : Set (Fin r → ℕ)} {X : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis X d) (b : ComponentBases L)
      (G : GridModel b q S) (A : ℝ),
      2 ≤ A → D.bound ≤ K → 0 < q → (q : ℝ) ≤ Q A C → IsControlledBasis b B A C →
      let b₀ := referenceBasis (gridRealization G) b
      ∃ E' : AdaptedIntegralBasis G.space (packedDim b S),
        ControlledFiltration E' A E G.filtration ∧
        (∀ i j, RationalEntryHeightAtMost (b₀.repr (E'.basis i) j) (Q A E)) ∧
        (∀ i j, RationalEntryHeightAtMost (E'.basis.repr (b₀ i) j) (Q A E)) := by
  classical
  choose E hE using fun j : Fin (K+1) => InvGrid.adaptedGrid.{0,0} K j.val C
  let U := max C (Finset.univ.sup E)
  refine ⟨U, le_max_left _ _, ?_⟩
  intro N r k d q D L S X B b G A hA hD hq hqC hb
  dsimp only
  let R := gridRealization G
  let j : Fin (K+1) := ⟨D.bound, Nat.lt_succ_of_le hD⟩
  let a := referenceBasis R b
  have hj : E j ≤ U := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  have hCU : C ≤ U := le_max_left _ _
  have hd : ControlledCount A C (packedDim b S) := card_control hb.1 (Graded.packed_card b S)
  have hΓ : (G.space.lattice : Set G.group.G) =
      GridsSpec.expCoords a '' GridsSpec.Grid (packedDim b S) q := by
    ext g
    rw [← exp_taggedLog G g]
    exact (G.lattice_coordinates _).trans (reference_group_grid R b q _).symm
  obtain ⟨Y, YB, hY, hLayer, hBracket, hFwd, hRev⟩ :=
    hE j A hA G.group (packedDim b S) a G.space.toFilteredLieGroup q G.space.lattice
      (cutoffMonotone (nilpotent_of_filtration G.space) hD) hd hq hqC (reference_height R b B hA hb)
      (rational_reference_filtration R b (one_le_Q hA C)) hΓ
  have hSame : Y = G.space := nilmanifold_eq_of_lattice_layers hY (funext hLayer)
  subst Y
  refine ⟨YB, ⟨count_weaken hA hCU hd, fun i j l => height_weaken (hBracket i j l) (Q_mono hA hj),
    ?_⟩, fun i j => height_weaken (hFwd i j) (Q_mono hA hj),
    fun i j => height_weaken (hRev i j) (Q_mono hA hj)⟩
  intro α hα
  let I : Set (Fin (packedDim b S)) :=
    {i | α ≤ index ((Fintype.equivFin (ComponentIndex b S)).symm i).1.val}
  have hSpan : G.filtration.layer α = Submodule.span ℝ (a '' I) := by
    have h := reference_support_span R b (Set.Ici α)
    change ((tail L α).comap (supported L S).subtype).map G.coordinates.toLinearMap =
      Submodule.span ℝ (a '' I) at h
    rw [← h]
    ext z
    obtain ⟨x,rfl⟩ := G.coordinates.surjective z
    rw [G.layer_coordinates, ite_eq_left hα, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply]
    rfl
  rw [hSpan]
  exact controlled_reference_span a YB.basis I (count_weaken hA hCU hd)
    (fun i j => height_weaken (hRev i j) (Q_mono hA hj))

open private coset_small_match coset_le_match quotient_bound_from_matches
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension

private theorem tagged_quotient_lipschitz
    {N : NilpotentLieGroup.{u,v}} {r m q : ℕ} {D : DegreeSet r} {L : Filtration N D}
    {b : ComponentBases L} (S : Fin m → LowerSet (Fin r → ℕ))
    (G : GridModel b q Set.univ) (P : ∀ j, GridModel b q (S j : Set (Fin r → ℕ)))
    (f : ∀ j, G.group.G →* (P j).group.G)
    (hΓ : ∀ g : G.group.G, g ∈ G.space.lattice ↔ ∀ j, f j g ∈ (P j).space.lattice)
    (hf : ∀ j g, (taggedLog (P j) (f j g)).val =
      project L (S j : Set (Fin r → ℕ)) (taggedLog G g).val)
    (cover : ∀ a : Tag D, ∃ j, index a ∈ S j)
    {d : ℕ} (B : AdaptedIntegralBasis G.space d)
    {d' : Fin m → ℕ} (E : ∀ j, AdaptedIntegralBasis (P j).space (d' j))
    (H : ℝ) (hH : 1 ≤ H) (hq : 0 < q)
    (Rep : G.group.G → Prop)
    (hRep : ∀ x : G.space.Quotient, ∃ g : G.group.G, QuotientGroup.mk g = x ∧ Rep g)
    (hNear : ∀ j g ε, (E j).chainDistance 1 g < ε → H * ε ≤ 1 →
      ‖ChartSpec.logCoords (E j).basis g‖ ≤ H * ε)
    (hPerturb : ∀ j x y, Rep x → Rep y → ∀ w : (P j).group.G,
      ‖ChartSpec.logCoords (E j).basis w‖ ≤ 1 →
      ‖ChartSpec.logCoords (E j).basis ((f j x)⁻¹ * w * f j y) -
        ChartSpec.logCoords (E j).basis ((f j x)⁻¹ * f j y)‖ ≤
        H * ‖ChartSpec.logCoords (E j).basis w‖)
    (hRead : ∀ j (g h : (P j).group.G) (a : Tag D), index a ∈ S j → ∀ i,
      |(b.basis a).repr ((taggedLog (P j) g).val a) i -
       (b.basis a).repr ((taggedLog (P j) h).val a) i| ≤ H *
      ‖ChartSpec.logCoords (E j).basis g - ChartSpec.logCoords (E j).basis h‖)
    (hLog : ∀ g ε, 0 ≤ ε → (∀ j, ‖ChartSpec.logCoords (E j).basis (f j g)‖ ≤ ε) →
      ‖ChartSpec.logCoords B.basis g‖ ≤ H * ε)
    (hStep : ∀ g, ‖ChartSpec.logCoords B.basis g‖ ≤ 1 →
      B.chainDistance 1 g ≤ H * ‖ChartSpec.logCoords B.basis g‖)
    (O : G.space.Quotient → ℂ) (hSup : ∀ x, ‖O x‖ ≤ H)
    (hLip : ∀ x y, dist (O x) (O y) ≤ H * B.quotientDistance x y) :
    let ι (x : G.space.Quotient) (j : Fin m) :=
      Graded.quotientMap (f j) (fun g hg => (hΓ g).mp hg j) x
    ∀ x y, dist (O x) (O y) ≤ 8 * H ^ 4 *
      ‖fun j => (E j).quotientDistance (ι x j) (ι y j)‖ := by
  intro ι x y
  obtain ⟨x,rfl,hx⟩ := hRep x
  obtain ⟨y,rfl,hy⟩ := hRep y
  let K := 8 * H ^ 4
  let cutoff := 1 / (4 * H ^ 3)
  have hH₀ : 0 < H := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcut : 2 * H ≤ K * cutoff := by
    dsimp [K, cutoff]
    rw [← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (by positivity : 0 < 4 * H ^ 3)).mpr
    ring_nf
    exact le_rfl
  have hsize : dist (O (QuotientGroup.mk x)) (O (QuotientGroup.mk y)) ≤ 2 * H := by
    rw [dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hSup _) (hSup _))
  refine quotient_bound_from_matches hK hcut hsize
    (‖fun j => (E j).quotientDistance (ι (QuotientGroup.mk x) j) (ι (QuotientGroup.mk y) j)‖ : ℝ) ?_
  intro ε hε hεcut
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hε.le
  have heq := (le_div_iff₀ (by positivity : 0 < 4 * H ^ 3)).mp hεcut
  have hpow (n : ℕ) (hn : n ≤ 3) : H ^ n * ε ≤ H ^ 3 * ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH hn) hε₀
  have h₁ : H * ε ≤ 1 := by linarith only [heq, hpow 1 (by decide), pow_one H]
  have h₂ : H ^ 2 * ε ≤ 1 := by linarith only [heq, hpow 2 (by decide)]
  have h₃ : 2 * (H ^ 3 * ε) < (q : ℝ) := by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith only [heq, hq']
  have hMatch (j : Fin m) :
      ∃ γ : (P j).space.lattice, (E j).chainDistance 1 (f j x * γ * (f j y)⁻¹) < ε := by
    apply coset_small_match (E j)
    have hd : 0 ≤ (E j).quotientDistance (ι (QuotientGroup.mk x) j) (ι (QuotientGroup.mk y) j) :=
      @dist_nonneg _ (quotientPseudoMetric (E j)) _ _
    have h := norm_le_pi_norm (fun j =>
      (E j).quotientDistance (ι (QuotientGroup.mk x) j) (ι (QuotientGroup.mk y) j)) j
    have hε' := (by simpa only [Real.norm_eq_abs, abs_of_nonneg hd] using h :
      (E j).quotientDistance (ι (QuotientGroup.mk x) j) (ι (QuotientGroup.mk y) j) ≤ _)
    exact hε'.trans_lt hε
  choose γ hγ using hMatch
  let w (j : Fin m) := f j x * (γ j : (P j).group.G) * (f j y)⁻¹
  have hw (j) : ‖ChartSpec.logCoords (E j).basis (w j)‖ ≤ H * ε :=
    hNear j _ ε (hγ j) h₁
  have hSmall (j) : ‖ChartSpec.logCoords (E j).basis (γ j) -
      ChartSpec.logCoords (E j).basis (f j (x⁻¹ * y))‖ ≤ H * (H * ε) := by
    have h := hPerturb j x y hx hy (w j) ((hw j).trans h₁)
    have he : (f j x)⁻¹ * w j * f j y = γ j := by dsimp [w]; group
    rw [he, ← map_inv, ← map_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hw j) hH₀.le)
  obtain ⟨δ,hδ⟩ := lift_projected_matches S G P f hf cover (taggedLog G (x⁻¹ * y)).val γ h₃
    (fun j a ha i => by
      have h := (hRead j (γ j) (f j (x⁻¹ * y)) a ha i).trans
        (mul_le_mul_of_nonneg_left (hSmall j) hH₀.le)
      rw [hf, project_apply, ite_eq_left (show index a ∈ (S j : Set _) from ha)] at h
      convert h using 1
      ring)
  let g := x * (δ : G.group.G) * y⁻¹
  have hg := hLog g (H * ε) (mul_nonneg hH₀.le hε₀) (fun j => by
    simpa only [g, map_mul, map_inv, hδ] using hw j)
  have hg' : ‖ChartSpec.logCoords B.basis g‖ ≤ H ^ 2 * ε :=
    hg.trans_eq (by ring)
  calc
    _ ≤ H * B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) := hLip _ _
    _ ≤ H * B.chainDistance 1 g := mul_le_mul_of_nonneg_left (coset_le_match B x y δ) hH₀.le
    _ ≤ H * (H * (H ^ 2 * ε)) :=
      mul_le_mul_of_nonneg_left ((hStep g (hg'.trans h₂)).trans
        (mul_le_mul_of_nonneg_left hg' hH₀.le)) hH₀.le
    _ = H ^ 4 * ε := by ring
    _ ≤ K * ε := by dsimp [K]; nlinarith [mul_nonneg (pow_nonneg hH₀.le 4) hε₀]

open private model_box_reps model_local_bounds multiplication_bounds short_chain_log
  logCoords_one logCoords_inv MultiplicationBounds.size
  MultiplicationBounds.left MultiplicationBounds.right power_le_Q Q_pow_card_bound
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvExtension
open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
open private chainDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem basis_map_norm
    {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {d e C : ℕ} (B : Module.Basis (Fin d) ℝ V) (E : Module.Basis (Fin e) ℝ W)
    (f : V →ₗ[ℝ] W) {A : ℝ} (hA : 2 ≤ A) (hd : ControlledCount A C d)
    (hf : ∀ i j, RationalEntryHeightAtMost (E.repr (f (B i)) j) (Q A C)) (z : V) :
    ‖E.equivFun (f z)‖ ≤ Q A (C + 1) * ‖B.equivFun z‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mpr
  intro j
  have hh (i : Fin d) : ‖E.repr (f (B i)) j‖ ≤ Q A C := by
    obtain ⟨q, hq, hq'⟩ := hf i j
    rw [← hq]
    exact (rational_norm_le_height q).trans hq'
  have he : E.equivFun (f z) j = ∑ i, B.equivFun z i * E.repr (f (B i)) j := by
    conv_lhs => rw [← B.sum_equivFun z]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_apply]
  rw [he]
  calc
    _ ≤ ∑ i : Fin d, ‖B.equivFun z i * E.repr (f (B i)) j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ‖B.equivFun z‖ * Q A C := by
      exact Finset.sum_le_sum fun i _ => (norm_mul _ _).trans_le
        (mul_le_mul (norm_le_pi_norm _ i) (hh i) (norm_nonneg _) (norm_nonneg _))
    _ = ((d : ℝ) * Q A C) * ‖B.equivFun z‖ := by simp [mul_assoc, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right (hd.trans (power_le_Q hA C)) (Real.exp_pos _).le).trans
        (by simpa only [Q, max_self] using Q_mul_bound hA C C)

private theorem metric_local_estimates (s k c R : ℕ) : ∃ E : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {X : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis X d) {A : ℝ}, 2 ≤ A →
      N.lowerCentral (s + 1) = ⊥ → ControlledModel B A c →
      (∀ g, ‖ChartSpec.logCoords B.basis g‖ ≤ 1 →
        B.chainDistance 1 g ≤ Q A E * ‖ChartSpec.logCoords B.basis g‖) ∧
      (∀ g ε, B.chainDistance 1 g < ε → Q A E * ε ≤ 1 →
        ‖ChartSpec.logCoords B.basis g‖ ≤ Q A E * ε) ∧
      ∀ x y : N.G, ‖ChartSpec.logCoords B.basis x‖ ≤ Q A R →
        ‖ChartSpec.logCoords B.basis y‖ ≤ Q A R →
        ∀ w : N.G, ‖ChartSpec.logCoords B.basis w‖ ≤ 1 →
        ‖ChartSpec.logCoords B.basis (x⁻¹ * w * y) -
          ChartSpec.logCoords B.basis (x⁻¹ * y)‖ ≤
          Q A E * ‖ChartSpec.logCoords B.basis w‖ := by
  obtain ⟨C, hStep⟩ := model_local_bounds.{u,v} Grids.budget s k c
  obtain ⟨U, hMul⟩ := multiplication_bounds.{u,v} Grids.budget s k c R
  obtain ⟨V, hMul'⟩ := multiplication_bounds.{u,v} Grids.budget s k c (max U R)
  let E := max C (max U V) + 2
  refine ⟨E, ?_⟩
  intro N d X B A hA hN hB
  obtain ⟨hStep', hBack⟩ := hStep A hA N d X B hN hB
  have hU := hMul A hA N d X B hN hB
  have hV := hMul' A hA N d X B hN hB
  let log := ChartSpec.logCoords B.basis
  have hE₀ : C ≤ E := by dsimp [E]; omega
  have hE₁ : max U C + 1 ≤ E := by dsimp [E]; omega
  have hE₂ : max V U + 1 ≤ E := by dsimp [E]; omega
  have hQ := one_le_Q hA R
  have hz : ‖log (1 : N.G)‖ ≤ Q A R := by
    change ‖ChartSpec.logCoords B.basis (1 : N.G)‖ ≤ _
    rw [logCoords_one, norm_zero]
    exact (Real.exp_pos _).le
  refine ⟨fun g hg => (hBack g hg).trans
    (mul_le_mul_of_nonneg_right (Q_mono hA hE₀) (norm_nonneg _)), ?_, ?_⟩
  · intro g ε hg hε
    have he : 0 ≤ ε := (chainDistance_nonneg B 1 g).trans hg.le
    have hBnd := mul_le_mul_of_nonneg_right ((Q_mul_bound hA U C).trans (Q_mono hA hE₁)) he
    refine (short_chain_log B (one_le_Q hA C) (one_le_Q hA U) hStep' ?_ g hg
      (hBnd.trans hε)).trans hBnd
    intro x y hx hy
    have h := MultiplicationBounds.right hU x 1 y (hx.trans hQ) hz (hy.trans hQ)
    rw [one_mul, logCoords_one, sub_zero] at h
    exact h
  · intro x y hx hy w hw
    have hxi : ‖log x⁻¹‖ ≤ Q A R := by
      change ‖ChartSpec.logCoords B.basis x⁻¹‖ ≤ _
      rw [logCoords_inv, norm_neg]
      exact hx
    have h1 := MultiplicationBounds.left hU w 1 x⁻¹ (hw.trans hQ) hz hxi
    rw [mul_one, logCoords_one, sub_zero] at h1
    have hp := MultiplicationBounds.size hU x⁻¹ w hxi (hw.trans hQ)
    have h2 := MultiplicationBounds.right hV (x⁻¹ * w) x⁻¹ y
      (hp.trans (Q_mono hA (le_max_left _ _))) (hxi.trans (Q_mono hA (le_max_right _ _)))
      (hy.trans (Q_mono hA (le_max_right _ _)))
    exact (h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((Q_mul_bound hA V U).trans (Q_mono hA hE₂)) (norm_nonneg _))

open private packed_repr reference_apply from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private abbrev taggedBasis {N : NilpotentLieGroup.{u,v}} {r q : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {b : ComponentBases L} {S : Set (Fin r → ℕ)}
    (G : GridModel b q S) : Module.Basis (Fin (packedDim b S)) ℝ G.group.Algebra :=
  referenceBasis (gridRealization G) b

private theorem taggedLog_coord {N : NilpotentLieGroup.{u,v}} {r q : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {b : ComponentBases L} {S : Set (Fin r → ℕ)}
    (G : GridModel b q S) (g : G.group.G) (j : ComponentIndex b S) :
    ChartSpec.logCoords (taggedBasis G) g (Fintype.equivFin _ j) =
      (b.basis j.1.val).repr ((taggedLog G g).val j.1.val) j.2 := by
  have h := reference_repr (gridRealization G) b (taggedLog G g) j
  change (taggedBasis G).repr (G.coordinates (taggedLog G g)) (Fintype.equivFin _ j) = _ at h
  rw [taggedLog, LinearEquiv.apply_symm_apply] at h
  exact h.trans (packed_repr b S (taggedLog G g) j)

private theorem projected_log
    {N : NilpotentLieGroup.{u,v}} {r q : ℕ} {D : DegreeSet r} {L : Filtration N D}
    {b : ComponentBases L} {S : Set (Fin r → ℕ)}
    (G : GridModel b q Set.univ) (P : GridModel b q S)
    (f : G.group.G →* P.group.G)
    (hf : ∀ x, ∃ y : supported L S, y.val = project L S x.val ∧
      f (G.expCoordinates x) = P.expCoordinates y) (g : G.group.G) :
    (taggedLog P (f g)).val = project L S (taggedLog G g).val := by
  obtain ⟨y, hy, hEq⟩ := hf (taggedLog G g)
  rw [exp_taggedLog G g] at hEq
  rw [hEq, taggedLog_exp]
  exact hy

private theorem Q_pow_fixed {A : ℝ} (hA : 2 ≤ A) (C n : ℕ) :
    Q A C ^ n ≤ Q A (C + n) := by
  induction n with
  | zero => simpa using one_le_Q hA C
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans (by
      simpa only [Q, max_eq_left (Nat.le_add_right C n), Nat.add_succ, Nat.add_zero] using
        Q_mul_bound hA (C+n) C)

private theorem coordinate_bounds
    {N : NilpotentLieGroup.{u,v}} {r m q : ℕ} {D : DegreeSet r} {L : Filtration N D}
    {b : ComponentBases L} (S : Fin m → LowerSet (Fin r → ℕ))
    (G : GridModel b q Set.univ) (P : ∀ j, GridModel b q (S j : Set (Fin r → ℕ)))
    (f : ∀ j, G.group.G →* (P j).group.G)
    (hf : ∀ j g, (taggedLog (P j) (f j g)).val =
      project L (S j : Set (Fin r → ℕ)) (taggedLog G g).val)
    (cover : ∀ a : Tag D, ∃ j, index a ∈ S j)
    (B : AdaptedIntegralBasis G.space (packedDim b Set.univ))
    (E : ∀ j, AdaptedIntegralBasis (P j).space (packedDim b (S j : Set (Fin r → ℕ))))
    {A : ℝ} {C : ℕ} (hA : 2 ≤ A)
    (hd : ControlledCount A C (packedDim b Set.univ))
    (hd' : ∀ j, ControlledCount A C (packedDim b (S j : Set (Fin r → ℕ))))
    (hB₁ : ∀ i j, RationalEntryHeightAtMost ((taggedBasis G).repr (B.basis i) j) (Q A C))
    (hB₂ : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (taggedBasis G i) j) (Q A C))
    (hE₁ : ∀ j i k, RationalEntryHeightAtMost ((taggedBasis (P j)).repr ((E j).basis i) k) (Q A C))
    (hE₂ : ∀ j i k, RationalEntryHeightAtMost ((E j).basis.repr (taggedBasis (P j) i) k) (Q A C)) :
    let c := Q A (C+1)
    (∀ j g, ‖ChartSpec.logCoords (E j).basis (f j g)‖ ≤ c ^ 2 * ‖ChartSpec.logCoords B.basis g‖) ∧
    (∀ j (g h : (P j).group.G) (a : Tag D), index a ∈ S j → ∀ i,
      |(b.basis a).repr ((taggedLog (P j) g).val a) i -
       (b.basis a).repr ((taggedLog (P j) h).val a) i| ≤ c *
      ‖ChartSpec.logCoords (E j).basis g - ChartSpec.logCoords (E j).basis h‖) ∧
    ∀ g ε, 0 ≤ ε → (∀ j, ‖ChartSpec.logCoords (E j).basis (f j g)‖ ≤ ε) →
      ‖ChartSpec.logCoords B.basis g‖ ≤ c ^ 2 * ε := by
  intro c
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hProj (j) (g) :
      ‖ChartSpec.logCoords (taggedBasis (P j)) (f j g)‖ ≤ ‖ChartSpec.logCoords (taggedBasis G) g‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    obtain ⟨⟨⟨a,ha⟩,t⟩,rfl⟩ := (Fintype.equivFin (ComponentIndex b (S j : Set _))).surjective i
    change ‖ChartSpec.logCoords (taggedBasis (P j)) (f j g)
      (Fintype.equivFin _ ⟨⟨a,ha⟩,t⟩)‖ ≤ _
    rw [taggedLog_coord, hf, project_apply, ite_eq_left ha]
    rw [← taggedLog_coord G g ⟨⟨a,Set.mem_univ _⟩,t⟩]
    exact norm_le_pi_norm _ _
  refine ⟨?_, ?_, ?_⟩
  · intro j g
    have h₁ := basis_map_norm B.basis (taggedBasis G) LinearMap.id hA hd hB₁ (G.group.log g)
    have h₂ := basis_map_norm (taggedBasis (P j)) (E j).basis LinearMap.id hA (hd' j) (hE₂ j)
      ((P j).group.log (f j g))
    change ‖ChartSpec.logCoords (taggedBasis G) g‖ ≤ c * ‖ChartSpec.logCoords B.basis g‖ at h₁
    change ‖ChartSpec.logCoords (E j).basis (f j g)‖ ≤ c *
      ‖ChartSpec.logCoords (taggedBasis (P j)) (f j g)‖ at h₂
    exact (h₂.trans (mul_le_mul_of_nonneg_left ((hProj j g).trans h₁) hc)).trans_eq (by ring)
  · intro j g h a ha i
    let idx : ComponentIndex b (S j : Set _) := ⟨⟨a,ha⟩,i⟩
    rw [← taggedLog_coord (P j) g idx, ← taggedLog_coord (P j) h idx]
    have hb := basis_map_norm (E j).basis (taggedBasis (P j)) LinearMap.id hA (hd' j) (hE₁ j)
      ((P j).group.log g - (P j).group.log h)
    change ‖(taggedBasis (P j)).equivFun ((P j).group.log g - (P j).group.log h)‖ ≤ _ at hb
    rw [map_sub, map_sub] at hb
    change ‖ChartSpec.logCoords (taggedBasis (P j)) g - ChartSpec.logCoords (taggedBasis (P j)) h‖
      ≤ c * ‖ChartSpec.logCoords (E j).basis g - ChartSpec.logCoords (E j).basis h‖ at hb
    refine (norm_le_pi_norm
      (ChartSpec.logCoords (taggedBasis (P j)) g - ChartSpec.logCoords (taggedBasis (P j)) h)
      (Fintype.equivFin _ idx) : _).trans ?_
    · exact hb
  · intro g ε hε h
    have hBase : ‖ChartSpec.logCoords (taggedBasis G) g‖ ≤ c * ε := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc hε)).mpr
      intro i
      obtain ⟨⟨⟨a,ha⟩,t⟩,rfl⟩ := (Fintype.equivFin (ComponentIndex b Set.univ)).surjective i
      obtain ⟨j,hj⟩ := cover a
      have h' := basis_map_norm (E j).basis (taggedBasis (P j)) LinearMap.id hA (hd' j) (hE₁ j)
        ((P j).group.log (f j g))
      change ‖ChartSpec.logCoords (taggedBasis (P j)) (f j g)‖ ≤
        c * ‖ChartSpec.logCoords (E j).basis (f j g)‖ at h'
      have hCoordinate := norm_le_pi_norm (ChartSpec.logCoords (taggedBasis (P j)) (f j g))
        (Fintype.equivFin (ComponentIndex b (S j : Set _)) ⟨⟨a,hj⟩,t⟩)
      rw [taggedLog_coord, hf, project_apply] at hCoordinate
      simp only [ite_eq_left (show index a ∈ (S j : Set _) from hj)] at hCoordinate
      rw [taggedLog_coord G]
      exact hCoordinate.trans (h'.trans (mul_le_mul_of_nonneg_left (h j) hc))
    have h' := basis_map_norm (taggedBasis G) B.basis LinearMap.id hA hd hB₂ (G.group.log g)
    change ‖ChartSpec.logCoords B.basis g‖ ≤ c * ‖ChartSpec.logCoords (taggedBasis G) g‖ at h'
    exact (h'.trans (mul_le_mul_of_nonneg_left hBase hc)).trans_eq (by ring)

open private controlledFiltration_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private theorem evaluation_norm
    {N : NilpotentLieGroup.{u,v}} {r k d q C : ℕ} {D : DegreeSet r} {L : Filtration N D}
    {b : ComponentBases L} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (G : GridModel b q Set.univ)
    (e : G.group.G →* N.G) (he : ∀ x, e (G.expCoordinates x) = N.exp (evaluate L x.val))
    {A : ℝ} (hA : 2 ≤ A) (hb : IsControlledBasis b B A C)
    {C' : ℕ} (E : AdaptedIntegralBasis G.space (packedDim b Set.univ))
    (hC : C ≤ C')
    (hd : ControlledCount A C' (packedDim b Set.univ))
    (hE : ∀ i j, RationalEntryHeightAtMost ((taggedBasis G).repr (E.basis i) j) (Q A C'))
    (g : G.group.G) :
    ‖ChartSpec.logCoords B.basis (e g)‖ ≤ Q A (C'+1) ^ 2 * ‖ChartSpec.logCoords E.basis g‖ := by
  let ev : G.group.Algebra →ₗ[ℝ] N.Algebra :=
    (evaluate L).comp ((supported L Set.univ).subtype.comp G.coordinates.symm.toLinearMap)
  have hBasis (i j) : RationalEntryHeightAtMost (B.basis.repr (ev (taggedBasis G i)) j) (Q A C') := by
    obtain ⟨i,rfl⟩ := (Fintype.equivFin (ComponentIndex b Set.univ)).surjective i
    rw [taggedBasis, reference_apply]
    change RationalEntryHeightAtMost
      (B.basis.repr (evaluate L (G.coordinates.symm (G.coordinates (Graded.packedBasis b Set.univ i))).val) j)
      (Q A C')
    rw [LinearEquiv.symm_apply_apply]
    exact height_weaken (Graded.packed_eval_height B b hb Set.univ i j) (Q_mono hA hC)
  have hg : N.log (e g) = ev (G.group.log g) := by
    have hh := (congrArg e (exp_taggedLog G g).symm).trans (he (taggedLog G g))
    rw [hh, (Bch.diffeomorphism N).1]
    rfl
  have h₁ := basis_map_norm E.basis (taggedBasis G) LinearMap.id hA hd hE (G.group.log g)
  have h₂ := basis_map_norm (taggedBasis G) B.basis ev hA hd hBasis (G.group.log g)
  change ‖(taggedBasis G).equivFun (G.group.log g)‖ ≤
    Q A (C'+1) * ‖ChartSpec.logCoords E.basis g‖ at h₁
  change ‖B.basis.equivFun (N.log (e g))‖ ≤ _
  rw [hg]
  exact (h₂.trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)).trans_eq (by ring)

private theorem pullback_observable
    {N : NilpotentLieGroup.{u,v}} {P : NilpotentLieGroup.{0,0}} {k l d n : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
    (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y n)
    (e : P.G →* N.G) (he : ∀ g ∈ Y.lattice, e g ∈ X.lattice)
    (a : N.G) (F : X.Quotient → ℂ) {s L H J : ℝ}
    (hL : 0 ≤ L) (hH : 1 ≤ H) (hJ : 0 < J)
    (hSup : ∀ x, ‖F x‖ ≤ s)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L * B.quotientDistance x y)
    (hMap : ∀ g, ‖ChartSpec.logCoords B.basis (e g)‖ ≤ J * ‖ChartSpec.logCoords E.basis g‖)
    (hConj : ∀ w, ‖ChartSpec.logCoords B.basis w‖ ≤ 1 →
      ‖ChartSpec.logCoords B.basis (a * w * a⁻¹)‖ ≤ H * ‖ChartSpec.logCoords B.basis w‖)
    (hStep : ∀ g, ‖ChartSpec.logCoords B.basis g‖ ≤ 1 →
      B.chainDistance 1 g ≤ H * ‖ChartSpec.logCoords B.basis g‖) :
    let O (x : Y.Quotient) := F (a • Graded.quotientMap e he x)
    (∀ x, ‖O x‖ ≤ s) ∧
    ∀ x y, dist (O x) (O y) ≤ ((n : ℝ) * (L * (H * (H * J)))) * E.quotientDistance x y := by
  intro O
  refine ⟨fun x => hSup _, ?_⟩
  intro x y
  rw [dist_eq_norm]
  have hH₀ : 0 < H := by linarith
  have hε : 0 < 1 / (H * J) := by positivity
  have hK : 0 ≤ L * (H * (H * J)) := by positivity
  refine InvMulti.observableLipschitzFromRadial E O (1 / (H * J)) _ hε hK ?_ x y
  intro i t ht x
  let w := e (P.exp (t • E.basis i))
  have hSource : ‖ChartSpec.logCoords E.basis (P.exp (t • E.basis i))‖ ≤ |t| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro j
    change ‖E.basis.repr (P.log (P.exp (t • E.basis i))) j‖ ≤ _
    rw [(Bch.diffeomorphism P).1, map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply]
    split_ifs <;> simp [Real.norm_eq_abs]
  have hW : ‖ChartSpec.logCoords B.basis w‖ ≤ J * |t| :=
    (hMap _).trans (mul_le_mul_of_nonneg_left hSource hJ.le)
  have hBound : H * (J * |t|) ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < H * J)).mp ht
    nlinarith only [hh]
  have hBound' : J * |t| ≤ 1 := by
    exact ((one_mul (J * |t|)).symm.le.trans
      (mul_le_mul_of_nonneg_right hH (mul_nonneg hJ.le (abs_nonneg _)))).trans hBound
  have hMove := (hConj w (hW.trans hBound')).trans (mul_le_mul_of_nonneg_left hW hH₀.le)
  change ‖F (QuotientGroup.mk (a * e (P.exp (t • E.basis i) * x))) -
    F (QuotientGroup.mk (a * e x))‖ ≤ _
  rw [map_mul]
  rw [mul_assoc L]
  refine (hLip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
  have hmatch := coset_le_match B (a * (w * e x)) (a * e x) ⟨1, X.lattice.one_mem⟩
  have heq : (a * (w * e x)) * 1 * (a * e x)⁻¹ = a * w * a⁻¹ := by group
  rw [heq] at hmatch
  exact (hmatch.trans ((hStep _ (hMove.trans hBound)).trans
    (mul_le_mul_of_nonneg_left hMove hH₀.le))).trans_eq (by ring)

set_option maxHeartbeats 2500000 in
private theorem splitting_at_degree.{a,b} (r K s k m C p : ℕ) : ∃ C' : ℕ,
    ∀ {N : NilpotentLieGroup.{a,b}} {d : ℕ} {D : DegreeSet r}
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (L : Filtration N D) (F : ScalarTest L M) (S : Fin (m+1) → LowerSet (Fin r → ℕ))
      (A : ℝ),
      2 ≤ A → D.bound = K → N.lowerCentral (s+1) = ⊥ → F.IsControlled B A C →
      (∀ α ∈ D.indices, ∃ j, α ∈ S j) →
      ∃ (l : ℕ) (f : Fin l → Fin (m+1) → (Fin r → ℝ) → ℂ),
        (l : ℝ) ≤ Q A C' ∧ (∀ i j, IsMultidegreeFactor D (S j) A C' (f i j)) ∧
        ∀ x, ‖F.eval x - ∑ i, ∏ j, f i j x‖ ≤ precision A p := by
  obtain ⟨Cg, hGrids⟩ := Graded.lattice.{a,b} r K s k C (m+1)
  obtain ⟨Cb, hCgCb, hBasis⟩ := tagged_integral_basis.{a,b} K Cg
  obtain ⟨Rn, hRepN⟩ := model_box_reps.{a,b} Grids.budget Grids.fundamentalBox s k (C+1)
  obtain ⟨Rg, hRepG⟩ := model_box_reps.{0,0} Grids.budget Grids.fundamentalBox K K (Cb+1)
  obtain ⟨En, hMetricN⟩ := metric_local_estimates.{a,b} s k (C+1) Rn
  let Rproj := max (Cb+3) Rg + 1
  obtain ⟨Eg, hMetricG⟩ := metric_local_estimates.{0,0} K K (Cb+1) Rproj
  let E₀ := C + Cb + Rg + En + Eg + 4
  let E₁ := E₀ + 5
  obtain ⟨C', hTensor⟩ := tensorize r K m (E₁ + 8) p
  refine ⟨C', ?_⟩
  intro N d D M B L F S A hA hD hs hF cover
  subst K
  let H₀ := Q A E₀
  let H := Q A E₁
  have hpos : 0 < H₀ := Real.exp_pos _
  have hH : 1 ≤ H := one_le_Q hA _
  have hH₂ : 2 ≤ H := two_le_Q hA _
  have widen₀ {n : ℕ} (hn : n ≤ E₀) : Q A n ≤ H₀ := Q_mono hA hn
  have widen {n : ℕ} (hn : n ≤ E₀) : Q A n ≤ H := Q_mono hA (hn.trans (Nat.le_add_right _ _))
  have hCg : ControlledModel B A (C+1) := controlledModel_of_filtration B L hA hF.1
  obtain ⟨repN, _⟩ := hRepN A hA N d M B hs hCg
  obtain ⟨a, ha, haBound⟩ := repN (QuotientGroup.mk (F.trajectory.eval 0))
  let γ := a⁻¹ * F.trajectory.eval 0
  have hγ : γ ∈ M.lattice := QuotientGroup.eq.mp ha
  have heval₀ : F.trajectory.eval 0 = a * γ := by simp [γ]
  obtain ⟨traj,hNorm,hTraj⟩ := InvMulti.normalizeTrajectory F.trajectory s hs a γ heval₀
  have cover' (α : Fin r → ℕ) (hα : α ∈ D.indices) (_ : α ≠ 0) := cover α hα
  obtain ⟨b₀, q, G, P, e, f, hq, hqBound, hb, _, _, _, _, he, hf, heΓ, _, hfΓ⟩ :=
    hGrids B L S A hA le_rfl hs hF.1 cover'
  obtain ⟨U,hU,hU₁,hU₂⟩ := hBasis B b₀ G A hA le_rfl hq hqBound hb
  choose V hV hV₁ hV₂ using fun j => hBasis B b₀ (P j) A hA le_rfl hq hqBound hb
  have hlog (j) (g) := projected_log G (P j) (f j) (hf j) g
  have coverTag (a : Tag D) : ∃ j, index a ∈ S j := cover _ a.property.1
  obtain ⟨hForward,hRead,hBack⟩ := coordinate_bounds S G P f hlog coverTag
    U V hA hU.1 (fun j => (hV j).1) hU₁ hU₂ hV₁ hV₂
  have hPow : Q A (Cb+1) ^ 2 ≤ Q A (Cb+3) := Q_pow_fixed hA (Cb+1) 2
  have hUModel := controlledModel_of_filtration U G.filtration hA hU
  have hVModel (j) := controlledModel_of_filtration (V j) (P j).filtration hA (hV j)
  have hGNil : G.group.lowerCentral (D.bound+1) = ⊥ :=
    cutoffMonotone (nilpotent_of_filtration G.space) le_rfl
  have hPNil (j) : (P j).group.lowerCentral (D.bound+1) = ⊥ :=
    cutoffMonotone (nilpotent_of_filtration (P j).space) le_rfl
  have hGRep := (hRepG A hA G.group _ G.space U hGNil hUModel).1
  obtain ⟨hnStep, _, hnPerturb⟩ := hMetricN B hA hs hCg
  have hConj (w : N.G) (hw : ‖ChartSpec.logCoords B.basis w‖ ≤ 1) :
      ‖ChartSpec.logCoords B.basis (a * w * a⁻¹)‖ ≤ Q A En * ‖ChartSpec.logCoords B.basis w‖ := by
    have ha' : ‖ChartSpec.logCoords B.basis a⁻¹‖ ≤ Q A Rn := by
      rw [logCoords_inv, norm_neg]
      exact haBound
    have h := hnPerturb a⁻¹ a⁻¹ ha' ha' w hw
    simpa only [inv_inv, mul_inv_cancel, logCoords_one, sub_zero] using h
  obtain ⟨R, Λ, hR, hΛ, hRΛ, hSup, hLip⟩ := hF.2
  let O (x : G.space.Quotient) := F.observable (a • Graded.quotientMap e heΓ x)
  have hEn₀ : 0 < Q A En := Real.exp_pos _
  have hQb : 0 < Q A (Cb+1) := Real.exp_pos _
  obtain ⟨hOSup,hOLip⟩ := pullback_observable B U e heΓ a F.observable
    hΛ (one_le_Q hA En) (pow_pos hQb 2) hSup hLip
    (evaluation_norm B G e he hA hb U hCgCb hU.1 hU₁) hConj hnStep
  have hRH : R ≤ H := (le_add_of_nonneg_right hΛ).trans
    (hRΛ.trans (widen (by dsimp [E₀]; omega)))
  have hObsLip (x y) : dist (O x) (O y) ≤ H * U.quotientDistance x y := by
    refine (hOLip x y).trans (mul_le_mul_of_nonneg_right ?_
      (@dist_nonneg _ (quotientPseudoMetric U) _ _))
    have hd' : (packedDim b₀ Set.univ : ℝ) ≤ H₀ :=
      (hU.1.trans (power_le_Q hA Cb)).trans (widen₀ (by dsimp [E₀]; omega))
    have hΛ' : Λ ≤ H₀ := (le_add_of_nonneg_left hR).trans
      (hRΛ.trans (widen₀ (by dsimp [E₀]; omega)))
    have hEn : Q A En ≤ H₀ := widen₀ (by dsimp [E₀]; omega)
    have hEv : Q A (Cb+1)^2 ≤ H₀ := hPow.trans (widen₀ (by dsimp [E₀]; omega))
    calc
      _ ≤ H₀ * (H₀ * (H₀ * (H₀ * H₀))) := by
        have h₁ := mul_le_mul hEn hEv (pow_nonneg hQb.le 2) hpos.le
        have h₂ := mul_le_mul hEn h₁ (mul_nonneg hEn₀.le (pow_nonneg hQb.le 2)) hpos.le
        have h₃ := mul_le_mul hΛ' h₂ (mul_nonneg hEn₀.le
          (mul_nonneg hEn₀.le (pow_nonneg hQb.le 2))) hpos.le
        exact mul_le_mul hd' h₃ (mul_nonneg hΛ (mul_nonneg hEn₀.le
          (mul_nonneg hEn₀.le (pow_nonneg hQb.le 2)))) hpos.le
      _ = H₀ ^ 5 := by ring
      _ ≤ H := Q_pow_fixed hA E₀ 5
  have hProjBound (j) (g : G.group.G) (hg : ‖ChartSpec.logCoords U.basis g‖ ≤ Q A Rg) :
      ‖ChartSpec.logCoords (V j).basis (f j g)‖ ≤ Q A Rproj :=
    (hForward j g).trans ((mul_le_mul hPow hg (norm_nonneg _) (Real.exp_pos _).le).trans
      (Q_mul_bound hA (Cb+3) Rg))
  have hMetric (j) := hMetricG (V j) hA (hPNil j) (hVModel j)
  have hGStep := (hMetricG U hA hGNil hUModel).1
  have hMetricExp : Q A Eg ≤ H := widen (by dsimp [E₀]; omega)
  have hBasisExp : Q A (Cb+1) ≤ H := widen (by dsimp [E₀]; omega)
  have hBasisPow : Q A (Cb+1)^2 ≤ H := hPow.trans (widen (by dsimp [E₀]; omega))
  let ι (x : G.space.Quotient) (j : Fin (m+1)) :=
    Graded.quotientMap (f j) (fun g hg => (hfΓ g).mp hg j) x
  have hι := quotient_family_injective (X := G.space) (Y := fun j => (P j).space) f hfΓ
  have hQLip : ∀ x y, dist (O x) (O y) ≤ 8 * H^4 *
      ‖fun j => (V j).quotientDistance (ι x j) (ι y j)‖ := by
    intro x y
    refine tagged_quotient_lipschitz S G P f hfΓ hlog coverTag U V H hH hq
      (fun g => ‖ChartSpec.logCoords U.basis g‖ ≤ Q A Rg) hGRep
      ?_ ?_ ?_ ?_ ?_ O (fun z => (hOSup z).trans hRH) hObsLip x y
    · intro j g ε hg hε
      have hε₀ := (chainDistance_nonneg (V j) 1 g).trans hg.le
      have hh := mul_le_mul_of_nonneg_right hMetricExp hε₀
      exact (((hMetric j).2.1 g ε hg (hh.trans hε)).trans hh)
    · intro j x y hx hy w hw
      exact (((hMetric j).2.2 (f j x) (f j y) (hProjBound j x hx) (hProjBound j y hy) w hw).trans
        (mul_le_mul_of_nonneg_right hMetricExp (norm_nonneg _)))
    · intro j g h a ha i
      exact (hRead j g h a ha i).trans (mul_le_mul_of_nonneg_right hBasisExp (norm_nonneg _))
    · intro g ε hε hg
      exact (hBack g ε hε hg).trans (mul_le_mul_of_nonneg_right hBasisPow hε)
    · intro g hg
      exact (hGStep g hg).trans (mul_le_mul_of_nonneg_right hMetricExp (norm_nonneg _))
  let pre (y : Set.range ι) : G.space.Quotient := Classical.choose y.property
  have hPre (y : Set.range ι) : ι (pre y) = y.val := Classical.choose_spec y.property
  let img (y : Set.range ι) := O (pre y)
  obtain ⟨Gext, hExt, hExtSup, hExtLip⟩ := extend_product V img (by linarith : 0 ≤ H)
    (by positivity : 0 ≤ 8 * H^4) (fun x => (hOSup (pre x)).trans hRH) (by
      intro x y
      have h := hQLip (pre x) (pre y)
      rwa [hPre x, hPre y] at h)
  have hGext (x : G.space.Quotient) : Gext (ι x) = O x := by
    let y : Set.range ι := ⟨ι x, ⟨x,rfl⟩⟩
    exact (hExt y).trans (congrArg O (hι (hPre y)))
  have hEsize : 16 * H ^ 4 ≤ Q A (E₁+8) := by
    have h16 : 16 ≤ H ^ 4 := by
      exact (by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hH₂ _)
    exact ((mul_le_mul_of_nonneg_right h16 (by positivity)).trans_eq
      (show H ^ 4 * H ^ 4 = H ^ 8 by ring)).trans (Q_pow_fixed hA E₁ 8)
  have hExtSize : ∀ x, ‖Gext x‖ ≤ Q A (E₁+8) := fun x =>
    (hExtSup x).trans ((by nlinarith [pow_le_pow_right₀ hH (show 1 ≤ 4 by decide), pow_one H,
      show (0 : ℝ) ≤ H^4 by positivity] : 2 * H ≤ 16 * H^4).trans hEsize)
  have hExtL : ∀ x y, dist (Gext x) (Gext y) ≤ Q A (E₁+8) *
      ‖fun j => (V j).quotientDistance (x j) (y j)‖ := by
    intro x y
    refine (hExtLip x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (by linarith only [hEsize] : 2 * (8 * H^4) ≤ Q A (E₁+8))
  let P' (j : Fin (m+1)) : GridModel b₀ q (S j : Set _) :=
    { P j with dim := packedDim b₀ (S j : Set _), basis := V j }
  have projected (j : Fin (m+1)) :
      ∃ (W : Filtration (P j).group (Graded.projectedDegreeSet D (S j))) (T : Trajectory W),
        ControlledFiltration (V j) A Cb W ∧
        ∀ (x : Fin r → ℝ) (y : supported L (S j : Set _)),
          y.val = project L (S j : Set _) (lift traj x) →
          T.logPolynomial x = (P j).coordinates y :=
    Graded.project_adapted (S j) rfl (P' j) traj (hV j)
  choose W T hW hT using projected
  have hCb : Cb ≤ E₁+8 := by dsimp [E₁,E₀]; omega
  have hW' (j) := controlledFiltration_weaken (V j) (W j) hA hCb (hW j)
  have tensorOnProduct := hTensor D S (fun j => (P j).group) (fun j => (P j).space)
    (fun j => packedDim b₀ (S j : Set _)) V W T A Gext rfl hA
  have result := tensorOnProduct hW' hExtSize hExtL
  obtain ⟨l, u, hu, huf, happ⟩ := result
  refine ⟨l,u,hu,huf,fun x => ?_⟩
  let z : supported L Set.univ := ⟨lift traj x, mem_supported.mpr
    (fun a ha => (ha (Set.mem_univ _)).elim)⟩
  have hproj (j) : (T j).eval x = f j (G.expCoordinates z) := by
    obtain ⟨y, hy, hfy⟩ := hf j z
    have hP := hT j x y hy
    change (P j).group.exp ((T j).logPolynomial x) = _
    rw [hP, hfy]
    rfl
  have hprod : (fun j => (QuotientGroup.mk ((T j).eval x) : (P j).space.Quotient)) =
      ι (QuotientGroup.mk (G.expCoordinates z)) := funext fun j => congrArg QuotientGroup.mk (hproj j)
  have hVal : O (QuotientGroup.mk (G.expCoordinates z)) = F.eval x := by
    change F.observable (QuotientGroup.mk (a * e (G.expCoordinates z))) = _
    have hL := (Graded.trajectory L traj hNorm).1 x
    rw [he, show evaluate L z.val = traj.logPolynomial x from hL]
    change F.observable (QuotientGroup.mk (a * traj.eval x)) = _
    have haEval : a * traj.eval x = F.trajectory.eval x * γ⁻¹ := by
      rw [hTraj]
      group
    rw [haEval, QuotientGroup.mk_mul_of_mem _ (M.lattice.inv_mem hγ)]
    rfl
  simpa only [hprod, hGext, hVal] using happ x

/-- A controlled multidegree test splits along any finite lower-set cover,
with an independently prescribed uniform precision. -/
theorem splitting : splittingStatement.{u,v} := by
  intro r K s k m C p
  classical
  choose H hH using fun j : Fin (K+1) => splitting_at_degree.{u,v} r j.val s k m C p
  let C' := Finset.univ.sup H
  refine ⟨C', ?_⟩
  intro N d D M B L F S A hA hD hs hF hCover
  let j : Fin (K+1) := ⟨D.bound, Nat.lt_succ_of_le hD⟩
  obtain ⟨l,f,hl,hf,hApp⟩ := hH j M B L F S A hA rfl hs hF hCover
  have hC : H j ≤ C' := Finset.le_sup (Finset.mem_univ j)
  have hQ := Q_mono hA hC
  refine ⟨l,f,hl.trans hQ, ?_,hApp⟩
  intro i j'
  obtain ⟨P,D',Y,e,E,L',F',hI,hD',hP,hF',hEval⟩ := hf i j'
  obtain ⟨R,Λ,hR,hΛ,hRΛ,hSup,hLip⟩ := hF'.2
  exact ⟨P,D',Y,e,E,L',F',hI,hD',hP,
    ⟨controlledFiltration_weaken E L' hA hC hF'.1,R,Λ,hR,hΛ,hRΛ.trans hQ,hSup,hLip⟩, hEval⟩

/-- The two factors have degree at most t and t - 1 in the second variable,
with the degree-t factor independent of the first variable. -/
theorem ordinarySplitting : ordinarySplittingStatement.{u,v} :=
  ordinary_of_splitting splitting

end

end LocalUniformity.Splitting
