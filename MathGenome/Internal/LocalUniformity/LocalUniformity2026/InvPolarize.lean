import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeDescent
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeGridBounds
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeUnitVectors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeTags
import Mathlib.Algebra.MvPolynomial.Coeff
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeDescent
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeGrids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeUnitVectors
open scoped BigOperators

namespace LocalUniformity.InvPolarize

open InvPolySpec InvMultidegreeDataSpec InvMultiSpec InvPolarizeSpec GradedSpec
open InvPolarizeTagsSpec InvPolarizeGridsSpec InvPolarizeUnitVectorsSpec InvPolarizeDescentSpec
open Classical InvSizeSpec

noncomputable section

universe u v w

theorem diagonal_lift_conditional : diagonalStatement.{u,v} :=
  InvPolarizeTags.diagonal_lift.{u,v}

theorem substitution_conditional : substitutionStatement.{u,v} :=
  InvPolarizeTags.substitution.{u,v}

open private q_le_q ceil_q invBound_le_budget from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
open private height_weaken count_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private theorem filtration_mono {N : NilpotentLieGroup.{u,v}} {k d r : ℕ}
    {M : FilteredNilmanifold N k} {D : DegreeSet r}
    (B : AdaptedIntegralBasis M d) (L : Filtration N D) {A : ℝ} {C C' : ℕ}
    (hA : 2 ≤ A) (hCC' : C ≤ C') (hL : ControlledFiltration B A C L) :
    ControlledFiltration B A C' L := by
  have hQ := q_le_q hA hCC'
  refine ⟨count_weaken hA hCC' hL.1, fun i j k => height_weaken (hL.2.1 i j k) hQ, ?_⟩
  intro α hα
  obtain ⟨m, V, hd, hm, hV, hlin, hspan⟩ := hL.2.2 α hα
  exact ⟨m, V, count_weaken hA hCC' hd, count_weaken hA hCC' hm,
    fun i j => (hV i j).trans hQ, hlin, hspan⟩

private theorem componentBases_mono {N : NilpotentLieGroup.{u,v}} {k d r : ℕ}
    {M : FilteredNilmanifold N k} {D : DegreeSet r} {L : Filtration N D}
    {B : AdaptedIntegralBasis M d} {b : ComponentBases L} {A : ℝ} {C C' : ℕ}
    (hA : 2 ≤ A) (hCC' : C ≤ C') (hb : IsControlledBasis b B A C) :
    IsControlledBasis b B A C' :=
  ⟨count_weaken hA hCC' hb.1, fun a i j => height_weaken (hb.2.1 a i j) (q_le_q hA hCC'),
    fun a b c i j l h => height_weaken (hb.2.2 a b c i j l h) (q_le_q hA hCC')⟩

private theorem gridBasisBounds_mono {N : NilpotentLieGroup.{u,v}} {r : ℕ}
    {D : DegreeSet r} {L : Filtration N D} {b : ComponentBases L} {q : ℕ}
    {S : Set (Fin r → ℕ)} {P : GridModel b q S} {H H' : ℝ}
    (hle : H ≤ H') (h : GridBasisBounds P H) : GridBasisBounds P H' :=
  ⟨fun x => (h.1 x).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
    fun x => (h.2 x).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

theorem specialization_conditional : specializationStatement.{u,v} := by
  intro t _ C
  let E (j : ℕ) := Classical.choose (InvMulti.reindex.{u,v} (t + 1) 1 (t + 1) j C)
  let E' := (Finset.range (t + 2)).sup E
  refine ⟨E', ?_⟩
  intro N d M B A L S hA hL
  let ρ (i : Fin (t + 1)) : Option (Fin 1) := if i ∈ S then some 0 else none
  have hJ (α : Fin (t + 1) → ℕ) (hα : α ∈ (subsetDegree t).indices) :
      totalDegree (projectedIndex ρ α) ≤ S.card := by
    rw [InvMulti.totalDegree_projectedIndex]
    calc
      _ = ∑ i : Fin (t + 1), if i ∈ S then α i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [ρ, hi]
      _ = ∑ i ∈ S, α i := by simp
      _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ => hα i
      _ = S.card := by simp
  obtain ⟨D, L', hD, _, _, hL', hQ, htraj⟩ :=
    (Classical.choose_spec (InvMulti.reindex.{u,v} (t + 1) 1 (t + 1) S.card C))
      M B L A ρ (by rfl) hA hL hJ
  have hE : E S.card ≤ E' := by
    apply Finset.le_sup
    apply Finset.mem_range.mpr
    have h := Finset.card_le_univ S
    simp only [Fintype.card_fin] at h
    omega
  refine ⟨D, L', hD, filtration_mono B L' hA hE hL',
    hQ.trans (q_le_q hA hE), ?_⟩
  intro p c
  obtain ⟨p', hp'⟩ := htraj p c
  refine ⟨p', fun x => (hp' x).trans (congrArg p.logPolynomial ?_)⟩
  funext i
  by_cases hi : i ∈ S <;> simp [substitute, ρ, hi]

open private bracket_iSup totalLayer_eq totalDegree_add from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private def affineLayer {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    (L : Filtration N (totalDegreeSet 2 t)) (d : ℕ) : Submodule ℝ N.Algebra :=
  if d = 0 then ⊤ else totalLayer L d

private theorem affineLayer_antitone {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    (L : Filtration N (totalDegreeSet 2 t)) : Antitone (affineLayer L) := by
  intro i j h
  by_cases hi : i = 0
  · simp [affineLayer, hi]
  · have hj : j ≠ 0 := fun hj => hi (Nat.eq_zero_of_le_zero (hj ▸ h))
    simpa only [affineLayer, ite_eq_right hi, ite_eq_right hj] using (InvMulti.totalLayers L).2.1 h

private theorem lie_mem_totalLayer_right {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    (L : Filtration N (totalDegreeSet 2 t)) {Y : N.Algebra} (X : N.Algebra)
    (j : ℕ) (hY : Y ∈ totalLayer L j) : ⁅X,Y⁆ ∈ totalLayer L j := by
  rw [totalLayer_eq] at hY
  have hX : X ∈ ⨆ _ : Unit, L.layer 0 :=
    Submodule.mem_iSup_of_mem () (by simp [L.layer_zero])
  refine bracket_iSup _ _ _ (fun _ β x y hx hy => ?_) hX hY
  have h := L.bracket_mem hx hy
  rw [zero_add] at h
  rw [totalLayer_eq]
  exact Submodule.mem_iSup_of_mem β h

private def affineFiltration {N : NilpotentLieGroup.{u,v}} {t r : ℕ}
    (L : Filtration N (totalDegreeSet 2 t)) : Filtration N (totalDegreeSet r t) where
  layer α := affineLayer L (totalDegree α)
  layer_zero := by simp [affineLayer, totalDegree]
  decreasing := fun _ _ h => affineLayer_antitone L (Finset.sum_le_sum fun i _ => h i)
  trivial α hα := by
    have h : t < totalDegree α := Nat.lt_of_not_ge hα
    rw [affineLayer, ite_eq_right (by omega)]
    exact (InvMulti.totalLayers L).2.2.1 _ h
  bracket_mem := by
    intro α β X Y hX hY
    rw [totalDegree_add]
    change X ∈ affineLayer L (totalDegree α) at hX
    change Y ∈ affineLayer L (totalDegree β) at hY
    by_cases ha : totalDegree α = 0
    · rw [ha, zero_add]
      by_cases hb : totalDegree β = 0
      · simp [hb, affineLayer]
      · rw [affineLayer, ite_eq_right hb] at hY ⊢
        exact lie_mem_totalLayer_right L X _ hY
    · by_cases hb : totalDegree β = 0
      · rw [hb, add_zero, affineLayer, ite_eq_right ha]
        rw [affineLayer, ite_eq_right ha] at hX
        rw [← lie_skew]
        exact (totalLayer L _).neg_mem (lie_mem_totalLayer_right L Y _ hX)
      · rw [affineLayer, ite_eq_right ha] at hX
        rw [affineLayer, ite_eq_right hb] at hY
        rw [affineLayer, ite_eq_right (by omega)]
        exact (InvMulti.totalLayers L).2.2.2.1 _ _ _ _ hX hY

private def affineMonomial {r : ℕ} (a : AffineInput r) (α : Fin 2 → ℕ) :
    MvPolynomial (Fin r) ℝ :=
  ∏ i : Fin 2,
    (MvPolynomial.C (a.offset i) +
      ∑ j, MvPolynomial.C (a.slope i j : ℝ) * MvPolynomial.X j) ^ α i

private theorem affineMonomial_degree {r : ℕ} (a : AffineInput r) (α : Fin 2 → ℕ) :
    (affineMonomial a α).totalDegree ≤ totalDegree α := by
  unfold affineMonomial totalDegree
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  nth_rw 2 [← mul_one (α i)]
  apply Nat.mul_le_mul_left
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp

private theorem eval_affineMonomial {r : ℕ} (a : AffineInput r) (α : Fin 2 → ℕ)
    (x : Fin r → ℝ) :
    MvPolynomial.eval x (affineMonomial a α) = monomial α (a.eval x) := by
  simp [affineMonomial, monomial, AffineInput.eval]

private theorem finsupp_degree {r : ℕ} (d : Fin r →₀ ℕ) :
    d.sum (fun _ m => m) = totalDegree (fun i => d i) :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

private theorem affineMonomial_coeff_zero {r : ℕ} (a : AffineInput r)
    (α : Fin 2 → ℕ) (β : Fin r → ℕ) (h : totalDegree α < totalDegree β) :
    (affineMonomial a α).coeff (Finsupp.equivFunOnFinite.symm β) = 0 := by
  by_contra hne
  have hs := MvPolynomial.mem_support_iff.mpr hne
  have hd := MvPolynomial.le_totalDegree hs
  rw [finsupp_degree] at hd
  exact (h.not_ge (hd.trans (affineMonomial_degree a α)))

private theorem eval_degree_bounded {r t : ℕ} (P : MvPolynomial (Fin r) ℝ)
    (hP : P.totalDegree ≤ t) (x : Fin r → ℝ) :
    MvPolynomial.eval x P = ∑ β : MultiIndex r t,
      monomial β.val x * P.coeff (Finsupp.equivFunOnFinite.symm β.val) := by
  classical
  let emb : MultiIndex r t ↪ (Fin r →₀ ℕ) :=
    ⟨fun β => Finsupp.equivFunOnFinite.symm β.val, fun _ _ h =>
      Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)⟩
  have hs : P.support ⊆ Finset.univ.map emb := by
    intro d hd
    apply Finset.mem_map.mpr
    refine ⟨⟨d, ?_⟩, Finset.mem_univ _, Finsupp.equivFunOnFinite_symm_coe d⟩
    rw [← finsupp_degree]
    exact (MvPolynomial.le_totalDegree hd).trans hP
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, MvPolynomial.eval_monomial]
  calc
    _ = ∑ d ∈ Finset.univ.map emb, P.coeff d * d.prod (fun i n => x i ^ n) := by
      apply Finset.sum_subset hs
      intro d _ hd
      rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro β _
      rw [mul_comm]
      congr 1
      exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem affine_conditional : affineStatement.{u,v} := by
  intro r t C
  refine ⟨C, ?_⟩
  intro d k N M B A L p _ hL
  let L' : Filtration N (totalDegreeSet r t) := affineFiltration L
  refine ⟨L', ⟨hL.1, hL.2.1, ?_⟩, le_rfl, ?_⟩
  · intro β _
    change ControlledSubspace A C ((affineLayer L (totalDegree β)).map B.basis.equivFun.toLinearMap)
    by_cases hβ : totalDegree β = 0
    · rw [affineLayer, ite_eq_left hβ, ← L.layer_zero]
      exact hL.2.2 0 (by simp [totalDegreeSet, totalDegree])
    · rw [affineLayer, ite_eq_right hβ]
      exact InvMulti.controlledTotalLayers B hL _
  · intro a _
    let c (β : MultiIndex r t) :=
      ∑ α : MultiIndex 2 t, (affineMonomial a α.val).coeff
        (Finsupp.equivFunOnFinite.symm β.val) • p.coefficient α
    have hc (β : MultiIndex r t) : c β ∈ L'.layer β.val := by
      apply Submodule.sum_mem
      intro α _
      by_cases h : totalDegree α.val < totalDegree β.val
      · rw [affineMonomial_coeff_zero a _ _ h, zero_smul]
        exact Submodule.zero_mem _
      · apply Submodule.smul_mem
        have hle : totalDegree β.val ≤ totalDegree α.val := Nat.le_of_not_gt h
        change p.coefficient α ∈ affineLayer L (totalDegree β.val)
        by_cases hb : totalDegree β.val = 0
        · simp [affineLayer, hb]
        · rw [affineLayer, ite_eq_right hb]
          exact (InvMulti.totalLayers L).2.1 hle
            ((InvMulti.totalLayers L).2.2.2.2.1 α.val α.property
              (by omega) (p.mem_layer α))
    refine ⟨⟨c, hc⟩, fun x => ?_⟩
    simp only [Trajectory.logPolynomial, c, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_smul]
    apply congrArg (fun u : ℝ => u • p.coefficient α)
    exact (eval_degree_bounded (affineMonomial a α.val)
      ((affineMonomial_degree a _).trans α.property) x).symm.trans
        (eval_affineMonomial a _ x)

private theorem controlledObservable_mono {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d} {A : ℝ} {C C' : ℕ}
    {E : Type w} [NormedAddCommGroup E] {f : M.Quotient → E}
    (hQ : Q A C ≤ Q A C') (h : ControlledObservable B A C f) :
    ControlledObservable B A C' f := by
  obtain ⟨s, l, hs, hl, hsl, hsup, hlip⟩ := h
  exact ⟨s, l, hs, hl, hsl.trans hQ, hsup, hlip⟩

private theorem controlledVectorObservable_mono {N : NilpotentLieGroup.{u,v}} {k d m : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d} {A : ℝ} {C C' : ℕ}
    {χ : M.Quotient → EuclideanSpace ℂ (Fin m)}
    (hQ : Q A C ≤ Q A C') (h : ControlledVectorObservable B A C χ) :
    ControlledVectorObservable B A C' χ :=
  ⟨h.1.trans hQ, controlledObservable_mono hQ h.2⟩

open private integer_single_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem packedProjectionHeights_of_grid {N : NilpotentLieGroup.{u,v}} {r : ℕ}
    {D : DegreeSet r} {L : Filtration N D} {b : ComponentBases L} {q H : ℕ}
    {S : Set (Fin r → ℕ)} (P : GridModel b q S) (hH : 1 ≤ H)
    (hP : GridBasisBounds P (H : ℝ)) :
    PackedProjectionHeights P (RationalOpsSpec.inverseBound P.dim H : ℕ) := by
  classical
  let _ : Fintype {a : Tag D // index a ∈ S} := Fintype.ofFinite _
  let e := (gridBasis P).indexEquiv P.basis.basis
  let c := (gridBasis P).reindex e
  have hForward (i : Fin P.dim) (j : GridIndex b S) :
      RationalEntryHeightAtMost ((gridBasis P).repr (P.basis.basis i) j) H := by
    let X := P.basis.basis i
    have hIntegral : P.group.exp X ∈ P.space.lattice := by
      simpa only [Int.cast_one, one_smul] using integer_single_exp P.basis Bch.integerPower i 1
    have hGrid : (P.coordinates.symm X).val ∈ grid b q :=
      (P.lattice_coordinates (P.coordinates.symm X)).mp
        (by simpa only [LinearEquiv.apply_symm_apply] using hIntegral)
    obtain ⟨z, hz⟩ := hGrid j.1.val j.2
    have hEntry : (gridBasis P).repr X j = (q : ℝ) * (z : ℝ) := by
      rw [← Module.Basis.equivFun_apply, gridBasis_equivFun_apply, Module.Basis.equivFun_apply]
      exact hz
    have hNorm : ‖(gridBasis P).equivFun X‖ ≤ (H : ℝ) := by
      have hi : P.basis.basis.equivFun X = Pi.single i (1 : ℝ) := by
        funext l
        simp [X, Pi.single_apply, eq_comm]
      simpa only [LinearMap.id_apply, hi, Pi.norm_single, norm_one, mul_one] using hP.1 X
    have hAbs : |(gridBasis P).repr X j| ≤ (H : ℝ) := calc
      _ ≤ ‖(gridBasis P).equivFun X‖ := by
        simpa only [Real.norm_eq_abs, Module.Basis.equivFun_apply] using
          norm_le_pi_norm ((gridBasis P).equivFun X) j
      _ ≤ _ := hNorm
    let m : ℤ := (q : ℤ) * z
    have hm : (m : ℝ) = (gridBasis P).repr X j := by
      simpa only [m, Int.cast_mul, Int.cast_natCast] using hEntry.symm
    refine ⟨(m : ℚ), by simpa only [Rat.cast_intCast] using hm, ?_⟩
    rw [rationalHeight, Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one]
    have hCast : (m.natAbs : ℝ) = |(m : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact max_le (by rwa [hCast, hm]) (by exact_mod_cast hH)
  have hChange (i j : Fin P.dim) :
      RationalEntryHeightAtMost (c.repr (P.basis.basis i) j) H := by
    simpa only [c, Module.Basis.repr_reindex_apply] using hForward i (e.symm j)
  have hInv := GridsInducedCoordinates.boundedInverseBasis c P.basis.basis hH hChange
  intro j i
  simpa only [c, Module.Basis.reindex_apply, Equiv.symm_apply_apply] using hInv (e j) i

set_option maxHeartbeats 4000000 in
theorem polarizationWithGridBounds_conditional
    (normalizeControlled : normalizeControlledStatement.{u,v})
    (commonGrids : commonGridsStatement.{u,v})
    (unitVectors : unitVectorPairStatement.{u,v})
    (descend : descendDiagonalProductControlledStatement.{u,v}) :
    polarizationWithGridBoundsStatement.{u,v} := by
  intro t k c n
  obtain ⟨Cn, normalize⟩ := normalizeControlled n k c
  obtain ⟨Cg, grids⟩ := commonGrids t k n c
  obtain ⟨Cv, vectors⟩ := unitVectors t k c Cg
  let E := max (max c Cn) (max Cg Cv)
  have hcE : c ≤ E := (le_max_left _ _).trans (le_max_left _ _)
  have hnE : Cn ≤ E := (le_max_right _ _).trans (le_max_left _ _)
  have hgE : Cg ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have hvE : Cv ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cd, descent⟩ := descend t k n E
  obtain ⟨Ch, heightBudget⟩ := Grids.budget.2.2 1 Cg (Cg + 2)
  let C := max (max E Cd) Ch
  have hEC : E ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hdC : Cd ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C, ?_⟩
  intro N d e M B L A φ btop η ht hA hn hφ htop hF hη
  obtain ⟨a, γ, p, hγ, hchain, halog, hp, hnormalize⟩ :=
    normalize B A φ.trajectory hA hn hφ.1
  obtain ⟨bg, r, qs, qg, P, G, R, eG, iG, qG,
    hbg, hbs, _, _, hr, hqs, hqsQ, hdiv, hqg, hqgQ, _, hnilP, _, _,
    hPF, hPB, _, hRF, hRB, he, hi, hq, heL, hiL, hqSurj, hqL⟩ :=
    grids B A hA hn hφ.1
  obtain ⟨LP, p', hLP_eq, hLP, hp'⟩ :=
    InvPolarizeTags.realized_polarized_trajectory P p hPF
  obtain ⟨LR, q, hLR, hqlog⟩ :=
    InvPolarizeTags.proper_projection_trajectory R p hA hRF
  let T := P.filtration.layer (index (fullTag t))
  let η₁ : T →ₗ[ℝ] ℝ := rescaledFrequency P T η t.factorial
  let η₀ : T →ₗ[ℝ] ℝ := rescaledFrequency P T η ((t + 1) * t.factorial)
  obtain ⟨hT, hξ, _, m, m₀, χ, χ₀, hχc, hχ₀c, hχu, hχ₀u, hχ, hχ₀⟩ :=
    vectors B A bg btop η P ht hA hφ.1 hbg htop hF.2.1 hη hr hdiv hnilP hPF hPB
  have hχcE := controlledVectorObservable_mono (q_le_q hA hvE) hχc
  obtain ⟨f, hfc, hf⟩ :=
    descent B A G P R eG iG qG hqSurj hqL he hi hq (fun g hg => ⟨heL g hg, hiL g hg⟩)
      hn a φ.observable η hF χ T η₁ hT hχ (fun z w hw => (hξ z w hw).1) hA
      (filtration_mono _ _ hA hcE hφ.1) (componentBases_mono hA hgE hbg)
      (filtration_mono _ _ hA hgE hPF) (filtration_mono _ _ hA hgE hRF)
      (gridBasisBounds_mono (q_le_q hA (Nat.succ_le_succ hgE)) hPB)
      (gridBasisBounds_mono (q_le_q hA (Nat.succ_le_succ hgE)) hRB)
      hnilP (halog.trans (q_le_q hA hnE))
      (controlledObservable_mono (q_le_q hA hcE) hφ.2) hχcE
  let lifted (x : Fin 2 → ℝ) : supported L Set.univ :=
    ⟨lift p x, by ext i; simp [project]⟩
  have hqeval (x : Fin 2 → ℝ) : q.eval x = qG (G.expCoordinates (lifted x)) := by
    obtain ⟨y, hy, hyExp⟩ := hq (lifted x)
    have hcoord : R.coordinates.symm (q.logPolynomial x) = y :=
      Subtype.ext ((hqlog x).trans hy.symm)
    have hlog : q.logPolynomial x = R.coordinates y :=
      R.coordinates.symm.injective (hcoord.trans (R.coordinates.symm_apply_apply y).symm)
    exact (congrArg R.group.exp hlog).trans hyExp.symm
  have hieval (x : Fin 2 → ℝ) :
      iG (G.expCoordinates (lifted x)) = p'.eval (diagonal (t := t) x) := by
    obtain ⟨y, hy, hyExp⟩ := hi (lifted x)
    have hcoord : P.coordinates.symm (p'.logPolynomial (diagonal (t := t) x)) = y :=
      Subtype.ext ((hp' _).trans ((diagonal_lift_conditional p x).trans hy.symm))
    have hlog : p'.logPolynomial (diagonal (t := t) x) = P.coordinates y :=
      P.coordinates.symm.injective (hcoord.trans (P.coordinates.symm_apply_apply y).symm)
    exact hyExp.trans (congrArg P.group.exp hlog).symm
  have hscalar (x : Fin 2 → ℝ) :
      φ.observable (QuotientGroup.mk (a * eG (G.expCoordinates (lifted x)))) = φ.eval x := by
    have hEval : eG (G.expCoordinates (lifted x)) = p.eval x :=
      (he _).trans (congrArg N.exp ((Graded.trajectory L p hp).1 x))
    rw [hEval, hnormalize, Test.eval]
    simp only [← mul_assoc, mul_inv_cancel, one_mul,
      QuotientGroup.mk_mul_of_mem _ (M.lattice.inv_mem hγ)]
  have hqMap (g : G.group.G) (hg : g ∈ G.space.lattice) : qG g ∈ R.space.lattice := by
    rw [← hqL]
    exact Subgroup.mem_map_of_mem qG hg
  have hgC := hgE.trans hEC
  have hvC := hvE.trans hEC
  have hqgC := q_le_q hA hgC
  have hqvC := q_le_q hA hvC
  have hqNormC := q_le_q hA (hnE.trans hEC)
  let H := ⌈Q A (Cg + 1)⌉₊
  have hH := (ceil_q hA (Cg + 1)).1
  have hProjection := packedProjectionHeights_of_grid P hH
    (gridBasisBounds_mono (Nat.le_ceil (Q A (Cg + 1))) hPB)
  have hHeight : (RationalOpsSpec.inverseBound P.dim H : ℝ) ≤ Q A C :=
    (Nat.cast_le.mpr (invBound_le_budget P.dim P.dim H le_rfl hH)).trans
      ((heightBudget A P.dim H hA hH hPF.1 (ceil_q hA (Cg + 1)).2).trans
        (q_le_q hA (le_max_right _ _)))
  refine ⟨a, γ, p, slotBases bg, qs, P, bg, qg, G, R, eG, iG, qG, LP, p',
    m, m₀, χ, χ₀, T, η₁, η₀, LR, q, f,
    gridBasisBounds_mono (q_le_q hA (Nat.succ_le_succ hgC)) hPB,
    fun j i => height_weaken (hProjection j i) hHeight,
    hγ, hchain.trans hqNormC, hp, hnormalize,
    hqs, hqsQ.trans hqgC, hqg, hqgQ.trans hqgC,
    componentBases_mono hA hgC hbs, componentBases_mono hA hgC hbg,
    he, hi, hq, fun g hg => ⟨heL g hg, hiL g hg, hqMap g hg⟩, hLP_eq, hp', hT, ?_,
    filtration_mono _ _ hA hgC hLP,
    controlledVectorObservable_mono hqvC hχc, controlledVectorObservable_mono hqvC hχ₀c,
    hχu, hχ₀u, hχ, hχ₀, filtration_mono _ _ hA hgC hLR,
    fun j => controlledObservable_mono (q_le_q hA hdC) (hfc j), hqeval, hf, ?_⟩
  · intro z w hw
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hξ z w hw
  · intro j x
    rw [hqeval, hf, hscalar, hieval]

theorem polarization_conditional
    (normalizeControlled : normalizeControlledStatement.{u,v})
    (commonGrids : commonGridsStatement.{u,v})
    (unitVectors : unitVectorPairStatement.{u,v})
    (descend : descendDiagonalProductControlledStatement.{u,v}) : polarizationStatement.{u,v} := by
  intro t k c n
  obtain ⟨C, construct⟩ :=
    polarizationWithGridBounds_conditional normalizeControlled commonGrids unitVectors descend t k c n
  refine ⟨C, ?_⟩
  intro N d e M B L A φ btop η ht hA hn hφ htop hF hη
  obtain ⟨a, γ, p, bs, qs, P, bg, qg, G, R, eG, iG, qG, LP, p',
    m, m₀, χ, χ₀, T, η₁, η₀, LR, q, f, _, _, result⟩ :=
    construct M B L A φ btop η ht hA hn hφ htop hF hη
  exact ⟨a, γ, p, bs, qs, P, bg, qg, G, R, eG, iG, qG, LP, p',
    m, m₀, χ, χ₀, T, η₁, η₀, LR, q, f, result⟩

end

end LocalUniformity.InvPolarize

universe v8_closure_29504e12b1eb9a3c_u0 v8_closure_29504e12b1eb9a3c_u1
theorem _root_.«LocalUniformity».«InvPolarize».«affine» : _root_.«LocalUniformity».«InvPolarizeSpec».«affineStatement».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1} :=
  @_root_.«LocalUniformity».«InvPolarize».«affine_conditional».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1}
theorem _root_.«LocalUniformity».«InvPolarize».«diagonal_lift» : _root_.«LocalUniformity».«InvPolarizeSpec».«diagonalStatement».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1} :=
  @_root_.«LocalUniformity».«InvPolarize».«diagonal_lift_conditional».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1}
theorem _root_.«LocalUniformity».«InvPolarize».«polarization» : _root_.«LocalUniformity».«InvPolarizeSpec».«polarizationStatement».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1} :=
  @_root_.«LocalUniformity».«InvPolarize».«polarization_conditional».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1} (@_root_.«LocalUniformity».«InvPolarizeGrids».«normalize_controlled».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1}) (@_root_.«LocalUniformity».«InvPolarizeGrids».«common_grids».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1}) (@_root_.«LocalUniformity».«InvPolarizeUnitVectors».«unit_vector_pair».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1}) (@_root_.«LocalUniformity».«InvPolarizeDescent».«descend_diagonal_product_controlled».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1})
theorem _root_.«LocalUniformity».«InvPolarize».«polarizationWithGridBounds» : _root_.«LocalUniformity».«InvPolarizeSpec».«polarizationWithGridBoundsStatement».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1} :=
  @_root_.«LocalUniformity».«InvPolarize».«polarizationWithGridBounds_conditional».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1} (@_root_.«LocalUniformity».«InvPolarizeGrids».«normalize_controlled».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1}) (@_root_.«LocalUniformity».«InvPolarizeGrids».«common_grids».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1}) (@_root_.«LocalUniformity».«InvPolarizeUnitVectors».«unit_vector_pair».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1}) (@_root_.«LocalUniformity».«InvPolarizeDescent».«descend_diagonal_product_controlled».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1})
theorem _root_.«LocalUniformity».«InvPolarize».«specialization» : _root_.«LocalUniformity».«InvPolarizeSpec».«specializationStatement».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1} :=
  @_root_.«LocalUniformity».«InvPolarize».«specialization_conditional».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1}
theorem _root_.«LocalUniformity».«InvPolarize».«substitution» : _root_.«LocalUniformity».«InvPolarizeSpec».«substitutionStatement».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1} :=
  @_root_.«LocalUniformity».«InvPolarize».«substitution_conditional».{v8_closure_29504e12b1eb9a3c_u0, v8_closure_29504e12b1eb9a3c_u1}
