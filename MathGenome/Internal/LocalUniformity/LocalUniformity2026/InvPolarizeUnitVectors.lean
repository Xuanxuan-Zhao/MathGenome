import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeUnitVectors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvUnit
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.InvPolarizeUnitVectors

open InvPolySpec InvMultidegreeDataSpec InvPolarizeSpec InvPolarizeTagsSpec GradedSpec
open InvSizeSpec InvPolarizeGridsSpec InvPolarizeUnitVectorsSpec InvExtensionSpec InvUnitSpec

noncomputable section

universe u v

set_option linter.checkUnivs false in
noncomputable def fullCoordinate : fullCoordinateType.{u,v} :=
  InvPolarizeUnitVectorsSpec.fullCoordinate.{u,v}

set_option linter.checkUnivs false in
noncomputable def rescaledFrequency : rescaledFrequencyType.{u,v} :=
  InvPolarizeUnitVectorsSpec.rescaledFrequency.{u,v}

/-- The grid spacing is divisible by the frequency scale times a common
period for the full-tag basis in the original lattice. -/
theorem rescaledFrequency_integral : rescaledFrequencyIntegralStatement.{u,v} := by
  intro N t k L M b q P T η hη f r hf hq hr z hz
  let x := P.coordinates.symm z.val
  have hg : x.val ∈ grid b q := (P.lattice_coordinates x).mp (by
    change P.group.exp (P.coordinates (P.coordinates.symm z.val)) ∈ P.space.lattice
    rwa [P.coordinates.apply_symm_apply])
  choose a ha using hg (fullTag t)
  let v (j : Fin (b.dim (fullTag t))) : L.layer (inputTop t) :=
    ⟨(b.basis (fullTag t) j : N.Algebra), by
      rw [← weight_full]
      exact (b.basis (fullTag t) j).property⟩
  choose m hm using fun j => hη ((r : ℝ) • v j) (hr j)
  obtain ⟨d, hd⟩ := hq
  have hsum : fullCoordinate P z.val = ∑ j, ((q : ℝ) * (a j : ℝ)) • v j := by
    apply Subtype.ext
    change (x.val (fullTag t) : N.Algebra) = _
    rw [← (b.basis (fullTag t)).sum_repr (x.val (fullTag t))]
    simp only [Submodule.coe_sum, Submodule.coe_smul, ha, v]
  refine ⟨∑ j, (d : ℤ) * a j * m j, ?_⟩
  change (f : ℝ)⁻¹ * η (fullCoordinate P z.val) = _
  rw [hsum]
  push_cast
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum] at *
  apply Finset.sum_congr rfl
  intro j _
  rw [← hm j, hd]
  push_cast
  have hf' : (f : ℝ) ≠ 0 := by positivity
  field_simp

section Central

open private mem_supported layerBasis from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private theorem fullTag_degree (t : ℕ) : totalDegree (index (fullTag t)) = t + 1 := by
  change (∑ _ : Fin (t + 1), 1) = _
  simp

private theorem full_index_of_degree {a : Tag (slotDegree t)}
    (ha : index a ∈ squareFree t) (hd : t + 1 ≤ totalDegree (index a)) :
    a = fullTag t := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  have hn : index a j ≤ 1 := ha j
  by_contra! h
  have hlt : index a j < 1 := lt_of_le_of_ne hn h
  have hl : (∑ i, index a i) < ∑ _ : Fin (t + 1), 1 :=
    Finset.sum_lt_sum (fun i _ => ha i) ⟨j, Finset.mem_univ _, hlt⟩
  change t + 1 ≤ ∑ i, index a i at hd
  simp at hl
  omega

theorem full_layer_eq_ordinary : fullLayerEqOrdinaryStatement.{u,v} := by
  intro N t L b q P z
  obtain ⟨x, rfl⟩ := P.coordinates.surjective z
  rw [P.layer_coordinates, ite_eq_left (fullTag t).property.1, P.ordinary_coordinates]
  constructor
  · intro hx
    apply mem_supported.mpr
    intro a ha
    apply mem_supported.mp hx a
    intro hh
    have hdeg : totalDegree (index (fullTag t)) ≤ totalDegree (index a) :=
      Finset.sum_le_sum (fun i _ => hh i)
    rw [fullTag_degree] at hdeg
    apply ha
    exact max_le (by omega) hdeg
  · intro hx
    apply mem_supported.mpr
    intro a ha
    by_cases hsq : index a ∈ (squareFree t : Set (Fin (t + 1) → ℕ))
    · apply mem_supported.mp hx a
      intro hd
      have he := full_index_of_degree hsq ((le_max_right 1 (t + 1)).trans hd)
      subst a
      exact ha (Set.mem_Ici.mpr le_rfl)
    · exact mem_supported.mp x.property a hsq

theorem full_layer_central : fullLayerCentralStatement.{u,v} := by
  intro N t L b q P z w
  let x := P.coordinates.symm z.val
  let y := P.coordinates.symm w
  have hx : x.val ∈ tail (slotFiltration L) (index (fullTag t)) := by
    have hz := z.property
    rw [← P.coordinates.apply_symm_apply z.val, P.layer_coordinates,
      ite_eq_left (fullTag t).property.1] at hz
    exact hz
  have hmax (β : Fin (t + 1) → ℕ) (hβ : β ∈ (slotDegree t).indices)
      (hb : index (fullTag t) ≤ β) : index (fullTag t) = β := by
    have hdeg : totalDegree β ≤ t + 1 := (slotDegree t).totalDegree_le β hβ
    by_contra! hne
    have hex : ∃ i, index (fullTag t) i < β i := by
      contrapose! hne
      exact le_antisymm hb (fun i => hne i)
    obtain ⟨i, hi⟩ := hex
    have hl := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hb j)
      ⟨i, Finset.mem_univ _, hi⟩
    change totalDegree (index (fullTag t)) < totalDegree β at hl
    rw [fullTag_degree] at hl
    omega
  obtain ⟨h, _, _, _, _, _, hc⟩ := Graded.algebra (slotFiltration L)
  have hz := hc (index (fullTag t)) (fullTag t).property.1 hmax x.val hx y.val
  have hxy : ⁅P.coordinates x, P.coordinates y⁆ = 0 := by
    apply P.coordinates.symm.injective
    apply Subtype.ext
    rw [P.bracket_coordinates, hz, map_zero, map_zero]
    rfl
  simpa only [x, y, P.coordinates.apply_symm_apply] using hxy

theorem controlled_full_basis : controlledFullBasisStatement.{u,v} := by
  intro N t L b q P A C h
  obtain ⟨e, a, R, he, hb, ha⟩ := layerBasis P.basis (fullTag t) (h.2.2 _ (fullTag t).property.1)
  exact ⟨e, a, (Nat.cast_le.mpr he).trans h.1, fun i j =>
    ⟨R j i, (ha i j).symm, hb j i⟩, full_layer_central P⟩

end Central

open private coordinates_leftInverse from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
open private ceil_q invBound_le_budget q_le_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private theorem abs_of_height {x H : ℝ} (h : RationalEntryHeightAtMost x H) :
    |x| ≤ H := by
  obtain ⟨a, rfl, ha⟩ := h
  exact (Real.norm_eq_abs (a : ℝ) ▸ rational_norm_le_height a).trans ha

private theorem abs_sum_le_card_mul {m : ℕ} (f : Fin m → ℝ) {H : ℝ}
    (hf : ∀ i, |f i| ≤ H) : |∑ i, f i| ≤ (m : ℝ) * H := by
  simp only [← Real.norm_eq_abs] at *
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hf i)

private theorem power_le_Q (A : ℝ) (C : ℕ) : A ^ C ≤ Q A C :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-- Bound the inverse coordinate matrix of the original frequency basis before
choosing the ambient nilmanifold and that basis. -/
private theorem controlled_frequency_coordinates (c : ℕ) :
    ∃ I : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {k d e : ℕ} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M d) (A : ℝ) {T : Submodule ℝ N.Algebra}
      (a : Module.Basis (Fin e) ℝ T),
      2 ≤ A → ControlledCount A c d → ControlledCentralBasis B A c a →
      ∃ S : Matrix (Fin e) (Fin d) ℚ,
        (∀ i l, |(S i l : ℝ)| ≤ Q A I) ∧
        ∀ z i, a.repr z i = ∑ l, (S i l : ℝ) * B.basis.repr (z : N.Algebra) l := by
  obtain ⟨I, hI⟩ := Grids.budget.2.2 1 c (c + 1)
  refine ⟨I, ?_⟩
  intro N k d e M B A T a hA hd ha
  let H := ⌈Q A c⌉₊
  have hH := (ceil_q hA c).1
  have hHq := (ceil_q hA c).2
  have hRheight (i : Fin e) (l : Fin d) :
      ∃ x : ℚ, B.basis.repr (a i : N.Algebra) l = (x : ℝ) ∧
        RationalOpsSpec.height x ≤ H := by
    obtain ⟨x, hx, hh⟩ := ha.2.1 i l
    refine ⟨x, hx.symm, ?_⟩
    exact_mod_cast hh.trans (Nat.le_ceil (Q A c))
  choose R hR hRh using hRheight
  obtain ⟨S, hS, hs⟩ :=
    coordinates_leftInverse B.basis a T.subtype Subtype.val_injective
      (fun l i => R i l) hR H hH (fun l i => hRh i l)
  have hed : e ≤ d := by
    simpa only [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis B.basis,
      Fintype.card_fin] using (Submodule.finrank_le T)
  refine ⟨S, fun i l => ?_, hs⟩
  calc
    |(S i l : ℝ)| ≤ (RationalOpsSpec.height (S i l) : ℝ) := by
      simpa only [Real.norm_eq_abs] using rational_norm_le_height (S i l)
    _ ≤ (RationalOpsSpec.iteratedBudget d H 1 : ℝ) := by
      exact_mod_cast (hS i l).trans (invBound_le_budget d e H hed hH)
    _ ≤ Q A I := hI A d H hA hH hd hHq

private theorem controlled_vector_mono {N : NilpotentLieGroup.{u,v}} {k d m : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d}
    {A : ℝ} {C E : ℕ} {χ : M.Quotient → EuclideanSpace ℂ (Fin m)}
    (hQ : Q A C ≤ Q A E) (hχ : ControlledVectorObservable B A C χ) :
    ControlledVectorObservable B A E χ := by
  obtain ⟨hm, s, l, hs, hl, hsl, hsup, hlip⟩ := hχ
  exact ⟨hm.trans hQ, s, l, hs, hl, hsl.trans hQ, hsup, hlip⟩

set_option maxHeartbeats 2400000 in
theorem unit_vector_pair : unitVectorPairStatement.{u,v} := by
  intro t k c g
  obtain ⟨I, hI⟩ := controlled_frequency_coordinates.{u,v} c
  let E := max c (max (g + 1) I)
  let J := E + 3
  obtain ⟨U, hU⟩ := InvUnit.existsUnitVector.{0,0} (t + 1) (slotDegree t).bound J
  let C := max J U
  refine ⟨C, ?_⟩
  intro N d e M L B A b btop η r q P _ hA hL hb htop hη hηQ hr hq hnil hP hcoords
  let T := P.filtration.layer (index (fullTag t))
  let H := Q A E
  have hH : 0 ≤ H := (Real.exp_pos _).le
  have hcE : c ≤ E := le_max_left ..
  have hgE : g + 1 ≤ E := (le_max_left (g + 1) I).trans (le_max_right ..)
  have hIE : I ≤ E := (le_max_right (g + 1) I).trans (le_max_right ..)
  have hgJ : g ≤ J := by omega
  have hQHJ : H ^ 8 ≤ Q A J := by
    unfold H Q power J
    rw [← Real.exp_nat_mul, pow_add]
    apply Real.exp_le_exp.mpr
    have hA3 : (8 : ℝ) ≤ A ^ 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ A ^ 3 := pow_le_pow_left₀ (by norm_num) hA 3
    rw [Nat.cast_ofNat, mul_comm (8 : ℝ)]
    exact mul_le_mul_of_nonneg_left hA3 (pow_nonneg (by linarith) E)
  have hcnt {j n : ℕ} (hj : j ≤ E) (hn : ControlledCount A j n) : (n : ℝ) ≤ H :=
    (hn.trans (power_le_Q A j)).trans (q_le_q hA hj)
  have hdH := hcnt hcE hL.1
  have heH := hcnt hcE htop.1
  obtain ⟨S, hS, hScoord⟩ := hI B A btop hA hL.1 htop
  obtain ⟨l, a, ha⟩ := controlled_full_basis P hP
  let vs (j : Fin ((slotBases b).dim (fullTag t))) : L.layer (inputTop t) :=
    ⟨((slotBases b).basis (fullTag t) j : N.Algebra),
      by rw [← weight_full]; exact ((slotBases b).basis (fullTag t) j).property⟩
  have hsv (i : Fin e) (j : Fin ((slotBases b).dim (fullTag t))) :
      |btop.repr (vs j) i| ≤ H ^ 3 := by
    rw [hScoord]
    have hlbound (l : Fin d) : |B.basis.repr (vs j : N.Algebra) l| ≤ H :=
      (abs_of_height (hb.2.1 (weightTag (fullTag t)) j l)).trans
        (q_le_q hA ((Nat.le_succ g).trans hgE))
    refine (abs_sum_le_card_mul _ (H := H ^ 2) (fun l => ?_)).trans ?_
    · rw [abs_mul, pow_two]
      exact mul_le_mul ((hS i l).trans (q_le_q hA hIE)) (hlbound l) (abs_nonneg _) hH
    · calc
        _ ≤ H * H ^ 2 := mul_le_mul_of_nonneg_right hdH (by positivity)
        _ = H ^ 3 := by ring
  have hηv (j : Fin ((slotBases b).dim (fullTag t))) : |η (vs j)| ≤ H ^ 5 := by
    conv_lhs => rw [← btop.sum_repr (vs j)]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine (abs_sum_le_card_mul _ (H := H ^ 4) (fun i => ?_)).trans ?_
    · rw [abs_mul]
      calc
        _ ≤ H ^ 3 * H :=
          mul_le_mul (hsv i j) ((hηQ i).trans (q_le_q hA hcE)) (abs_nonneg _) (by positivity)
        _ = H ^ 4 := by ring
    · calc
        _ ≤ H * H ^ 4 := mul_le_mul_of_nonneg_right heH (by positivity)
        _ = H ^ 5 := by ring
  have hslotH : (((slotBases b).dim (fullTag t)) : ℝ) ≤ H := by
    refine le_trans ?_ (hcnt ((Nat.le_succ g).trans hgE) hb.1)
    exact_mod_cast Finset.single_le_sum (f := b.dim) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (weightTag (fullTag t)))
  have hfull (i : Fin l) : |η (fullCoordinate P (a i : P.group.Algebra))| ≤ H ^ 8 := by
    let x := (a i : P.group.Algebra)
    let y := (P.coordinates.symm x).val (fullTag t)
    let bS := (slotBases b).basis (fullTag t)
    have hsum : fullCoordinate P x = ∑ j, bS.repr y j • vs j := by
      apply Subtype.ext
      change (y : N.Algebra) = _
      have h := congrArg (fun z : (slotFiltration L).layer (index (fullTag t)) =>
        (z : N.Algebra)) (bS.sum_repr y).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul, vs, bS] using h
    have hab : ‖P.basis.basis.equivFun x‖ ≤ H := by
      apply (pi_norm_le_iff_of_nonneg hH).mpr
      intro j
      change ‖P.basis.basis.repr x j‖ ≤ H
      rw [Real.norm_eq_abs]
      exact (abs_of_height (ha.2.1 i j)).trans (q_le_q hA ((Nat.le_succ g).trans hgE))
    have hpack : ‖(gridBasis P).equivFun x‖ ≤ H ^ 2 := by
      have h := hcoords.1 x
      change ‖(gridBasis P).equivFun x‖ ≤ Q A (g + 1) * ‖P.basis.basis.equivFun x‖ at h
      exact h.trans (by rw [pow_two]; exact mul_le_mul (q_le_q hA hgE) hab (norm_nonneg _) hH)
    have hy (j : Fin ((slotBases b).dim (fullTag t))) : |bS.repr y j| ≤ H ^ 2 := by
      let ij : GridIndex (slotBases b) (squareFree t : Set _) :=
        ⟨⟨fullTag t, fun _ => le_rfl⟩, j⟩
      have hj := (norm_le_pi_norm ((gridBasis P).equivFun x) ij).trans hpack
      rw [gridBasis_equivFun_apply, Real.norm_eq_abs] at hj
      exact hj
    change |η (fullCoordinate P x)| ≤ _
    rw [hsum]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine (abs_sum_le_card_mul _ (H := H ^ 7) (fun j => ?_)).trans ?_
    · rw [abs_mul]
      calc
        _ ≤ H ^ 2 * H ^ 5 := mul_le_mul (hy j) (hηv j) (abs_nonneg _) (by positivity)
        _ = H ^ 7 := by ring
    · calc
        _ ≤ H * H ^ 7 := mul_le_mul_of_nonneg_right hslotH (by positivity)
        _ = H ^ 8 := by ring
  have hfreq (f : ℕ) (hf : 0 < f) (i : Fin l) :
      |rescaledFrequency P T η f (a i)| ≤ Q A J := by
    change |(f : ℝ)⁻¹ * η (fullCoordinate P (a i : P.group.Algebra))| ≤ _
    have hf' : (1 : ℝ) ≤ f := by exact_mod_cast hf
    have hinv : |(f : ℝ)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ hf'
    rw [abs_mul]
    exact (mul_le_mul hinv (hfull i) (abs_nonneg _) zero_le_one).trans
      (by rw [one_mul]; exact hQHJ)
  have hta : ControlledCentralBasis P.basis A J a := by
    refine ⟨ha.1.trans (pow_le_pow_right₀ (by linarith) hgJ), ?_, ha.2.2⟩
    intro i j
    obtain ⟨z, hz, hzh⟩ := ha.2.1 i j
    exact ⟨z, hz, hzh.trans (q_le_q hA hgJ)⟩
  have hmodel : ControlledModel P.basis A J := by
    let M₀ := ⌈Q A g⌉₊
    have hgJ' : g + 1 ≤ J := by omega
    refine ⟨hP.1.trans (pow_le_pow_right₀ (by linarith) hgJ), M₀, (ceil_q hA g).1,
      (ceil_q hA g).2.trans (q_le_q hA hgJ'), ?_⟩
    intro i j z
    obtain ⟨w, hw, hwh⟩ := hP.2.1 i j z
    exact ⟨w, hw, hwh.trans (Nat.le_ceil (Q A g))⟩
  let f₁ := t.factorial
  let f₀ := (t + 1) * t.factorial
  have hf₁ : 0 < f₁ := Nat.factorial_pos _
  have hf₀ : 0 < f₀ := Nat.mul_pos (Nat.succ_pos _) hf₁
  have hq₁ : f₁ * r ∣ q :=
    ((Nat.mul_dvd_mul_right (dvd_mul_left t.factorial (t + 1)) r) :
      f₁ * r ∣ f₀ * r).trans hq
  have hi₁ := rescaledFrequency_integral P T η hη hf₁ hq₁ hr
  have hi₀ := rescaledFrequency_integral P T η hη hf₀ hq hr
  obtain ⟨m, χ, hχ, hunit, hvert⟩ :=
    hU A hA P.group P.dim l P.space P.basis T a _ hnil hmodel hta hi₁ (hfreq f₁ hf₁)
  obtain ⟨m₀, χ₀, hχ₀, hunit₀, hvert₀⟩ :=
    hU A hA P.group P.dim l P.space P.basis T a _ hnil hmodel hta hi₀ (hfreq f₀ hf₀)
  have hJC := le_max_left J U
  have hqJC := q_le_q hA hJC
  have hqUC := q_le_q hA (le_max_right J U)
  refine ⟨full_layer_eq_ordinary P, ?_, ⟨l, a, ?_, ?_⟩,
    m, m₀, χ, χ₀, controlled_vector_mono hqUC hχ, controlled_vector_mono hqUC hχ₀,
    hunit, hunit₀, hvert, hvert₀⟩
  · intro z w hw
    have heq : fullCoordinate P z.val = w := Subtype.ext hw.symm
    change (f₁ : ℝ)⁻¹ * η (fullCoordinate P z.val) = η w / (f₁ : ℝ) ∧
      (f₀ : ℝ)⁻¹ * η (fullCoordinate P z.val) = η w / (f₀ : ℝ)
    rw [heq]
    exact ⟨by rw [div_eq_mul_inv, mul_comm], by rw [div_eq_mul_inv, mul_comm]⟩
  · refine ⟨hta.1.trans (pow_le_pow_right₀ (by linarith) hJC), ?_, hta.2.2⟩
    intro i j
    obtain ⟨z, hz, hh⟩ := hta.2.1 i j
    exact ⟨z, hz, hh.trans hqJC⟩
  · intro j
    exact ⟨(hfreq f₁ hf₁ j).trans hqJC, (hfreq f₀ hf₀ j).trans hqJC⟩

end

end LocalUniformity.InvPolarizeUnitVectors
