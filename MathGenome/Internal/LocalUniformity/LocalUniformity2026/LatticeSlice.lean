import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LatticeSlice
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvLattice
import Mathlib.Combinatorics.Pigeonhole
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.LatticeSlice

open InvSizeSpec InvLatticeSpec
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

open private Q_pow_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvLattice

private theorem norm_le_of_coordinates {d : ℕ} (x : CoordinateSpace d) {t : ℝ}
    (ht : 0 ≤ t) (hx : ∀ j, |x j| ≤ t) : ‖x‖ ≤ ((d : ℝ) + 1) * t := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _j : Fin d, t ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx j) _
    _ = (d : ℝ) * t ^ 2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (d : ℝ)]) (sq_nonneg t)

private theorem thickFiber {X : Type*} (H : Finset X) (label : X → ℤ)
    {P M : ℝ} (hP : 2 ≤ P) (hM : 0 < M)
    (hcard : M ≤ (H.card : ℝ)) (hlabel : ∀ h ∈ H, |(label h : ℝ)| ≤ 3 * P ^ 2) :
    ∃ G : Finset X, G.Nonempty ∧ M / P ^ 5 ≤ (G.card : ℝ) ∧
      G ⊆ H ∧ ∀ x ∈ G, ∀ y ∈ G, label x = label y := by
  classical
  let K : ℤ := ⌈3 * P ^ 2⌉
  let I := Finset.Icc (-K) K
  have hK : 0 ≤ K := by
    exact_mod_cast (show (0 : ℝ) ≤ (K : ℝ) from
      (by positivity : 0 ≤ 3 * P ^ 2).trans (Int.le_ceil _))
  have hI : I.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, hK⟩⟩
  have hmaps (x) (hx : x ∈ H) : label x ∈ I := by
    have hh := abs_le.mp ((hlabel x hx).trans (Int.le_ceil (3 * P ^ 2)))
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩
  have hIc : (I.card : ℝ) ≤ P ^ 5 := by
    have hh : (I.card : ℤ) = K + 1 - -K := Int.card_Icc_of_le (-K) K (by omega)
    have hh' : (I.card : ℝ) = (K : ℝ) + 1 - -(K : ℝ) := by exact_mod_cast hh
    have hk := Int.ceil_lt_add_one (3 * P ^ 2)
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP 2
    have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP 3
    calc
      _ ≤ 8 * P ^ 2 := by dsimp [K] at hh'; norm_num at h2; linarith
      _ ≤ _ := by
        rw [show (5 : ℕ) = 3 + 2 by decide, pow_add]
        exact mul_le_mul_of_nonneg_right (by norm_num at h3; exact h3) (sq_nonneg P)
  have hweighted : I.card • (M / P ^ 5) ≤ ∑ _x ∈ H, (1 : ℝ) := by
    simp only [nsmul_eq_mul, Finset.sum_const]
    calc
      _ ≤ P ^ 5 * (M / P ^ 5) :=
        mul_le_mul_of_nonneg_right hIc (by positivity)
      _ = M := by field_simp
      _ ≤ _ := by simpa using hcard
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps hI hweighted
  let G := H.filter (fun x => label x = k)
  have hG : M / P ^ 5 ≤ (G.card : ℝ) := by simpa [G] using hk
  refine ⟨G, Finset.card_pos.mp ?_, hG, Finset.filter_subset _ _, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < (G.card : ℝ) from (by positivity : 0 < M / P ^ 5).trans_le hG)
  · intro x hx y hy
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm

private theorem lift_column {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d))
    (T : CoordinateSpace r →L[ℝ] CoordinateSpace d)
    (hgraph : ∀ u x, WithLp.toLp 2 (u, x) ∈ E ↔ x - T u ∈ verticalSpace E)
    {A : ℝ} {C : ℕ}
    (hq : 0 < (projectedLattice N B E).toAddSubgroup.index)
    (hqQ : ((projectedLattice N B E).toAddSubgroup.index : ℝ) ≤ Q A C)
    (hT : ‖T‖ ≤ Q A C) (i : Fin r) :
    ∃ w ∈ verticalSpace E,
      Rj A C N 1 (WithLp.ofLp (B (EuclideanSpace.single i 1) - w)) := by
  let q := (projectedLattice N B E).toAddSubgroup.index
  let e : CoordinateSpace r := EuclideanSpace.single i 1
  let ei : Fin r → ℤ := Pi.single i 1
  obtain ⟨m, hm⟩ := InvLattice.exists_latticePoint_index_nsmul hN B E ei
  have he : (WithLp.toLp 2 (integerCast (q • ei)) : CoordinateSpace r) = (q : ℝ) • e := by
    ext j
    change (↑((q • ei) j) : ℝ) = (q : ℝ) * e j
    simp [ei, e, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
  change WithLp.toLp 2 ((N : ℝ)⁻¹ • WithLp.toLp 2 (integerCast (q • ei)),
    B (WithLp.toLp 2 (integerCast (q • ei))) - WithLp.toLp 2 (integerCast m)) ∈ E at hm
  rw [he] at hm
  have hw := (hgraph _ _).mp hm
  rw [map_smul, smul_comm (N : ℝ)⁻¹ (q : ℝ), map_smul] at hw
  let w := (q : ℝ)⁻¹ •
    ((q : ℝ) • B e - WithLp.toLp 2 (integerCast m) - (q : ℝ) • T ((N : ℝ)⁻¹ • e))
  refine ⟨w, (verticalSpace E).smul_mem _ hw, hN, by decide, q, m,
    WithLp.ofLp (T ((N : ℝ)⁻¹ • e)), hq, hqQ, ?_⟩
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have heNorm : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  intro j
  constructor
  · change B e j - (q : ℝ)⁻¹ * ((q : ℝ) * B e j - (m j : ℝ) -
        (q : ℝ) * T ((N : ℝ)⁻¹ • e) j) =
      (m j : ℝ) / (q : ℝ) + T ((N : ℝ)⁻¹ • e) j
    field_simp
    ring
  · calc
      _ ≤ ‖T ((N : ℝ)⁻¹ • e)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (T ((N : ℝ)⁻¹ • e)) j
      _ ≤ ‖T‖ * ‖(N : ℝ)⁻¹ • e‖ := T.le_opNorm _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), heNorm, mul_one,
          pow_one, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hT (by positivity)

theorem latticeSlice : LatticeSliceSpec.sliceStatement := by
  classical
  intro r C
  let D := C + r + 2
  let U := D + 7
  obtain ⟨C', Cₙ, hquant⟩ := InvLattice.quantitative r U
  refine ⟨C', Cₙ, ?_⟩
  intro A N d hA hN hd B b c H hb hcount hbox hhit
  let P := Q A D
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.1
  have hCD : C ≤ D := by dsimp [D]; omega
  have hDU : D ≤ U := by dsimp [U]; omega
  have hCP : Q A C ≤ P := (InvSize.boundsMonotone A C D hA hCD).2
  have hdp : (d : ℝ) + 1 ≤ P :=
    (add_le_add_left (hd.trans (InvSize.boundsMonotone A C D hA hCD).1) 1).trans (Real.add_one_le_exp _)
  have hrp : (r : ℝ) + 1 ≤ P := by
    have hrA : (r : ℝ) ≤ power A r :=
      (by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le : (r : ℝ) ≤ (2 : ℝ) ^ r).trans
        (pow_le_pow_left₀ (by norm_num) hA _)
    exact (add_le_add_left (hrA.trans
      (InvSize.boundsMonotone A r D hA (by dsimp [D]; omega)).1) 1).trans (Real.add_one_le_exp _)
  have hQpos : 0 < Q A C := Real.exp_pos _
  have hP : 2 ≤ P := by
    have hpow : 1 ≤ power A D := one_le_pow₀ (by linarith : (1 : ℝ) ≤ A)
    exact (by linarith : (2 : ℝ) ≤ power A D + 1).trans (Real.add_one_le_exp _)
  have hUP : P ^ 7 ≤ Q A U := Q_pow_le A hA D 7
  have hP2 : 4 ≤ P ^ 2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP 2
    norm_num at hh
    exact hh
  have hP4 : 4 * P ≤ Q A U := by
    refine le_trans ?_ hUP
    calc
      _ ≤ P ^ 2 * P := mul_le_mul_of_nonneg_right hP2 (by positivity)
      _ = P ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hbP : ‖b‖ ≤ P := hb.trans hCP
  let x (h : Fin r → ℤ) : CoordinateSpace d :=
    WithLp.toLp 2 (fun j => Int.fract (B (WithLp.toLp 2 (integerCast h)) j))
  have hx (h : Fin r → ℤ) : ‖x h‖ ≤ P := by
    have hh := norm_le_of_coordinates (x h) zero_le_one (fun j => by
      change |Int.fract _| ≤ 1
      rw [Int.abs_fract]
      exact (Int.fract_lt_one _).le)
    simpa only [mul_one] using hh.trans (by simpa only [mul_one] using hdp)
  choose k hk using hhit
  let label (h : Fin r → ℤ) := if hh : h ∈ H then k h hh - ⌊c⌋ else 0
  have hlabel (h) (hh : h ∈ H) :
      |Int.fract c + ⟪b, x h⟫_ℝ - (label h : ℝ)| ≤ Q A C / (N : ℝ) := by
    convert hk h hh using 2
    simp only [label, dite_eq_left hh, Int.cast_sub, Int.fract]
    change c - (⌊c⌋ : ℝ) + ⟪b, x h⟫_ℝ - ((k h hh : ℝ) - (⌊c⌋ : ℝ)) =
      c + ⟪b, x h⟫_ℝ - (k h hh : ℝ)
    ring
  have hη : Q A C / (N : ℝ) ≤ P :=
    (div_le_self (Real.exp_pos _).le hN1).trans hCP
  have hlabels (h) (hh : h ∈ H) : |(label h : ℝ)| ≤ 3 * P ^ 2 := by
    have hv := (abs_real_inner_le_norm b (x h)).trans
      (mul_le_mul hbP (hx h) (norm_nonneg _) (by positivity : 0 ≤ P))
    rw [← pow_two] at hv
    have hfract : |Int.fract c| < 1 := by rw [Int.abs_fract]; exact Int.fract_lt_one c
    have hres := (hlabel h hh).trans hη
    have hp1 : P ≤ P ^ 2 := by nlinarith
    have hid : (label h : ℝ) =
        (Int.fract c + ⟪b, x h⟫_ℝ) - (Int.fract c + ⟪b, x h⟫_ℝ - (label h : ℝ)) := by ring
    calc
      _ ≤ |Int.fract c + ⟪b, x h⟫_ℝ| +
          |Int.fract c + ⟪b, x h⟫_ℝ - (label h : ℝ)| := by
        conv_lhs => rw [hid]
        exact abs_sub _ _
      _ ≤ _ := by linarith [abs_add_le (Int.fract c) ⟪b, x h⟫_ℝ]
  obtain ⟨G, ⟨h₀, hh₀⟩, hG, hGH, heqlabel⟩ :=
    thickFiber H label hP (by positivity : 0 < (N : ℝ) ^ r / Q A C) hcount hlabels
  let z (h : Fin r → ℤ) : JointSpace r d :=
    InvLattice.latticePoint N B h (fun j => ⌊B (WithLp.toLp 2 (integerCast h)) j⌋)
  have hzf (h) (i : Fin r) : (z h).fst i = (N : ℝ)⁻¹ * (h i : ℝ) := rfl
  have hzs (h) : (z h).snd = x h := rfl
  let v (h : Fin r → ℤ) : JointSpace r d := z h - z h₀
  have hinj : Function.Injective (fun h => (v h).fst) := by
    intro h h' heq
    funext j
    have hcoord := congrFun (congrArg WithLp.ofLp heq) j
    change (z h).fst j - (z h₀).fst j = (z h').fst j - (z h₀).fst j at hcoord
    simp only [hzf] at hcoord
    have heq' : (N : ℝ)⁻¹ * (h j : ℝ) = (N : ℝ)⁻¹ * (h' j : ℝ) := by linarith
    exact_mod_cast (mul_left_cancel₀ (inv_ne_zero hNreal.ne') heq')
  let emb : (Fin r → ℤ) ↪ JointSpace r d := ⟨v, fun _ _ eq => hinj (congrArg WithLp.fst eq)⟩
  let S := G.map emb
  have hSproj : Set.InjOn WithLp.fst (S : Set (JointSpace r d)) := by
    intro a ha b' hb' hab
    obtain ⟨h, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨h', _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb')
    exact congrArg v (hinj hab)
  have hdense : (N : ℝ) ^ r / Q A U ≤ (S.card : ℝ) := by
    rw [Finset.card_map]
    refine le_trans ?_ hG
    rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc
      _ ≤ P * P ^ 5 := mul_le_mul_of_nonneg_right hCP (by positivity)
      _ = P ^ 6 := by ring
      _ ≤ _ := (pow_le_pow_right₀ (by linarith) (by decide : 6 ≤ 7)).trans hUP
  have hR : (0 : ℝ) < 4 * P := by positivity
  have hzmem (h) : z h ∈ jointLattice N B :=
    (InvLattice.mem_jointLattice_iff hN.1 B _).mpr ⟨h, _, rfl⟩
  have hS (a) (ha : a ∈ S) : a ∈ jointLattice N B ∧ ‖a‖ ≤ 4 * P ∧
      |⟪b, a.snd⟫_ℝ| ≤ Q A U / (N : ℝ) := by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp ha
    have h₁ := hGH hh
    have h₀H := hGH hh₀
    change v h ∈ jointLattice N B ∧ ‖v h‖ ≤ 4 * P ∧ _
    refine ⟨(jointLattice N B).sub_mem (hzmem h) (hzmem h₀), ?_, ?_⟩
    · have hFirst : ∀ i : Fin r, |(v h).fst i| ≤ 2 := by
        intro i
        change |(z h).fst i - (z h₀).fst i| ≤ _
        rw [hzf, hzf, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        have hi (y) (hy : y ∈ H) : |(y i : ℝ)| ≤ (N : ℝ) := by
          exact_mod_cast hbox y hy i
        calc
          _ ≤ (N : ℝ)⁻¹ * (|(h i : ℝ)| + |(h₀ i : ℝ)|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
          _ ≤ (N : ℝ)⁻¹ * (N + N) :=
            mul_le_mul_of_nonneg_left (add_le_add (hi h h₁) (hi h₀ h₀H)) (by positivity)
          _ = _ := by field_simp; ring
      have hSecond : ∀ j : Fin d, |(v h).snd j| ≤ 1 := by
        intro j
        change |Int.fract (B (WithLp.toLp 2 (integerCast h)) j) -
          Int.fract (B (WithLp.toLp 2 (integerCast h₀)) j)| ≤ 1
        apply abs_le.mpr
        constructor <;> linarith [Int.fract_nonneg (B (WithLp.toLp 2 (integerCast h)) j),
          Int.fract_lt_one (B (WithLp.toLp 2 (integerCast h)) j),
          Int.fract_nonneg (B (WithLp.toLp 2 (integerCast h₀)) j),
          Int.fract_lt_one (B (WithLp.toLp 2 (integerCast h₀)) j)]
      have ha₁ := (norm_le_of_coordinates _ (by norm_num) hFirst).trans
        (mul_le_mul_of_nonneg_right hrp (by norm_num : (0 : ℝ) ≤ 2))
      have ha₂ : ‖(v h).snd‖ ≤ P := by
        simpa using (norm_le_of_coordinates _ zero_le_one hSecond).trans (by simpa using hdp)
      have hsq := WithLp.prod_norm_sq_eq_of_L2 (v h)
      have hs₁ := pow_le_pow_left₀ (norm_nonneg _) ha₁ 2
      have hs₂ := pow_le_pow_left₀ (norm_nonneg _) ha₂ 2
      by_contra! hbad
      have hlt := pow_lt_pow_left₀ hbad hR.le (by decide : 2 ≠ 0)
      nlinarith
    · change |⟪b, (z h).snd - (z h₀).snd⟫_ℝ| ≤ _
      rw [hzs, hzs, inner_sub_right]
      have he := heqlabel h hh h₀ hh₀
      have hdiff : ⟪b, x h⟫_ℝ - ⟪b, x h₀⟫_ℝ =
          (Int.fract c + ⟪b, x h⟫_ℝ - (label h : ℝ)) -
          (Int.fract c + ⟪b, x h₀⟫_ℝ - (label h₀ : ℝ)) := by rw [he]; ring
      rw [hdiff]
      refine (abs_sub _ _).trans ((add_le_add (hlabel h h₁) (hlabel h₀ h₀H)).trans ?_)
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hNreal.le
      exact (add_le_add hCP hCP).trans ((by linarith : P + P ≤ 4 * P).trans hP4)
  have hdim : ControlledCount A U d :=
    hd.trans (InvSize.boundsMonotone A C U hA (hCD.trans hDU)).1
  obtain ⟨hq, hqQ, _, hproj, hW, T, hT, _, hgraph⟩ :=
    hquant A N d hA hN hdim B S b (4 * P) hR hP4 hdense hS hSproj
  let E := slice S
  let W := verticalSpace E
  refine ⟨W, hW, lift_column hN.1 B E T hgraph hq hqQ hT, ?_⟩
  intro w hw
  let u : E := ⟨verticalInclusion r d w, hw⟩
  let a := E.orthogonalProjectionOnto (verticalInclusion r d b)
  have hi : ⟪a, u⟫_ℝ = ⟪b, w⟫_ℝ := by
    dsimp only [a]
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, WithLp.prod_inner_apply]
    simp [u, verticalInclusion]
  have hu : ‖u‖ = ‖w‖ := WithLp.norm_toLp_snd 2 _ _ w
  rw [← hi]
  calc
    _ ≤ ‖a‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := by rw [hu, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hproj (norm_nonneg _)

end

end LocalUniformity.LatticeSlice
