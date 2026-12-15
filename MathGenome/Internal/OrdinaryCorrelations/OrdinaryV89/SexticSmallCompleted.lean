import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSmallCompleted
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticDualTail
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPowerfulRows
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticSmallCompleted

open LocalUniformity.Eisenstein CompletedSpec ZMaskSpec
open SexticPowerfulRows.Spec (RowSplit powerfulBand exceptionalDivisors)
open scoped BigOperators

noncomputable section

open private reflected_band_bound small_cube_scale
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticDualTail
open private split_norm norm_one_le from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPowerfulRows
open private dyadicIndex dyadicIndex_spec dyadicIndex_mono dyadic_band_count
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveStepErrorSum
open private finite_units
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CompletedSquare

private theorem sum_fibers {α β G : Type*} [Fintype α] [Fintype β] [DecidableEq β] [AddCommMonoid G]
    (label : α → β) (v : α → G) :
    (∑ b, ∑ a : {a // label a = b}, v a.val) = ∑ a, v a := by
  let e := Equiv.sigmaFiberEquiv label
  exact (Fintype.sum_sigma (fun a => v (e a))).symm.trans (e.sum_comp v)

private theorem norm_sum_sq {α : Type*} [Fintype α] (v : α → ℂ) :
    ‖∑ a, v a‖ ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a, ‖v a‖ ^ 2 := by
  classical
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ)
    (Finset.univ : Finset α) (fun _ => 1) (fun a => ‖v a‖)

set_option maxHeartbeats 1500000 in
theorem completed_estimate : Spec.completedEstimate := by
  classical
  intro moduli S D₀ ξ ratios I hUpper ε hε
  let δ := min (ε / 30) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδε : 27 * δ ≤ ε := by
    have h := min_le_left (ε / 30) (1 : ℝ)
    dsimp only [δ]
    linarith
  obtain ⟨B, K, hB, hK, hb⟩ := reflected_band_bound D₀ ξ ratios I hUpper δ hδ hδ₁
  obtain ⟨A, hA, hcount⟩ := SexticPowerfulRows.small_group_count moduli S D₀.valid
    ratios hUpper δ hδ
  obtain ⟨L, hL, hbands⟩ := dyadic_band_count δ hδ
  let U := max 1 hUpper
  let E := 1 + K * U ^ 3
  let B' := B * (2 * U) ^ δ * E ^ (2 * δ) * Real.sqrt (2 + K)
  let C := (L * U ^ δ) ^ 2 * A * B' ^ 2
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hE : 1 ≤ E := by dsimp only [E]; linarith [show 0 ≤ K * U ^ 3 by positivity]
  have hB' : 0 < B' := by dsimp only [B']; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro f D R F H hrange hRsmall hFsmall b hbq V hV Y hY c hc
  have hr := hrange
  obtain ⟨hD,hR,hF,_,_,hUpper₀,hH,hHup⟩ := hr
  have hD₀ : 0 < D := by linarith
  have hD₁ : 1 ≤ D := by linarith
  have hY₁ : 1 ≤ Y.val :=
    small_cube_scale hD hR hF (norm_one_le b) hRsmall.le hFsmall.le hbq hY
  have hFD : F ≤ D := hFsmall.le.trans (by
    conv_rhs => rw [← Real.rpow_one D]
    exact Real.rpow_le_rpow_of_exponent_le hD₁ (by norm_num))
  have hHUD : H ≤ U * D := hHup.trans (by
    have hh : D / R ^ 2 ≤ D := div_le_self hD₀.le (one_le_pow₀ hR)
    exact mul_le_mul (le_max_right _ _) hh (by positivity) hU₀.le)
  let Rows := SexticRows.Spec.rowIndexValue H
  let forget (k : Rows) : CompletedSquareSpec.Rows H := ⟨k.val, k.property.2⟩
  let : Finite (CompletedSquareSpec.Rows H) := CompletedSquare.finiteRows H
  let : Finite Rows := Finite.of_injective forget fun _ _ h =>
    Subtype.ext (congrArg (fun k : CompletedSquareSpec.Rows H => k.val) h)
  let : Fintype Rows := Fintype.ofFinite _
  let rowIdeal (k : Rows) := elementIdeal k.val.val k.val.property
  let factors (k : Rows) := (SexticPowerfulRows.decomposition S f.val.val k.val
    (rowIdeal k) rfl).exists.choose
  let u (k : Rows) := (factors k).1
  let t (k : Rows) := (factors k).2.1
  let d (k : Rows) := (factors k).2.2.1
  let m (k : Rows) := (factors k).2.2.2
  have hs (k : Rows) : RowSplit S f.val.val (rowIdeal k) k.val.val (u k,t k,d k,m k) := by
    have h := (SexticPowerfulRows.decomposition S f.val.val k.val
      (rowIdeal k) rfl).exists.choose_spec
    simpa only [u, t, d, m, factors, Prod.mk.eta] using h
  have hprops (k : Rows) := SexticPowerfulRows.split_properties S f.val.val k.val
    (rowIdeal k) (u k,t k,d k,m k) D₀.valid.2.2.1 rfl (hs k)
  have hnorm (k : Rows) :
      (idealNorm (t k) : ℝ) * idealNorm (d k) * idealNorm (m k) ≤ H :=
    (split_norm rfl (hs k)).le.trans k.property.2
  have htH (k : Rows) : (idealNorm (t k) : ℝ) ≤ H := by
    refine le_trans ?_ (hnorm k)
    calc
      _ ≤ (idealNorm (t k) : ℝ) * idealNorm (d k) :=
        le_mul_of_one_le_right (by positivity) (norm_one_le _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (norm_one_le _)
  have hmH (k : Rows) : (idealNorm (m k) : ℝ) ≤ H := by
    refine le_trans ?_ (hnorm k)
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (norm_one_le _) (norm_one_le _))
  -- The two dyadic indices and the factor group assign each row to one fiber.
  let Bands := Fin (dyadicIndex H + 1) × Fin (dyadicIndex H + 1)
  let band (k : Rows) : Bands :=
    (⟨_, Nat.lt_succ_of_le (dyadicIndex_mono (htH k))⟩,
     ⟨_, Nat.lt_succ_of_le (dyadicIndex_mono (hmH k))⟩)
  let v (k : Rows) := c k * SexticRows.Spec.tValue D₀ ξ k.val f.val V Y
  let mass (k : Rows) := ‖c k‖ ^ 2
  let X := F * H + F ^ 3 * H ^ 2 / Y.val
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hband (a : Bands) :
      ‖∑ k : {k // band k = a}, v k.val‖ ^ 2 ≤
        A * B' ^ 2 * D ^ (25 * δ) * X * ∑ k : {k // band k = a}, mass k.val := by
    let J := (2 : ℝ) ^ a.1.val
    let M := (2 : ℝ) ^ a.2.val
    have hJ : 1 ≤ J := one_le_pow₀ (by norm_num)
    have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
    have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
    let Groups := Integerˣ × powerfulBand J × exceptionalDivisors S f.val.val
    let subRows := {k // band k = a}
    let : Finite Integerˣ := finite_units
    let : Finite (powerfulBand J) := (SexticPowerfulRows.powerful_count.choose_spec.2 J hJ).1.to_subtype
    let : Finite (exceptionalDivisors S f.val.val) :=
      (SexticPowerfulRows.exceptional_count moduli S D₀.valid f.val.val).1.to_subtype
    let : Fintype Groups := Fintype.ofFinite _
    have htBand (k : subRows) : InDyadicBand J (idealNorm (t k.val) : ℝ) := by
      have he := congrArg (fun a : Bands => a.1.val) k.property
      change dyadicIndex (idealNorm (t k.val) : ℝ) = a.1.val at he
      simpa only [J, ← he] using dyadicIndex_spec (norm_one_le (t k.val))
    have hmBand (k : subRows) : InDyadicBand M (idealNorm (m k.val) : ℝ) := by
      have he := congrArg (fun a : Bands => a.2.val) k.property
      change dyadicIndex (idealNorm (m k.val) : ℝ) = a.2.val at he
      simpa only [M, ← he] using dyadicIndex_spec (norm_one_le (m k.val))
    let group (k : subRows) : Groups :=
      (u k.val, ⟨t k.val, (hprops k.val).1, htBand k⟩,
        ⟨d k.val, SexticPowerfulRows.row_exceptional S f.val.val _ _ _ (hs k.val)⟩)
    let G (g : Groups) := {k // group k = g}
    have hgroup (g : Groups) :
        ‖∑ k : G g, v k.val.val‖ ^ 2 ≤
          B' ^ 2 * D ^ (24 * δ) * (X / Real.sqrt J) * ∑ k : G g, mass k.val.val := by
      cases isEmpty_or_nonempty (G g) with
      | inl he => simp
      | inr hn =>
        let k₀ := Classical.choice hn
        have hfactors (k : G g) :
            RowSplit S f.val.val (rowIdeal k.val.val) k.val.val.val.val
              (g.1,g.2.1.val,g.2.2.val,m k.val.val) := by
          have hu := congrArg Prod.fst k.property
          have ht := congrArg (fun g : Groups => g.2.1.val) k.property
          have hd := congrArg (fun g : Groups => g.2.2.val) k.property
          change u k.val.val = g.1 at hu
          change t k.val.val = g.2.1.val at ht
          change d k.val.val = g.2.2.val at hd
          rw [← hu, ← ht, ← hd]
          exact hs k.val.val
        have hMX : M ≤ H / J := SexticPowerfulRows.block_bound S f.val.val H
          k₀.val.val _ _ J M rfl (hfactors k₀) hJ g.2.1.property.2 hM (hmBand k₀.val)
        have hHX : 1 ≤ H / J := hM.trans hMX
        have hJH : J ≤ H := by simpa using (le_div_iff₀ hJ₀).mp hHX
        have hMH : M ≤ H := hMX.trans (div_le_self (by positivity) hJ)
        let p (k : G g) : SexticReflectedBlocks.Spec.BlockRows (S := S) f.val.val
            g.1 g.2.1.val g.2.2.val H M :=
          ⟨(k.val.val, m k.val.val), hfactors k, hmBand k.val⟩
        have hp : Function.Injective p := fun _ _ he =>
          Subtype.ext (Subtype.ext (congrArg (fun z => z.val.1) he))
        let W := max 1 (K * M ^ 2 * F ^ 2 * J / Y.val)
        have hW : 1 ≤ W := le_max_left _ _
        -- The auxiliary powers of the dyadic and dual scales cost only powers of D.
        have hWpoly : W ≤ E * D ^ 5 := by
          refine max_le (one_le_mul_of_one_le_of_one_le hE (one_le_pow₀ hD₁)) ?_
          calc
            _ ≤ K * M ^ 2 * F ^ 2 * J := div_le_self (by positivity) hY₁
            _ ≤ K * (U * D) ^ 2 * D ^ 2 * (U * D) := by
              gcongr
              · exact hMH.trans hHUD
              · exact hJH.trans hHUD
            _ = (K * U ^ 3) * D ^ 5 := by ring
            _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (by positivity); dsimp only [E]; linarith
        let Z := H ^ 2 * F ^ 2 / (J * Y.val)
        have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
        have hWshape : M + W ≤ (2 + K) * (H / J + Z) := by
          have hz : K * M ^ 2 * F ^ 2 * J / Y.val ≤ K * Z := calc
            _ ≤ K * (H / J) ^ 2 * F ^ 2 * J / Y.val := by gcongr
            _ = _ := by dsimp only [Z]; field_simp
          have hw : W ≤ H / J + K * Z :=
            max_le (by linarith [show 0 ≤ K * Z by positivity]) (by linarith)
          nlinarith [show 0 ≤ K * (H / J) by positivity]
        have hMpow : (2 * M) ^ δ ≤ (2 * U) ^ δ * D ^ δ := by
          rw [← Real.mul_rpow (by positivity) hD₀.le]
          apply Real.rpow_le_rpow (by positivity) _ hδ.le
          linarith [hMH.trans hHUD]
        have hWpow : W ^ (2 * δ) ≤ E ^ (2 * δ) * D ^ (10 * δ) := by
          refine (Real.rpow_le_rpow (by positivity) hWpoly (by positivity)).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast D,
            ← Real.rpow_mul hD₀.le]
          congr 2
          push_cast
          ring
        have hroot := (Real.sqrt_le_sqrt hWshape).trans_eq (Real.sqrt_mul (by positivity) _)
        have h := hb f D R F H hrange hRsmall hFsmall g.1 g.2.1.val g.2.2.val J M
          hJ hM hMX g.2.1.property V hV Y (G g) p hp (fun k => c k.val.val)
        let μ := ∑ k : G g, mass k.val.val
        have hμ : 0 ≤ μ := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hn' : ‖∑ k : G g, v k.val.val‖ ≤ B' * D ^ (12 * δ) *
            Real.sqrt (F * Real.sqrt J) * Real.sqrt (H / J + Z) * Real.sqrt μ := by
          refine h.trans ?_
          calc
            _ ≤ B * D^δ * Real.sqrt (F * Real.sqrt J) * ((2*U)^δ * D^δ) *
                (E^(2*δ) * D^(10*δ)) *
                (Real.sqrt (2+K) * Real.sqrt (H / J + Z)) * Real.sqrt μ := by gcongr
            _ = _ := by
              have hpow : D^δ * D^δ * D^(10*δ) = D^(12*δ) := by
                rw [← Real.rpow_add hD₀, ← Real.rpow_add hD₀]
                congr 1
                ring
              dsimp only [B']
              rw [← hpow]
              ring
        refine (pow_le_pow_left₀ (norm_nonneg _) hn' 2).trans_eq ?_
        rw [mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt hμ, Real.sq_sqrt (by positivity : 0 ≤ H / J + Z),
          Real.sq_sqrt (by positivity : 0 ≤ F * Real.sqrt J),
          ← Real.rpow_natCast (D ^ (12 * δ)) 2, ← Real.rpow_mul hD₀.le]
        have hpow : (12 * δ) * ((2 : ℕ) : ℝ) = 24 * δ := by push_cast; ring
        rw [hpow]
        have hshape : F * Real.sqrt J * (H / J + Z) = X / Real.sqrt J := by
          have hr : Real.sqrt J ^ 2 = J := Real.sq_sqrt hJ₀.le
          have hr₀ : 0 < Real.sqrt J := Real.sqrt_pos.2 hJ₀
          dsimp only [Z, X]
          field_simp
          linear_combination hr
        rw [mul_assoc (B' ^ 2 * D ^ (24 * δ)), hshape]
    rw [← sum_fibers group (fun k => v k.val)]
    refine (norm_sum_sq _).trans ?_
    -- The group count cancels the inverse square root of J in the squared bound.
    have hcard : (Fintype.card Groups : ℝ) ≤ A * D ^ δ * Real.sqrt J := by
      rw [← Nat.card_eq_fintype_card]
      exact hcount f D R F H J hrange hFsmall hJ
    calc
      _ ≤ (A * D ^ δ * Real.sqrt J) *
          ∑ g : Groups, (B' ^ 2 * D ^ (24 * δ) * (X / Real.sqrt J)) *
            ∑ k : G g, mass k.val.val := by
        exact mul_le_mul hcard (Finset.sum_le_sum fun g _ => hgroup g)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by
        rw [← Finset.mul_sum, sum_fibers group (fun k => mass k.val)]
        have hr : 0 < Real.sqrt J := Real.sqrt_pos.2 hJ₀
        have hpow : D ^ δ * D ^ (24 * δ) = D ^ (25 * δ) := by
          rw [← Real.rpow_add hD₀]
          congr 1
          ring
        rw [← hpow]
        field_simp
        ring
  have hnb : (Fintype.card Bands : ℝ) ≤ (L * U ^ δ) ^ 2 * D ^ (2 * δ) := by
    have hn : (dyadicIndex H + 1 : ℝ) ≤ (L * U ^ δ) * D ^ δ := by
      refine (hbands H hH).trans ?_
      rw [mul_assoc, ← Real.mul_rpow hU₀.le hD₀.le]
      gcongr
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    refine (mul_le_mul hn hn (by positivity) (by positivity)).trans_eq ?_
    have hd : (D ^ δ) ^ 2 = D ^ (2 * δ) := by
      rw [← Real.rpow_natCast (D^δ) 2, ← Real.rpow_mul hD₀.le]
      congr 1
      push_cast
      ring
    rw [← hd]
    ring
  have hmass : ∑ k : Rows, mass k ≤ 1 := by
    simpa only [SexticRows.Spec.coefficientBoundValue, tsum_fintype, mass] using hc
  simp only [tsum_fintype]
  change ‖∑ k : Rows, v k‖ ^ 2 ≤ C * D ^ ε * X
  rw [← sum_fibers band v]
  refine (norm_sum_sq _).trans ?_
  calc
    _ ≤ ((L * U ^ δ) ^ 2 * D ^ (2 * δ)) *
        ∑ a : Bands, (A * B' ^ 2 * D ^ (25 * δ) * X) *
          ∑ k : {k // band k = a}, mass k.val := by
      exact mul_le_mul hnb (Finset.sum_le_sum fun a _ => hband a)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = C * D ^ (27 * δ) * X * ∑ k : Rows, mass k := by
      rw [← Finset.mul_sum, sum_fibers band mass]
      have hpow : D ^ (2 * δ) * D ^ (25 * δ) = D ^ (27 * δ) := by
        rw [← Real.rpow_add hD₀]
        congr 1
        ring
      rw [← hpow]
      dsimp only [C]
      ring
    _ ≤ _ := by
      have he := Real.rpow_le_rpow_of_exponent_le hD₁ hδε
      calc
        _ ≤ C * D ^ ε * X * 1 := by gcongr
        _ = _ := mul_one _

end
end OrdinaryV89.SexticSmallCompleted
