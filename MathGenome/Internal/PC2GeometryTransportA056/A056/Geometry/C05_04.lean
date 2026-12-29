import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C05_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMinimaLower
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMinimaTranslate

open scoped Pointwise ENNReal Topology
open MeasureTheory Filter Module
namespace A056.Geometry
open GLattice
variable {n : ℕ} [NeZero n]

-- At level k the first k factors are fixed and all remaining factors equal m k.
private theorem chainBound (m : Fin n → ℝ) (hp : ∀ i, 0 < m i)
    (V : Fin n → ℝ≥0∞) (W : ℝ≥0∞)
    (base : ENNReal.ofReal (m 0 ^ n) * W ≤ V 0)
    (step : ∀ i j : Fin n, j.val = i.val + 1 →
      ENNReal.ofReal (m j / m i)^(n - j.val) * V i ≤ V j) :
    let j : Fin n := ⟨n-1, by have := NeZero.pos n; omega⟩; ENNReal.ofReal (∏ i, m i) * W ≤ V j := by
  let S := fun k : ℕ => Finset.univ.filter (fun i : Fin n => i.val < k)
  have succS (i : Fin n) : S (i.val + 1) = insert i (S i.val) := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have aux (k : ℕ) (hk : k < n) :
      ENNReal.ofReal ((∏ x ∈ S k, m x) * m ⟨k,hk⟩ ^ (n-k)) * W ≤ V ⟨k,hk⟩ := by
    induction k with
    | zero =>
      have he : S 0 = ∅ := by simp [S]
      rw [he, Finset.prod_empty, one_mul, Nat.sub_zero]
      exact base
    | succ k ih =>
      let i : Fin n := ⟨k, by omega⟩
      let j : Fin n := ⟨k+1,hk⟩
      refine le_trans ?_ (step i j rfl)
      refine le_trans ?_ (mul_le_mul_right (ih i.isLt) _)
      rw [← mul_assoc, ← ENNReal.ofReal_pow (div_pos (hp j) (hp i)).le,
        ← ENNReal.ofReal_mul (pow_nonneg (div_pos (hp j) (hp i)).le _)]
      apply le_of_eq
      congr 2
      rw [show S (k+1) = insert i (S k) from succS i,
          Finset.prod_insert (by simp [S,i]), show n-k = n-(k+1)+1 by omega, pow_succ]
      change m i * _ * m j ^ (n-(k+1)) =
        (m j / m i) ^ (n-(k+1)) * (_ * (m i ^ (n-(k+1)) * m i))
      rw [div_pow]
      have h := (hp i).ne'
      field_simp
  let j : Fin n := ⟨n-1, by have := NeZero.pos n; omega⟩
  have hj : j.val + 1 = n := by unfold j; have := NeZero.pos n; simp; omega
  have he : Finset.univ = insert j (S j.val) := by
    rw [← succS, hj]
    ext x
    simp [S, x.isLt]
  change _ ≤ V j
  have h := aux j.val j.isLt
  rw [he, Finset.prod_insert (by simp [S]), mul_comm (m j)]
  rw [show n-j.val = 1 by omega, pow_one] at h
  exact h

private theorem boxBound (T : Set (E n)) (hc : IsCompact T) :
    ∃ C : ℝ, ∀ q : ℕ,
      volume ((integerGrid ∩ {x : E n | ∀ i, x i ∈ Set.Icc (-(q : ℝ)) q}) + T) ≤
        ENNReal.ofReal (2 * (q : ℝ) + C)^n := by
  obtain ⟨r,hr⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  refine ⟨2*r, fun q => ?_⟩
  let D := Set.pi Set.univ fun _ : Fin n => Set.Icc (-(q : ℝ)-r) (q+r)
  have hd : MeasurableSet D := MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc
  refine le_trans (measure_mono (t := (WithLp.ofLp : E n → Fin n → ℝ) ⁻¹' D) ?_) ?_
  · rintro _ ⟨x,hx,y,hy,rfl⟩ i _
    have h := (PiLp.norm_apply_le y i).trans (hr y hy)
    rw [Real.norm_eq_abs] at h
    exact ⟨by change -(q : ℝ)-r ≤ x i + y i; linarith [(hx.2 i).1,(abs_le.mp h).1],
      by change x i + y i ≤ (q : ℝ)+r; linarith [(hx.2 i).2,(abs_le.mp h).2]⟩
  · rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hd.nullMeasurableSet]
    unfold D
    rw [volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc, show (q : ℝ)+r-(-q-r) = 2*q+2*r by ring]

-- Replace 2q+1 by 2q in the lower estimate before dividing by q^n.
private theorem gridUpper (K : ConvexBody (E n))
    (hs : -(K : Set (E n)) = (K : Set (E n)))
    (hi : (interior (K : Set (E n))).Nonempty) :
    volume (K : Set (E n)) * ENNReal.ofReal
      (∏ i, successiveMinimum K (lattice (LinearEquiv.refl ℝ (E n))) i) ≤ 2^n := by
  let L := lattice (LinearEquiv.refl ℝ (E n))
  let m := successiveMinimum K L
  have hp : ∀ i, 0 < m i := (attainMinima K L ⟨_,rfl⟩ hs hi).1
  let j : Fin n := ⟨n-1, by have := NeZero.pos n; omega⟩
  obtain ⟨C,hC⟩ := boxBound _ (K.isCompact.smul (m j / 2))
  have ht : Tendsto (fun q : ℕ => ENNReal.ofReal (2 + C / q)^n) atTop (𝓝 (2^n)) := by
    simpa using ENNReal.Tendsto.pow (n := n) (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (2:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat C)))
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  let Q := integerGrid ∩ {x : E n | ∀ i, x i ∈ Set.Icc (-(q : ℝ)) q}
  let V := fun i => volume (Q + (m i / 2) • (K : Set (E n)))
  obtain ⟨hb,hts⟩ := minimaTranslate K hs hi q hq
  have base : ENNReal.ofReal (m 0 ^ n) * ((q : ℝ≥0∞)^n * volume (K : Set (E n))) ≤ V 0 := by
    change V 0 = (2 * (q : ℝ≥0∞) + 1)^n * ENNReal.ofReal (m 0 / 2)^n * volume (K : Set (E n)) at hb
    rw [hb, ← mul_assoc, ENNReal.ofReal_pow (hp 0).le, ← mul_pow]
    apply mul_le_mul_left
    rw [← mul_pow]
    apply pow_le_pow_left'
    refine le_trans ?_ (mul_le_mul_left (le_self_add (a := 2 * (q : ℝ≥0∞)) (b := 1)) _)
    rw [mul_comm (ENNReal.ofReal _), mul_comm 2, mul_assoc]
    apply mul_le_mul_right
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have h := (chainBound m hp V _ base hts).trans (hC q)
  apply (ENNReal.mul_le_mul_iff_right (a := (q : ℝ≥0∞)^n)
    (pow_ne_zero _ (by positivity)) (by finiteness)).mp
  rw [← mul_pow, ← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_mul hqr.le,
      show (q:ℝ) * (2+C/q) = 2*q+C by field_simp, ENNReal.ofReal_natCast]
  rw [mul_comm (ENNReal.ofReal _), mul_assoc] at h
  exact h

private theorem changeMinima (K D : ConvexBody (E n)) (B : E n ≃ₗ[ℝ] E n)
    (he : B '' (D : Set (E n)) = (K : Set (E n))) :
    successiveMinimum D (lattice (LinearEquiv.refl ℝ (E n))) =
    successiveMinimum K (lattice B) := by
  have hL : B '' (lattice (LinearEquiv.refl ℝ (E n)) : Set (E n)) =
      (lattice B : Set (E n)) := by
    rw [lattice_eq_image, lattice_eq_image, show (LinearEquiv.refl ℝ (E n)) '' integerGrid =
      (integerGrid : Set (E n)) from Set.image_id _]
  have ht (t : ℝ) : B '' (t • (D : Set (E n))) = t • (K : Set (E n)) := by
    rw [← he]
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(map_smul B t x).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,map_smul B t x⟩
  funext i
  unfold successiveMinimum
  congr 1
  ext t
  simp only [Set.mem_setOf_eq]
  rw [← B.finrank_map_eq, Submodule.map_span, LinearEquiv.coe_coe, Set.image_inter B.injective, hL, ht]

theorem minkowskiSecond :
  ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n)) (B : E n ≃ₗ[ℝ] E n),
    -(K : Set (E n)) = (K : Set (E n)) →
    (interior (K : Set (E n))).Nonempty →
    let m := successiveMinimum K (lattice B)
    (∀ i, 0 < m i) ∧ Monotone m ∧
    (∃ u : Fin n → E n, LinearIndependent ℝ u ∧
      ∀ i, u i ∈ lattice B ∧ u i ∈ m i • (K : Set (E n))) ∧
    ENNReal.ofReal ((2 : ℝ)^n / n.factorial) * covolume B ≤
      euclideanVolume n (K : Set (E n)) * ENNReal.ofReal (∏ i, m i) ∧
    euclideanVolume n (K : Set (E n)) * ENNReal.ofReal (∏ i, m i) ≤
      2^n * covolume B := by
  intro n _ K B hs hi m
  obtain ⟨hp,hm,hu⟩ := attainMinima K (lattice B) ⟨B,rfl⟩ hs hi
  refine ⟨hp,hm,hu,minimaLower K B hs hi,?_⟩
  let D : ConvexBody (E n) :=
    ⟨B.symm '' (K : Set (E n)), K.convex.linear_image B.symm.toLinearMap,
      K.isCompact.image B.symm.continuous_of_finiteDimensional, K.nonempty.image _⟩
  have he : B '' (D : Set (E n)) = (K : Set (E n)) := by
    change B '' (B.symm '' (K : Set (E n))) = _
    simp [Set.image_image]
  have hD (x : E n) : x ∈ (D : Set (E n)) ↔ B x ∈ (K : Set (E n)) := by
    rw [← he]
    exact ⟨fun hx => ⟨x,hx,rfl⟩, fun ⟨y,hy,hyx⟩ => B.injective hyx ▸ hy⟩
  have hsym : -(D : Set (E n)) = (D : Set (E n)) := by
    ext x
    rw [Set.mem_neg, hD, hD, map_neg, ← Set.mem_neg, hs]
  have hint : (interior (D : Set (E n))).Nonempty := by
    let e := B.symm.toContinuousLinearEquiv.toHomeomorph
    change (interior (e '' (K : Set (E n)))).Nonempty
    rw [← e.image_interior]
    exact hi.image _
  have h := gridUpper D hsym hint
  rw [changeMinima K D B he] at h
  have hv : euclideanVolume n (K : Set (E n)) = covolume B * volume (D : Set (E n)) := by
    rw [← he, covolume_eq_det]
    exact Measure.addHaar_image_linearMap _ B.toLinearMap _
  rw [hv, mul_assoc, mul_comm (2^n : ℝ≥0∞)]
  exact mul_le_mul_right h _

end A056.Geometry
