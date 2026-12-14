import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TriangleCompletion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridMerge

namespace LocalUniformity.TriangleCompletion

open SpRelationSpec GridDSpec
open FilteredNilmanifold (dilate)

open private weight_exists weight_le diameter_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam

universe u v w

private theorem dilate_adapted {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {F : FilteredLieGroup N k} (a : ℝ) {g : ℝ → N.G} (hg : F.IsAdapted g) :
    F.IsAdapted (dilate a g) := by
  change F.IsAdapted (fun t => g (a * t))
  simpa only [add_zero] using Word.affine N k F a 0 g hg

private theorem grid_after_dilation {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {F : FilteredLieGroup N k} {Λ : Subgroup N.G} {q : ℕ}
    (hq : 0 < (q : ℝ)) (p : ℕ) {γ : ℝ → N.G} (hγ : F.OnGrid 1 Λ γ) :
    F.OnGrid (q : ℝ) Λ (dilate ((p : ℝ) / q) γ) := by
  refine ⟨dilate_adapted _ hγ.1, fun n => ?_⟩
  have h : (p : ℝ) / q * ((q : ℝ) * (n : ℝ)) = (p : ℝ) * (n : ℝ) := by
    field_simp
  simpa only [dilate, h, one_mul, Int.cast_mul, Int.cast_natCast] using hγ.2 ((p : ℤ) * n)

private theorem errorBound {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {I : ShortInterval} {L : ℝ} {E : ℝ → N.G} (h : HasDiameter F b I L E) :
    GridMergeSpec.ErrorBound k b I (L ^ ((k + 1) * k)) E := by
  obtain ⟨_, hI, hL, _, a, ha, hb⟩ := h
  refine ⟨a, ?_, fun t => ?_⟩
  · intro m i
    obtain ⟨j, hj⟩ := weight_exists (F := F) (b := b) i
    by_cases hm : (m : ℕ) ≤ j
    · exact ((hb i j hj m).1 hm).trans
        (pow_le_pow_right₀ (by linarith) ((Nat.sub_le ..).trans
          (Nat.mul_le_mul_left _ (weight_le hj))))
    · rw [(hb i j hj m).2 (lt_of_not_ge hm), abs_zero]
      positivity
  · rw [ha, show (I.v + I.length * t - I.v) / I.length = t by
      field_simp; ring]

private theorem commonWindow {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {F : FilteredLieGroup N k} {V : Type w} (W : WindowFamily F V)
    (a z : V × ℕ) (ha : 0 < (a.2 : ℝ)) :
    DiamSpec.comparisonWindow W ((a.2 : ℝ) * z.2) a =
      (window W a.1).divide (z.2 : ℝ) := by
  unfold DiamSpec.comparisonWindow
  rw [show (a.2 : ℝ) * z.2 / a.2 = z.2 by field_simp]

private theorem composedComparison (k d : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      {V : Type w} (W : WindowFamily X.toFilteredLieGroup V)
      (Λ : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra)
      (H D T : ℝ) (a y z : V × ℕ) (E F γ δ : ℝ → N.G),
      ControlledModel X Λ b H → 0 < T →
      Comparison W b Λ T D a y E γ → Comparison W b Λ T D y z F δ →
      let U := fun t => E ((z.2 : ℝ) / y.2 * t) * F ((a.2 : ℝ) / y.2 * t)
      let ρ := fun t => δ ((a.2 : ℝ) / y.2 * t) * γ ((z.2 : ℝ) / y.2 * t)
      (∀ t, dilate (z.2 : ℝ) (W.trajectory a.1) t =
        U t * dilate (a.2 : ℝ) (W.trajectory z.1) t * ρ t) ∧
      X.OnGrid (y.2 : ℝ) Λ ρ ∧
      HasDiameter X.toFilteredLieGroup b ((window W a.1).divide (z.2 : ℝ))
        (H ^ c * D) U ∧
      HasDiameter X.toFilteredLieGroup b ((window W z.1).divide (a.2 : ℝ))
        (H ^ c * D) (fun t => (U t)⁻¹) := by
  obtain ⟨s, hs⟩ := Diam.diameter_on_comparison_path.{u,v,w} k d
  obtain ⟨m, hm⟩ := Diam.diameterMul.{u,v} (k := k) (d := d)
  refine ⟨m + s + 1, by omega, ?_⟩
  intro N X V W Λ b H D T a y z E F γ δ hmodel hT hxy hyz
  dsimp only
  have ha : 0 < (a.2 : ℝ) := by exact_mod_cast hxy.1.1.pos
  have hy : 0 < (y.2 : ℝ) := by exact_mod_cast hxy.2.1.1.pos
  have hz : 0 < (z.2 : ℝ) := by exact_mod_cast hyz.2.1.1.pos
  let path : Fin 3 → V × ℕ := Fin.cases a (Fin.cases y fun _ => z)
  have hband : ∀ i, PrimeInBand T (path i).2 := by
    intro i
    fin_cases i
    · exact hxy.1
    · exact hxy.2.1
    · exact hyz.2.1
  have hpath : ∀ i : Fin 2, Related W b Λ T D (path i.castSucc) (path i.succ) := by
    intro i
    fin_cases i
    · exact ⟨E, γ, hxy⟩
    · exact ⟨F, δ, hyz⟩
  have htransport := hs W b Λ T D ((a.2 : ℝ) * z.2) 2 path hT
    (mul_pos ha hz) hband hpath
  have hratioE : (a.2 : ℝ) * z.2 / ((a.2 : ℝ) * y.2) = (z.2 : ℝ) / y.2 := by
    field_simp
  have hratioF : (a.2 : ℝ) * z.2 / ((y.2 : ℝ) * z.2) = (a.2 : ℝ) / y.2 := by
    field_simp
  have hError (j : Fin 3) :
      HasDiameter X.toFilteredLieGroup b
        (DiamSpec.comparisonWindow W ((a.2 : ℝ) * z.2) (path j))
        (H ^ m * ((2 : ℝ) ^ s * D))
        (fun t => E ((z.2 : ℝ) / y.2 * t) * F ((a.2 : ℝ) / y.2 * t)) := by
    have hE := htransport 0 1 j E hxy.2.2.2.2.2.1
    have hF := htransport 1 2 j F hyz.2.2.2.2.2.1
    have hmax : max 2 ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hmax] at hE hF
    change HasDiameter _ _ _ ((2 : ℝ) ^ s * D)
      (fun t => E ((a.2 : ℝ) * z.2 / ((a.2 : ℝ) * y.2) * t)) at hE
    change HasDiameter _ _ _ ((2 : ℝ) ^ s * D)
      (fun t => F ((a.2 : ℝ) * z.2 / ((y.2 : ℝ) * z.2) * t)) at hF
    rw [hratioE] at hE
    rw [hratioF] at hF
    exact hm N X.toFilteredLieGroup b H hmodel.1
      (fun i j l => Diam.abs_le_of_rationalEntryHeightAtMost (hmodel.2.2.2.2.1 i j l))
      _ _ _ _ hE hF
  have hD0 : 0 ≤ D := by linarith [hxy.2.2.2.2.2.1.2.2.1]
  have hH := hmodel.1
  have hEnlarge : H ^ m * ((2 : ℝ) ^ s * D) ≤ H ^ (m + s + 1) * D := calc
    _ ≤ H ^ m * (H ^ s * D) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hH _) hD0)
        (by positivity)
    _ = H ^ (m + s) * D := by rw [pow_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ _)) hD0
  have hEa := hError 0
  have hEz := hError 2
  change HasDiameter _ _ (DiamSpec.comparisonWindow W ((a.2 : ℝ) * z.2) a) _ _ at hEa
  change HasDiameter _ _ (DiamSpec.comparisonWindow W ((a.2 : ℝ) * z.2) z) _ _ at hEz
  rw [commonWindow W a z ha] at hEa
  rw [mul_comm (a.2 : ℝ) (z.2 : ℝ), commonWindow W z a hz] at hEz
  refine ⟨?_, ?_, diameter_mono hEnlarge hEa, Diam.diameterInv _ _ _ (diameter_mono hEnlarge hEz)⟩
  · intro t
    have h₁ := hxy.2.2.2.1 ((z.2 : ℝ) / y.2 * t)
    have h₂ := hyz.2.2.2.1 ((a.2 : ℝ) / y.2 * t)
    have he₁ : (y.2 : ℝ) * ((z.2 : ℝ) / y.2 * t) = (z.2 : ℝ) * t := by
      field_simp
    have he₂ : (y.2 : ℝ) * ((a.2 : ℝ) / y.2 * t) = (a.2 : ℝ) * t := by
      field_simp
    have he₃ : (a.2 : ℝ) * ((z.2 : ℝ) / y.2 * t) =
        (z.2 : ℝ) * ((a.2 : ℝ) / y.2 * t) := by ring
    simp only [dilate, he₁, he₃] at h₁
    simp only [dilate, he₂] at h₂
    simp only [dilate, h₁, h₂, mul_assoc]
  · have hδ := grid_after_dilation hy a.2 hyz.2.2.2.2.1
    have hγ := grid_after_dilation hy z.2 hxy.2.2.2.2.1
    exact ⟨(Word.adaptedGroup N k X.toFilteredLieGroup).2.1 _ _ hδ.1 hγ.1,
      fun n => Λ.mul_mem (hδ.2 n) (hγ.2 n)⟩

theorem complete : TriangleCompletionSpec.triangleCompletionStatement.{u,v,w} := by
  classical
  intro k d
  obtain ⟨c, hc, hcompose⟩ := composedComparison.{u,v,w} k d
  obtain ⟨Cmerge, _, hmerge⟩ := GridMerge.merge.{u,v} k d
  obtain ⟨M, hM⟩ := exists_nat_ge Cmerge
  let j := (k + 1) * k
  let A := c * j + 1 + j
  refine ⟨A * M + 1, c, by omega, ?_⟩
  intro C hC N X V W Λ b H D T a z S hmodel hD hT hcard hlength hneigh
  let Q := H * D
  let L := H ^ c * D
  let B := L ^ j
  let R := H * max 1 B
  let I := (window W a.1).divide (z.2 : ℝ)
  let J := (window W z.1).divide (a.2 : ℝ)
  let f := dilate (z.2 : ℝ) (W.trajectory a.1)
  let g := dilate (a.2 : ℝ) (W.trajectory z.1)
  have hH := hmodel.1
  have hQ : 2 ≤ Q := by dsimp [Q]; nlinarith
  have hL : 2 ≤ L := by
    exact hD.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith)))
  have hB : 1 ≤ B := one_le_pow₀ (by linarith)
  have hR : R = H * B := by simp [R, max_eq_right hB]
  have hRQ : R ≤ Q ^ A := calc
    R = H ^ (c * j + 1) * D ^ j := by rw [hR]; simp [B, L, mul_pow, pow_add, pow_mul]; ring
    _ ≤ Q ^ (c * j + 1) * Q ^ j := by
      have hHQ : H ≤ Q := le_mul_of_one_le_right (by linarith) (by linarith)
      have hDQ : D ≤ Q := le_mul_of_one_le_left (by linarith) (by linarith)
      gcongr
    _ = Q ^ A := (pow_add ..).symm
  have hbudget : 2 * R ^ M ≤ Q ^ C := calc
    _ ≤ Q * (Q ^ A) ^ M := by gcongr
    _ = Q ^ (A * M + 1) := by rw [pow_succ, pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hC
  have hpow : 0 ≤ R ^ M := by rw [hR]; positivity
  have hmergeCard : R ^ M < (S.card : ℝ) := by linarith
  have hS : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hmergeCard.trans_le' hpow)
  obtain ⟨q₀, hq₀⟩ := hS
  obtain ⟨y₀, ⟨E₀, γ₀, h₀⟩, ⟨F₀, δ₀, h₁⟩⟩ := hneigh q₀ hq₀
  have hz : 0 < (z.2 : ℝ) := by exact_mod_cast h₁.2.1.1.pos
  have hI : 0 < I.length := div_pos W.length_pos hz
  have hmergeLength : R ^ M * T ^ 2 ≤ I.length := by
    change _ ≤ W.length / (z.2 : ℝ)
    apply (le_div_iff₀ hz).2
    calc
      R ^ M * T ^ 2 * (z.2 : ℝ) ≤ R ^ M * T ^ 2 * (2 * T) := by
        gcongr
        exact h₁.2.1.2.2.le
      _ = (2 * R ^ M) * T ^ 3 := by ring
      _ ≤ W.length := (mul_le_mul_of_nonneg_right hbudget (by positivity)).trans hlength
  have hpositions : |(a.2 : ℝ) * position W a.1 - (z.2 : ℝ) * position W z.1| ≤ L * T := by
    calc
      _ ≤ |(a.2 : ℝ) * position W a.1 - (q₀ : ℝ) * position W y₀| +
          |(q₀ : ℝ) * position W y₀ - (z.2 : ℝ) * position W z.1| := abs_sub_le ..
      _ ≤ D * T + D * T := add_le_add h₀.2.2.1 h₁.2.2.1
      _ ≤ L * T := by
        have hK : 2 ≤ H ^ c := by
          have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ H) hc
          exact hH.trans (by simpa only [pow_one] using hpow)
        dsimp [L]
        nlinarith [mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg (by linarith : 0 ≤ D) hT.le)]
  have hdata : ∀ q ∈ S, ∃ U ρ : ℝ → N.G,
      PrimeInBand T q ∧ HasDiameter X.toFilteredLieGroup b I L U ∧
      HasDiameter X.toFilteredLieGroup b J L (fun t => (U t)⁻¹) ∧
      X.OnGrid (q : ℝ) Λ ρ ∧ ∀ t, f t = U t * g t * ρ t := by
    intro q hq
    obtain ⟨y, ⟨E, γ, hxy⟩, ⟨F, δ, hyz⟩⟩ := hneigh q hq
    obtain ⟨hId, hgrid, hleft, hright⟩ :=
      hcompose X W Λ b H D T a (y, q) z E F γ δ hmodel hT hxy hyz
    exact ⟨_, _, hxy.2.1, hleft, hright, hgrid, hId⟩
  choose! U ρ hU using hdata
  obtain ⟨q, hq, hgrid⟩ := hmerge (M : ℝ) hM X Λ b H B T I S f g U ρ
    hmodel (by linarith) hT hI (dilate_adapted _ (W.adapted a.1))
    (dilate_adapted _ (W.adapted z.1))
    (fun q hq => ⟨(hU q hq).1, (hU q hq).2.1.2.2.2.1, errorBound (hU q hq).2.1,
      (hU q hq).2.2.2.1, (hU q hq).2.2.2.2⟩)
    (Or.inl (by rw [Real.rpow_natCast]; exact ⟨hmergeCard, hmergeLength⟩))
  exact ⟨U q, ρ q, h₀.1, h₁.2.1, hpositions, (hU q hq).2.2.2.2, hgrid,
    (hU q hq).2.1, (hU q hq).2.2.1⟩

end LocalUniformity.TriangleCompletion
