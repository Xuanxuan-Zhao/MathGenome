import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpFailures
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Budget
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridMerge

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Budget
namespace LocalUniformity.SpFailures

open SpRelationSpec SpRecordsSpec SpFailuresSpec
open FilteredNilmanifold (dilate)
open scoped BigOperators

universe u v w z j i

noncomputable section

private theorem mem_band {T : ℝ} {p : ℕ} :
    p ∈ bandPrimes T ↔ GridDSpec.PrimeInBand T p := by
  classical
  unfold bandPrimes
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun hp => ⟨(Nat.lt_ceil).2 hp.2.2, hp⟩⟩

private theorem label_band {T : ℝ} (p : Label T) : GridDSpec.PrimeInBand T p :=
  mem_band.mp p.property

private theorem band_pos {T : ℝ} {p : ℕ} (hp : GridDSpec.PrimeInBand T p) :
    0 < (p : ℝ) := by exact_mod_cast hp.1.pos

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k}
  {V : Type w}

private theorem adapted_scale {f : ℝ → N.G} (hf : F.IsAdapted f) (s : ℝ) :
    F.IsAdapted (fun t => f (s * t)) := by
  simpa only [add_zero] using Word.affine N k F s 0 f hf

private theorem grid_scale {Λ : Subgroup N.G} {f : ℝ → N.G}
    (hf : F.OnGrid 1 Λ f) {p a : ℕ} (hp : p ≠ 0) :
    F.OnGrid (p : ℝ) Λ (fun t => f ((a : ℝ) / p * t)) := by
  refine ⟨adapted_scale hf.1 _, fun n => ?_⟩
  convert hf.2 ((a : ℤ) * n) using 2
  push_cast
  field_simp

private theorem grid_mul {Λ : Subgroup N.G} {s : ℝ} {f g : ℝ → N.G}
    (hf : F.OnGrid s Λ f) (hg : F.OnGrid s Λ g) :
    F.OnGrid s Λ (fun t => f t * g t) :=
  ⟨(Word.adaptedGroup N k F).2.1 f g hf.1 hg.1, fun n => Λ.mul_mem (hf.2 n) (hg.2 n)⟩

private theorem grid_inv {Λ : Subgroup N.G} {s : ℝ} {f : ℝ → N.G}
    (hf : F.OnGrid s Λ f) : F.OnGrid s Λ (fun t => (f t)⁻¹) :=
  ⟨(Word.adaptedGroup N k F).2.2 f hf.1, fun n => Λ.inv_mem (hf.2 n)⟩

private theorem scale_bounds {T p q r : ℝ} (hT : 0 < T)
    (hp : T ≤ p ∧ p ≤ 2 * T) (hq : T ≤ q ∧ q ≤ 2 * T) (hr : T ≤ r ∧ r ≤ 2 * T) :
    T / 2 ≤ q * r / p ∧ q * r / p ≤ 4 * T := by
  have pp : 0 < p := hT.trans_le hp.1
  constructor
  · rw [le_div_iff₀ pp]
    nlinarith [mul_le_mul hq.1 hr.1 hT.le (hT.trans_le hq.1).le]
  · rw [div_le_iff₀ pp]
    nlinarith [mul_le_mul hq.2 hr.2 (hT.trans_le hr.1).le (by positivity : 0 ≤ 2 * T)]

/-- A comparison in the common variable has normalized positions separated by
at most the original diameter divided by the scale of either side. -/
private theorem scaled_gap {T D a b s x y : ℝ}
    (hT : 0 < T) (ha : T ≤ a) (hb : T ≤ b) (hs : 0 < s)
    (hsb : T / 2 ≤ b * s)
    (h : |a * x - b * y| ≤ D * T) :
    |x / (b * s) - y / (a * s)| ≤ 2 * D / T := by
  have ha0 := hT.trans_le ha
  have hb0 := hT.trans_le hb
  have hab := mul_pos ha0 hb0
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hT
  have heq : x / (b * s) - y / (a * s) = (a * x - b * y) / (a * (b * s)) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos ha0 (mul_pos hb0 hs))]
  calc
    |a * x - b * y| / (a * (b * s)) ≤ (D * T) / (a * (b * s)) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ ≤ (D * T) / (T * (T / 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul ha hsb (by positivity) ha0.le)
    _ = 2 * D / T := by field_simp

private theorem shifted_error
    {b : Module.Basis (Fin d) ℝ N.Algebra} (W : WindowFamily F V)
    {T D H a s r : ℝ} {x y : V} {e : ℝ → N.G}
    (hT : 0 < T) (hH : 24 ≤ H) (ha : 0 < a)
    (hs : T / 2 ≤ s ∧ s ≤ 4 * T) (hr : T / 2 ≤ r ∧ r ≤ 4 * T)
    (hg : |position W y / r - position W x / s| ≤ 6 * D / T)
    (he : HasDiameter F b ((window W x).divide a) D e) :
    DiamSpec.ErrorConstruction F b H D 1 ((window W y).divide r)
      (fun t => e ((s / a) * t)) := by
  have hp : 0 < s := (by positivity : 0 < T / 2).trans_le hs.1
  have hq : 0 < r := (by positivity : 0 < T / 2).trans_le hr.1
  have hw := W.length_pos
  have hD : 0 ≤ D := by linarith [he.2.2.1]
  have hlen : 0 < ((window W y).divide r).length := div_pos hw hq
  have hsl : |(s / a) * ((window W y).divide r).length / ((window W x).divide a).length| ≤ H := by
    change |(s / a) * (W.length / r) / (W.length / a)| ≤ H
    have heq : (s / a) * (W.length / r) / (W.length / a) = s / r := by field_simp
    rw [heq, abs_of_pos (div_pos hp hq), div_le_iff₀ hq]
    have := mul_le_mul_of_nonneg_left hr.1 (show 0 ≤ H by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hH hT.le]
  have hsh : |(s / a * ((window W y).divide r).v + 0 - ((window W x).divide a).v) /
      ((window W x).divide a).length| ≤ H * D := by
    change |(s / a * (W.left y / r) + 0 - W.left x / a) / (W.length / a)| ≤ H * D
    have heq : (s / a * (W.left y / r) + 0 - W.left x / a) / (W.length / a) =
        s * (position W y / r - position W x / s) := by
      unfold position
      field_simp
      ring
    rw [heq, abs_mul, abs_of_pos hp]
    calc
      s * |position W y / r - position W x / s| ≤ (4 * T) * (6 * D / T) :=
        mul_le_mul hs.2 hg (abs_nonneg _) (by positivity)
      _ = 24 * D := by field_simp; ring
      _ ≤ H * D := mul_le_mul_of_nonneg_right hH hD
  simpa only [add_zero] using
    (DiamSpec.ErrorConstruction.affine (a := s / a) (β := 0)
      (DiamSpec.ErrorConstruction.input he) hlen hsl hsh)

private theorem diameter_increase {b : Module.Basis (Fin d) ℝ N.Algebra}
    {I : ShortInterval} {D D' : ℝ} {e : ℝ → N.G} (h : D ≤ D')
    (he : HasDiameter F b I D e) : HasDiameter F b I D' e := by
  obtain ⟨hb, hi, hD, had, c, hc, hcoef⟩ := he
  refine ⟨hb, hi, hD.trans h, had, c, hc, fun i j hij m => ⟨?_, (hcoef i j hij m).2⟩⟩
  exact fun hm => ((hcoef i j hij m).1 hm).trans (pow_le_pow_left₀ (by linarith) h _)

open private weight_exists weight_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam
private theorem diameter_errorBound {b : Module.Basis (Fin d) ℝ N.Algebra}
    {I : ShortInterval} {D : ℝ} {e : ℝ → N.G} (he : HasDiameter F b I D e) :
    GridMergeSpec.ErrorBound k b I (D ^ ((k + 1) * k)) e := by

  obtain ⟨_, hI, hD, _, c, hc, hcoef⟩ := he
  refine ⟨c, ?_, ?_⟩
  · intro m i
    obtain ⟨j, hj⟩ := weight_exists (F := F) (b := b) i
    by_cases h : (m : ℕ) ≤ j
    · exact ((hcoef i j hj m).1 h).trans (pow_le_pow_right₀ (by linarith)
        ((Nat.sub_le ..).trans (Nat.mul_le_mul_left _ (weight_le hj))))
    · rw [(hcoef i j hj m).2 (lt_of_not_ge h), abs_zero]
      positivity
  · intro t
    rw [hc]
    have hh : (I.v + I.length * t - I.v) / I.length = t := by
      field_simp
      ring
    rw [hh]


private theorem abs_sub_chain {x y z a b : ℝ}
    (h : |x - y| ≤ a) (h' : |y - z| ≤ b) : |x - z| ≤ a + b := by
  calc
    |x - z| = |(x - y) + (y - z)| := by congr 1; ring
    _ ≤ |x - y| + |y - z| := abs_add_le .. 
    _ ≤ a + b := add_le_add h h'

private theorem three_sides :
    ∃ a : ℕ, 24 ≤ (2 : ℝ) ^ a ∧
      ∀ {N : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold N k} {V : Type w} (W : WindowFamily X.toFilteredLieGroup V)
        (b : Module.Basis (Fin d) ℝ N.Algebra) (Λ : Subgroup N.G)
        (T H D : ℝ), 0 < T → GridDSpec.ControlledModel X Λ b H →
        ∀ (u u' y y' : V) (p q l r : ℕ),
        Related W b Λ T D (u, p) (y, q) →
        Related W b Λ T D (u', p) (y', q) →
        Related W b Λ T D (u, l) (u', r) →
        ∃ e γ : ℝ → N.G,
          |(l : ℝ) * position W y - (r : ℝ) * position W y'| ≤ H ^ a * D * T ∧
          (∀ t, dilate (r : ℝ) (W.trajectory y) t =
            e t * dilate (l : ℝ) (W.trajectory y') t * γ t) ∧
          X.OnGrid (p : ℝ) Λ γ ∧
          HasDiameter X.toFilteredLieGroup b ((window W y).divide (r : ℝ)) (H ^ a * D) e ∧
          HasDiameter X.toFilteredLieGroup b ((window W y').divide (l : ℝ)) (H ^ a * D)
            (fun t => (e t)⁻¹) := by
  obtain ⟨c, hc⟩ := Diam.fixedOperations.{u,v} (k := k) (d := d)
  let a := 36 * c + 5
  have ha : 24 ≤ (2 : ℝ) ^ a :=
    (by norm_num : (24 : ℝ) ≤ 2 ^ (5 : ℕ)).trans
      (pow_le_pow_right₀ (by norm_num) (by dsimp [a]; omega))
  refine ⟨a, ha, ?_⟩
  intro N X V W b Λ T H D hT hM u u' y y' p q l r h₁ h₂ h₃
  obtain ⟨e₁, γ₁, hp, hq, hpos₁, heq₁, hγ₁, he₁, _⟩ := h₁
  obtain ⟨e₂, γ₂, _, _, hpos₂, heq₂, hγ₂, he₂, _⟩ := h₂
  obtain ⟨e₃, γ₃, hl, hr, hpos₃, heq₃, hγ₃, he₃, _⟩ := h₃
  change |(p : ℝ) * position W u - (q : ℝ) * position W y| ≤ D * T at hpos₁
  change |(p : ℝ) * position W u' - (q : ℝ) * position W y'| ≤ D * T at hpos₂
  change |(l : ℝ) * position W u - (r : ℝ) * position W u'| ≤ D * T at hpos₃
  have p0 := band_pos hp
  have q0 := band_pos hq
  have l0 := band_pos hl
  have r0 := band_pos hr
  let s₁ : ℝ := (q : ℝ) * r / p
  let s₂ : ℝ := (q : ℝ) * l / p
  have hs₁ := scale_bounds hT ⟨hp.2.1, hp.2.2.le⟩ ⟨hq.2.1, hq.2.2.le⟩ ⟨hr.2.1, hr.2.2.le⟩
  have hs₂ := scale_bounds hT ⟨hp.2.1, hp.2.2.le⟩ ⟨hq.2.1, hq.2.2.le⟩ ⟨hl.2.1, hl.2.2.le⟩
  have hl' : T / 2 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 4 * T := ⟨by linarith [hl.2.1], by linarith [hl.2.2]⟩
  have hr' : T / 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 4 * T := ⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩
  have hg₁ : |position W u / s₁ - position W y / (r : ℝ)| ≤ 2 * D / T := by
    have hh := scaled_gap hT hp.2.1 hq.2.1 (div_pos r0 p0)
      (show T / 2 ≤ (q : ℝ) * ((r : ℝ) / p) by simpa only [mul_div_assoc] using hs₁.1) hpos₁
    rwa [← mul_div_assoc, show (p : ℝ) * ((r : ℝ) / p) = r by field_simp] at hh
  have hg₂ : |position W u' / s₂ - position W y' / (l : ℝ)| ≤ 2 * D / T := by
    have hh := scaled_gap hT hp.2.1 hq.2.1 (div_pos l0 p0)
      (show T / 2 ≤ (q : ℝ) * ((l : ℝ) / p) by simpa only [mul_div_assoc] using hs₂.1) hpos₂
    rwa [← mul_div_assoc, show (p : ℝ) * ((l : ℝ) / p) = l by field_simp] at hh
  have hg₃ : |position W u / s₁ - position W u' / s₂| ≤ 2 * D / T := by
    have hh := scaled_gap hT hl.2.1 hr.2.1 (div_pos q0 p0)
      (show T / 2 ≤ (r : ℝ) * ((q : ℝ) / p) by
        rw [← mul_div_assoc, mul_comm (r : ℝ)]; exact hs₁.1) hpos₃
    rwa [← mul_div_assoc, ← mul_div_assoc, mul_comm (r : ℝ), mul_comm (l : ℝ)] at hh
  have hD : 2 ≤ D := he₁.2.2.1
  have hD0 : 0 ≤ D := by linarith
  have hDT : 0 ≤ D * T⁻¹ := mul_nonneg hD0 (inv_nonneg.mpr hT.le)
  have hg₁' : |position W y' / (l : ℝ) - position W u / s₁| ≤ 6 * D / T := by
    rw [abs_sub_comm] at hg₂ hg₃
    exact (abs_sub_chain hg₂ hg₃).trans (by simp only [div_eq_mul_inv, mul_assoc]; linarith only [hDT])
  have hg₂' : |position W y / (r : ℝ) - position W u' / s₂| ≤ 6 * D / T := by
    rw [abs_sub_comm] at hg₁
    exact (abs_sub_chain hg₁ hg₃).trans (by simp only [div_eq_mul_inv, mul_assoc]; linarith only [hDT])
  have hw : |position W y / (r : ℝ) - position W y' / (l : ℝ)| ≤ 6 * D / T := by
    rw [abs_sub_comm] at hg₁
    exact (abs_sub_chain (abs_sub_chain hg₁ hg₃) hg₂).trans (by ring_nf; rfl)
  let E₁ : ℝ → N.G := fun t => (e₁ ((r : ℝ) / p * t))⁻¹
  let E₂ : ℝ → N.G := fun t => e₂ ((l : ℝ) / p * t)
  let E₃ : ℝ → N.G := fun t => e₃ ((q : ℝ) / p * t)
  let e : ℝ → N.G := fun t => (E₁ t * E₃ t) * E₂ t
  let γ : ℝ → N.G := fun t => (γ₂ ((l : ℝ) / p * t) * γ₃ ((q : ℝ) / p * t)) * (γ₁ ((r : ℝ) / p * t))⁻¹
  have hH : 2 ≤ H := hM.1
  have hA : 24 ≤ 32 * H := by linarith
  have hK : 24 ≤ H ^ a := ha.trans (pow_le_pow_left₀ (by norm_num) hH a)
  have diam (v : V) (s : ℝ) (hs : T / 2 ≤ s ∧ s ≤ 4 * T)
      (h₁ : |position W v / s - position W u / s₁| ≤ 6 * D / T)
      (h₂ : |position W v / s - position W u' / s₂| ≤ 6 * D / T) :
      HasDiameter X.toFilteredLieGroup b ((window W v).divide s) (H ^ a * D) e := by
    have hfirst := shifted_error W hT hA q0 hs₁ hs h₁ (Diam.diameterInv _ _ _ he₁)
    have hmiddle := shifted_error W hT hA r0 hs₁ hs h₁ he₃
    have hlast := shifted_error W hT hA q0 hs₂ hs h₂ he₂
    have eq₁ : s₁ / (q : ℝ) = (r : ℝ) / p := by dsimp [s₁]; field_simp
    have eq₃ : s₁ / (r : ℝ) = (q : ℝ) / p := by dsimp [s₁]; field_simp
    have eq₂ : s₂ / (q : ℝ) = (l : ℝ) / p := by dsimp [s₂]; field_simp
    rw [eq₁] at hfirst
    rw [eq₃] at hmiddle
    rw [eq₂] at hlast
    have h := hc N X.toFilteredLieGroup b (32 * H) D (by linarith)
      (fun i j l => (Diam.abs_le_of_rationalEntryHeightAtMost (hM.2.2.2.2.1 i j l)).trans
        (by linarith)) 5 _ _
      (.mul (.mul hfirst hmiddle) hlast)
    apply diameter_increase _ h
    apply mul_le_mul_of_nonneg_right _ hD0
    have h32 : (32 : ℝ) ≤ H ^ 5 := (by norm_num : (32 : ℝ) ≤ 2 ^ (5 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) hH 5)
    have hbase : 32 * H ≤ H ^ 6 := by
      simpa only [pow_succ] using mul_le_mul_of_nonneg_right h32 (by linarith : 0 ≤ H)
    refine (pow_le_pow_left₀ (by positivity) hbase _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by dsimp [a]; omega)
  refine ⟨e, γ, ?_, ?_, ?_, diam y r hr' ?_ hg₂', Diam.diameterInv _ _ _ (diam y' l hl' hg₁' ?_)⟩
  · have hh : (l : ℝ) * position W y - (r : ℝ) * position W y' =
        ((l : ℝ) * r) * (position W y / (r : ℝ) - position W y' / (l : ℝ)) := by field_simp
    rw [hh, abs_mul, abs_of_pos (mul_pos l0 r0)]
    calc
      _ ≤ (2 * T * (2 * T)) * (6 * D / T) :=
        mul_le_mul (mul_le_mul hl.2.2.le hr.2.2.le r0.le (by positivity)) hw
          (abs_nonneg _) (by positivity)
      _ = 24 * D * T := by field_simp; ring
      _ ≤ H ^ a * D * T := by gcongr
  · intro t
    have h₁ := heq₁ ((r : ℝ) / p * t)
    have h₂ := heq₂ ((l : ℝ) / p * t)
    have h₃ := heq₃ ((q : ℝ) / p * t)
    simp only [dilate] at h₁ h₂ h₃ ⊢
    rw [show (p : ℝ) * ((r : ℝ) / p * t) = (r : ℝ) * t by field_simp] at h₁
    rw [show (p : ℝ) * ((l : ℝ) / p * t) = (l : ℝ) * t by field_simp] at h₂
    rw [show (r : ℝ) * ((q : ℝ) / p * t) = (q : ℝ) * ((r : ℝ) / p * t) by ring,
      show (l : ℝ) * ((q : ℝ) / p * t) = (q : ℝ) * ((l : ℝ) / p * t) by ring] at h₃
    have hh : W.trajectory y ((r : ℝ) * t) =
        (e₁ ((r : ℝ) / p * t))⁻¹ * W.trajectory u ((q : ℝ) * ((r : ℝ) / p * t)) *
          (γ₁ ((r : ℝ) / p * t))⁻¹ := by rw [h₁]; group
    rw [hh, h₃, h₂]
    dsimp [e, γ, E₁, E₂, E₃]
    group
  · exact grid_mul (grid_mul (grid_scale hγ₂ hp.1.ne_zero) (grid_scale hγ₃ hp.1.ne_zero))
      (grid_inv (grid_scale hγ₁ hp.1.ne_zero))
  · rw [abs_sub_comm]
    exact hg₁.trans (by simp only [div_eq_mul_inv, mul_assoc]; linarith only [hDT])
  · rw [abs_sub_comm]
    exact hg₂.trans (by simp only [div_eq_mul_inv, mul_assoc]; linarith only [hDT])


private theorem merge_for_targets
    {X : FilteredNilmanifold N k} (W : WindowFamily X.toFilteredLieGroup V)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (Λ : Subgroup N.G)
    {T H D K R : ℝ} (hT : 0 < T)
    (hM : GridDSpec.ControlledModel X Λ b H) {y y' : V} {l r : ℕ}
    (hl : GridDSpec.PrimeInBand T l) (hr : GridDSpec.PrimeInBand T r)
    (S : Finset ℕ)
    (hSides : ∀ p ∈ S, GridDSpec.PrimeInBand T p ∧
      ∃ e γ : ℝ → N.G,
        |(l : ℝ) * position W y - (r : ℝ) * position W y'| ≤ K * D * T ∧
        (∀ t, dilate (r : ℝ) (W.trajectory y) t =
          e t * dilate (l : ℝ) (W.trajectory y') t * γ t) ∧
        X.OnGrid (p : ℝ) Λ γ ∧
        HasDiameter X.toFilteredLieGroup b ((window W y).divide (r : ℝ)) (K * D) e ∧
        HasDiameter X.toFilteredLieGroup b ((window W y').divide (l : ℝ)) (K * D)
          (fun t => (e t)⁻¹))
    {C₀ C : ℝ} (hC : C₀ ≤ C)
    (merge : ∀ C : ℝ, C₀ ≤ C →
      ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      (Λ : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra)
      (H B T : ℝ) (I : ShortInterval) (S : Finset ℕ)
      (f g : ℝ → N.G) (E γ : ℕ → ℝ → N.G),
      GridDSpec.ControlledModel X Λ b H → 0 ≤ B → 0 < T → 0 < I.length →
      X.IsAdapted f → X.IsAdapted g →
      (∀ s ∈ S, GridDSpec.PrimeInBand T s ∧ X.IsAdapted (E s) ∧
        GridMergeSpec.ErrorBound k b I B (E s) ∧ X.OnGrid (s : ℝ) Λ (γ s) ∧
        ∀ t, f t = E s t * g t * γ s t) →
      let R := H * max 1 B
      ((R ^ C < (S.card : ℝ) ∧ R ^ C * T ^ 2 ≤ I.length) ∨
        (B = 0 ∧ 2 ≤ S.card)) →
      ∃ s ∈ S, X.OnGrid 1 Λ (γ s))
    (hBound : (H * max 1 ((K * D) ^ ((k + 1) * k))) ^ C ≤ R)
    (hLength : 2 * R * T ^ 3 ≤ W.length)
    (hKD : 2 ≤ K * D) (hFail : ¬ Related W b Λ T (K * D) (y, l) (y', r)) :
    (S.card : ℝ) ≤ R := by
  classical
  by_contra! hCount
  have hH : 0 ≤ H := by linarith [hM.1]
  let I := (window W y).divide (r : ℝ)
  let P (p : ℕ) (e γ : ℝ → N.G) :=
    |(l : ℝ) * position W y - (r : ℝ) * position W y'| ≤ K * D * T ∧
    (∀ t, dilate (r : ℝ) (W.trajectory y) t =
      e t * dilate (l : ℝ) (W.trajectory y') t * γ t) ∧
    X.OnGrid (p : ℝ) Λ γ ∧ HasDiameter X.toFilteredLieGroup b I (K * D) e ∧
    HasDiameter X.toFilteredLieGroup b ((window W y').divide (l : ℝ)) (K * D)
      (fun t => (e t)⁻¹)
  have hExist (p : ℕ) : ∃ e γ : ℝ → N.G, p ∈ S → P p e γ := by
    by_cases hp : p ∈ S
    · obtain ⟨e, γ, h⟩ := (hSides p hp).2
      exact ⟨e, γ, fun _ => h⟩
    · exact ⟨fun _ => 1, fun _ => 1, fun h => (hp h).elim⟩
  choose e γ h using hExist
  have hLen : R * T ^ 2 ≤ I.length := by
    change R * T ^ 2 ≤ W.length / (r : ℝ)
    rw [le_div_iff₀ (band_pos hr)]
    calc
      R * T ^ 2 * (r : ℝ) ≤ 2 * R * T ^ 3 := by
        have hR : 0 ≤ R := (by positivity : 0 ≤ (H * max 1 ((K * D) ^ ((k + 1) * k))) ^ C).trans hBound
        calc
          _ ≤ R * T ^ 2 * (2 * T) := mul_le_mul_of_nonneg_left hr.2.2.le (by positivity)
          _ = _ := by ring
      _ ≤ W.length := hLength
  obtain ⟨s, hs, hsOnGrid⟩ := merge C hC X Λ b H ((K * D) ^ ((k + 1) * k)) T I S
    (dilate (r : ℝ) (W.trajectory y)) (dilate (l : ℝ) (W.trajectory y')) e γ
    hM (by positivity) hT (div_pos W.length_pos (band_pos hr))
    (adapted_scale (W.adapted y) _) (adapted_scale (W.adapted y') _)
    (fun p hp => ⟨(hSides p hp).1, (h p hp).2.2.2.1.2.2.2.1,
      diameter_errorBound (h p hp).2.2.2.1, (h p hp).2.2.1, (h p hp).2.1⟩)
    (.inl ⟨hBound.trans_lt hCount, (mul_le_mul_of_nonneg_right hBound (sq_nonneg T)).trans hLen⟩)
  obtain ⟨hPos, hEq, _, he, he'⟩ := h s hs
  exact hFail ⟨e s, γ s, hl, hr, hPos, hEq, hsOnGrid, he, he'⟩


private noncomputable def fiber {α β : Type*} (s : Finset α) (f : α → β) (b : β) :
    Finset α := by classical exact s.filter (fun a => f a = b)

private theorem mem_fiber {α β : Type*} {s : Finset α} {f : α → β} {b : β} {a : α} :
    a ∈ fiber s f b ↔ a ∈ s ∧ f a = b := by
  classical
  exact Finset.mem_filter

private theorem card_by_fibers {α β : Type*} (s : Finset α) (f : α → β) (t : Finset β)
    {R : ℝ} (hm : ∀ a ∈ s, f a ∈ t)
    (hf : ∀ b ∈ t, ((fiber s f b).card : ℝ) ≤ R) :
    (s.card : ℝ) ≤ t.card * R := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := s) (t := t) hm
  change s.card = ∑ b ∈ t, (fiber s f b).card at h
  rw [h, Nat.cast_sum]
  calc
    _ ≤ ∑ _b ∈ t, R := Finset.sum_le_sum hf
    _ = _ := by simp

private noncomputable def near [Fintype V] (W : WindowFamily F V) (T D : ℝ)
    (p q : ℕ) (y : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x =>
    |(p : ℝ) * position W x - (q : ℝ) * position W y| ≤ D * T)

private theorem mem_near [Fintype V] {W : WindowFamily F V} {T D : ℝ}
    {p q : ℕ} {x y : V} :
    x ∈ near W T D p q y ↔
      |(p : ℝ) * position W x - (q : ℝ) * position W y| ≤ D * T := by
  classical
  simp [near]

private theorem card_near [Fintype V] (W : WindowFamily F V) (T D : ℝ)
    {p : ℕ} (q : ℕ) (y : V) (hT : 0 < T) (hD : 2 ≤ D) (hp : T ≤ (p : ℝ)) :
    ((near W T D p q y).card : ℝ) ≤ 3 * D := by
  classical
  let c := (q : ℝ) * position W y / (p : ℝ)
  have hp0 := hT.trans_le hp
  have hD0 : 0 ≤ D := by linarith
  have hnear (x : V) (hx : x ∈ near W T D p q y) :
      c - D ≤ position W x ∧ position W x ≤ c + D := by
    have h := mem_near.mp hx
    have hmul := mul_le_mul_of_nonneg_left hp hD0
    have hh : |position W x - c| ≤ D := by
      apply (le_of_mul_le_mul_left ?_ hp0)
      rw [← abs_of_pos hp0, ← abs_mul, abs_of_pos hp0]
      have hEq : (p : ℝ) * (position W x - c) =
          (p : ℝ) * position W x - (q : ℝ) * position W y := by
        dsimp [c]
        field_simp
      rw [hEq]
      exact h.trans (by simpa [mul_comm] using hmul)
    rcases abs_le.mp hh with ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩
  let f := fun x : V => ⌊position W x⌋
  have hb := Finset.card_le_card_of_injOn f
    (s := near W T D p q y) (t := Finset.Icc ⌊c - D⌋ ⌊c + D⌋)
    (fun x hx => Finset.mem_Icc.mpr ⟨Int.floor_mono (hnear x hx).1, Int.floor_mono (hnear x hx).2⟩)
    (by
      intro x hx z hz h
      by_contra hn
      have hSep := W.separated x z hn
      change 1 ≤ |position W x - position W z| at hSep
      change ⌊position W x⌋ = ⌊position W z⌋ at h
      have h1 := Int.floor_le (position W x)
      have h2 := Int.lt_floor_add_one (position W x)
      have h3 := Int.floor_le (position W z)
      have h4 := Int.lt_floor_add_one (position W z)
      rw [h] at h1 h2
      exact (not_lt_of_ge hSep) (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩))
  rw [Int.card_Icc] at hb
  have hfloor : ⌊c - D⌋ ≤ ⌊c + D⌋ := Int.floor_mono (by linarith)
  have hz : 0 ≤ ⌊c + D⌋ + 1 - ⌊c - D⌋ := by omega
  have hh : ((near W T D p q y).card : ℝ) ≤ ((⌊c + D⌋ + 1 - ⌊c - D⌋ : ℤ) : ℝ) := by
    exact_mod_cast (Int.le_toNat hz).mp hb
  push_cast at hh
  linarith [Int.floor_le (c + D), Int.lt_floor_add_one (c - D)]

private theorem related_position {W : WindowFamily F V} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {Λ : Subgroup N.G} {T D : ℝ} {x y : V} {p q : ℕ}
    (h : Related W b Λ T D (x, p) (y, q)) :
    |(p : ℝ) * position W x - (q : ℝ) * position W y| ≤ D * T := by
  obtain ⟨_, _, _, _, hp, _⟩ := h
  exact hp


variable {X : FilteredNilmanifold N k} {E : Type z} [Fintype V] [Fintype E]
  {C : PositionBounds}

private def candidatePrimes (G : ComparisonGraph X d V E C) (D K : ℝ)
    (y y' : V) (l r : Label G.T) : Finset ℕ := by
  classical
  exact (bandPrimes G.T).filter fun p =>
    ¬ compare G (K * D) y y' l r ∧
    ∃ (q : ℕ) (u u' : V),
      compare G D u y p q ∧ compare G D u' y' p q ∧ compare G D u u' l r

private theorem witness_count (G : ComparisonGraph X d V E C) {D K R : ℝ}
    (hD : 2 ≤ D) (hKD : 2 ≤ K * D)
    (hPrimes : ∀ y y' l r, ((candidatePrimes G D K y y' l r).card : ℝ) ≤ R)
    (hTarget : ∀ {u u' y y' : V} {p q l r : ℕ},
      compare G D u y p q → compare G D u' y' p q → compare G D u u' l r →
      |(l : ℝ) * position G.windows y - (r : ℝ) * position G.windows y'| ≤ K * D * G.T)
    (ell : Label G.T) (L : Finset (Label G.T))
    {α : Type*} (s : Finset α)
    (e : α → E) (u u' y y' : α → V) (l r : α → Label G.T)
    (hinj : Function.Injective (fun a => (e a, u a, u' a, y a, y' a, l a, r a)))
    (h : ∀ a ∈ s, l a ∈ L ∧
      compare G D (G.incidence.src (e a)) (u a) ell (l a) ∧
      compare G D (u a) (u' a) (l a) (r a) ∧
      compare G D (u a) (y a) (G.incidence.p (e a)) (G.incidence.q (e a)) ∧
      compare G D (u' a) (y' a) (G.incidence.p (e a)) (G.incidence.q (e a)) ∧
      ¬ compare G (K * D) (y a) (y' a) (l a) (r a)) :
    (s.card : ℝ) ≤ (Fintype.card V : ℝ) * L.card * primeCount G.T ^ (2 : ℕ) *
      (3 * (K * D)) * R * (3 * D) ^ (3 : ℕ) * G.J₀ := by
  classical
  let p := G.incidence.p ∘ e
  let q := G.incidence.q ∘ e
  let v := G.incidence.src ∘ e
  let near' := near G.windows G.T D
  let m : ℝ := primeCount G.T
  let n : ℝ := Fintype.card V
  let J₀ : ℝ := G.J₀
  let A := 3 * D
  let B := 3 * (K * D)
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hp (a : α) : GridDSpec.PrimeInBand G.T (p a) := (G.comparison (e a)).1
  have hq (a : α) : GridDSpec.PrimeInBand G.T (q a) := (G.comparison (e a)).2.1
  have hcardL : (Fintype.card (Label G.T) : ℝ) = m := by simp [Label, m, primeCount]
  have hbound : (s.card : ℝ) ≤ n * (L.card * (m * (B * (R * (m * (A * (A * (A * J₀)))))))) := by
    apply card_by_fibers s y Finset.univ (fun _ _ => Finset.mem_univ _)
    intro Y _
    apply card_by_fibers _ l L
    · intro x hx
      exact (h x (mem_fiber.mp hx).1).1
    intro L₁ _
    have hb := card_by_fibers (fiber (fiber s y Y) l L₁) r Finset.univ
      (fun _ _ => Finset.mem_univ _)
      (R := B * (R * (m * (A * (A * (A * J₀))))))
    rw [Finset.card_univ, hcardL] at hb
    apply hb
    intro L₂ _
    refine le_trans (card_by_fibers _ y' (near G.windows G.T (K * D) L₂ L₁ Y)
      (R := R * (m * (A * (A * (A * J₀))))) ?_ ?_) ?_
    · intro x hx
      simp only [mem_fiber, and_assoc] at hx
      rcases hx with ⟨hx, rfl, rfl, rfl⟩
      obtain ⟨_, _, h₃, h₁, h₂, _⟩ := h x hx
      exact mem_near.mpr (by rw [abs_sub_comm]; exact hTarget h₁ h₂ h₃)
    · intro Y' _
      refine le_trans (card_by_fibers _ p (candidatePrimes G D K Y Y' L₁ L₂)
        (R := m * (A * (A * (A * J₀)))) ?_ ?_) ?_
      · intro x hx
        simp only [mem_fiber, and_assoc] at hx
        rcases hx with ⟨hx, rfl, rfl, rfl, rfl⟩
        obtain ⟨_, _, h₃, h₁, h₂, hF⟩ := h x hx
        exact Finset.mem_filter.mpr ⟨mem_band.mpr (hp x), hF, q x, u x, u' x, h₁, h₂, h₃⟩
      · intro P hP
        have hP' := mem_band.mp (Finset.mem_filter.mp hP).1
        apply card_by_fibers _ q (bandPrimes G.T) (R := A * (A * (A * J₀)))
          (fun x _ => mem_band.mpr (hq x))
        intro Q _
        refine le_trans (card_by_fibers _ u (near' P Q Y) (R := A * (A * J₀)) ?_ ?_) ?_
        · intro x hx
          simp only [mem_fiber, and_assoc] at hx
          rcases hx with ⟨hx, rfl, rfl, rfl, _, rfl, rfl⟩
          exact mem_near.mpr (related_position (h x hx).2.2.2.1)
        · intro U _
          refine le_trans (card_by_fibers _ u' (near' P Q Y') (R := A * J₀) ?_ ?_) ?_
          · intro x hx
            simp only [mem_fiber, and_assoc] at hx
            rcases hx with ⟨hx, _, rfl, rfl, rfl, rfl, rfl, _⟩
            exact mem_near.mpr (related_position (h x hx).2.2.2.2.1)
          · intro U' _
            refine le_trans (card_by_fibers _ v (near' ell L₁ U) (R := J₀) ?_ ?_) ?_
            · intro x hx
              simp only [mem_fiber, and_assoc] at hx
              rcases hx with ⟨hx, _, rfl, _, _, _, _, rfl, _⟩
              exact mem_near.mpr (related_position (h x hx).2.1)
            · intro V₀ _
              apply Nat.cast_le.mpr
              refine le_trans (Finset.card_le_card_of_injOn e
                (t := Finset.univ.filter fun e₀ =>
                  G.incidence.src e₀ = V₀ ∧ G.incidence.p e₀ = P ∧ G.incidence.q e₀ = Q)
                ?_ ?_) (G.multiplicity_le V₀ P Q)
              · intro x hx
                simp only [Finset.mem_coe, mem_fiber, and_assoc] at hx
                rcases hx with ⟨_, _, _, _, _, hp, hq, _, _, hv⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hp, hq⟩
              · intro x hx x' hx' he
                simp only [Finset.mem_coe, mem_fiber, and_assoc] at hx hx'
                rcases hx with ⟨_, hy, hl, hr, hyy, _, _, hu, huu, _⟩
                rcases hx' with ⟨_, hy', hl', hr', hyy', _, _, hu', huu', _⟩
                apply hinj
                simp [he, hy, hl, hr, hy', hl', hr', hyy, hyy', hu, huu, hu', huu']
            · exact mul_le_mul_of_nonneg_right
                (card_near _ _ _ _ _ G.T_pos hD (label_band ell).2.1) (by dsimp [J₀]; positivity)
          · exact mul_le_mul_of_nonneg_right (card_near _ _ _ _ _ G.T_pos hD hP'.2.1)
              (mul_nonneg hA (by dsimp [J₀]; positivity))
        · exact mul_le_mul_of_nonneg_right (card_near _ _ _ _ _ G.T_pos hD hP'.2.1)
            (mul_nonneg hA (mul_nonneg hA (by dsimp [J₀]; positivity)))
      · exact mul_le_mul_of_nonneg_right (hPrimes Y Y' L₁ L₂)
          (by dsimp [m, J₀]; positivity)
    · refine mul_le_mul_of_nonneg_right
        (card_near _ _ _ _ _ G.T_pos hKD (label_band L₂).2.1) ?_
      have hR := (Nat.cast_nonneg _).trans (hPrimes Y Y L₁ L₂)
      dsimp [m, J₀]
      positivity
  exact hbound.trans_eq (by dsimp [n, A, B, J₀, m]; ring)


private noncomputable def above (f : E → ℝ) (t : ℝ) : Finset E := by
  classical exact Finset.univ.filter fun e => t < f e

private theorem card_above (f : E → ℝ) {m L a b : ℝ}
    (hm : 0 < m) (hf : ∀ e, 0 ≤ f e) (hab : a = b + 3 / 2)
    (hsum : ∑ e : E, f e ≤ L * m ^ a) :
    ((above f (m ^ b)).card : ℝ) ≤ L * m ^ (3 / 2 : ℝ) := by
  classical
  have h : ((above f (m ^ b)).card : ℝ) * m ^ b ≤ ∑ e : E, f e := by
    calc
      _ = ∑ _e ∈ above f (m ^ b), m ^ b := by simp
      _ ≤ ∑ e ∈ above f (m ^ b), f e :=
        Finset.sum_le_sum (fun e he => (Finset.mem_filter.mp he).2.le)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hf e)
  apply le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hm b)
  convert h.trans hsum using 1
  rw [hab, Real.rpow_add hm]
  ring

private theorem discard_bound (G : ComparisonGraph X d V E C) {K L : ℝ}
    (ell : Label G.T) {J : Type j} (S : Finset J) (D : J → ℝ)
    (h : ∀ j ∈ S,
      (∑ e : E, ((firstFailures G (D j) K ell e).card : ℝ)) ≤ L * (primeCount G.T : ℝ) ^ 2 ∧
      (∑ e : E, ((secondFailures G (D j) K ell e).card : ℝ)) ≤ L * (primeCount G.T : ℝ) ^ 3) :
    ((discarded G S D K ell).card : ℝ) ≤ 2 * S.card * L * (primeCount G.T : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  let m : ℝ := primeCount G.T
  let A (j : J) := above (fun e => ((firstFailures G (D j) K ell e).card : ℝ)) (m ^ (1 / 2 : ℝ))
  let B (j : J) := above (fun e => ((secondFailures G (D j) K ell e).card : ℝ)) (m ^ (3 / 2 : ℝ))
  have hm : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ell.val, ell.property⟩)
  have hEq : discarded G S D K ell = S.biUnion (fun j => A j ∪ B j) := by
    ext e
    simp [discarded, A, B, above, m]
  have hUnion (j : J) (hj : j ∈ S) : ((A j ∪ B j).card : ℝ) ≤ 2 * L * m ^ (3 / 2 : ℝ) := by
    have hA : ((A j).card : ℝ) ≤ L * m ^ (3 / 2 : ℝ) :=
      card_above _ hm (fun _ => Nat.cast_nonneg _) (a := 2) (by norm_num)
        (by simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using (h j hj).1)
    have hB : ((B j).card : ℝ) ≤ L * m ^ (3 / 2 : ℝ) :=
      card_above _ hm (fun _ => Nat.cast_nonneg _) (a := 3) (by norm_num)
        (by simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using (h j hj).2)
    have hu : ((A j ∪ B j).card : ℝ) ≤ (A j).card + (B j).card := by
      exact_mod_cast Finset.card_union_le (A j) (B j)
    linarith only [hu, hA, hB]
  rw [hEq]
  calc
    _ ≤ ∑ j ∈ S, ((A j ∪ B j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s := S) (t := fun j => A j ∪ B j)
    _ ≤ ∑ _j ∈ S, 2 * L * m ^ (3 / 2 : ℝ) := Finset.sum_le_sum hUnion
    _ = _ := by simp; ring


private theorem record_related (G : ComparisonGraph X d V E C) {D : ℝ}
    (hD : G.diameter ≤ D) (e : E) :
    compare G D (G.incidence.src e) (G.incidence.dst e) (G.incidence.p e) (G.incidence.q e) :=
  Diam.relatedMono G.windows G.basis G.lattice G.T G.diameter D _ _ hD
    ⟨G.error e, G.rightFactor e, G.comparison e⟩

private theorem counts_at (G : ComparisonGraph X d V E C) {D K R : ℝ}
    (hD : G.diameter ≤ D) (hKD : 2 ≤ K * D)
    (hBasis : ChartSpec.RespectsFiltration G.basis X.toFilteredLieGroup)
    (hPrimes : ∀ y y' l r, ((candidatePrimes G D K y y' l r).card : ℝ) ≤ R)
    (hTarget : ∀ {u u' y y' : V} {p q l r : ℕ},
      compare G D u y p q → compare G D u' y' p q → compare G D u u' l r →
      |(l : ℝ) * position G.windows y - (r : ℝ) * position G.windows y'| ≤ K * D * G.T)
    (ell : Label G.T) :
    let n : ℝ := Fintype.card V
    let m : ℝ := primeCount G.T
    let loss := 3 * (K * D) * R * (3 * D) ^ (3 : ℕ) * (G.J₀ : ℝ)
    (∑ e : E, ((firstFailures G D K ell e).card : ℝ)) ≤ loss * n * m ^ 2 ∧
    (∑ e : E, ((secondFailures G D K ell e).card : ℝ)) ≤ loss * n * m ^ 3 := by
  classical
  dsimp only
  constructor
  · let s := (Finset.univ : Finset E).sigma (firstFailures G D K ell)
    have hs := witness_count G (G.diameter_ge.trans hD) hKD hPrimes @hTarget ell {ell} s
      (fun x => x.1) (fun x => G.incidence.src x.1) (fun x => x.2.1)
      (fun x => G.incidence.dst x.1) (fun x => x.2.2.1) (fun _ => ell) (fun x => x.2.2.2)
      (by
        rintro ⟨e, u, y, r⟩ ⟨e', u', y', r'⟩ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, _, rfl, _, rfl, _, rfl⟩
        rfl)
      (by
        rintro ⟨e, v', w', r⟩ ha
        obtain ⟨_, hf⟩ := Finset.mem_sigma.mp ha
        have hf' := (Finset.mem_filter.mp hf).2
        exact ⟨Finset.mem_singleton_self _,
          Diam.relatedRefl G.windows G.basis G.lattice G.T D _ hBasis
            (G.diameter_ge.trans hD) (label_band ell),
          hf'.1, record_related G hD e, hf'.2.1, hf'.2.2⟩)
    rw [show s.card = ∑ e : E, (firstFailures G D K ell e).card from Finset.card_sigma ..,
      Nat.cast_sum, Finset.card_singleton, Nat.cast_one] at hs
    exact hs.trans_eq (by ring)
  · let s := (Finset.univ : Finset E).sigma (secondFailures G D K ell)
    have hs := witness_count G (G.diameter_ge.trans hD) hKD hPrimes @hTarget ell Finset.univ s
      (fun x => x.1) (fun x => x.2.1) (fun x => x.2.2.1)
      (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.1)
      (fun x => x.2.2.2.2.2.1) (fun x => x.2.2.2.2.2.2)
      (by
        rintro ⟨e, u, v, y, z, l, r⟩ ⟨e', u', v', y', z', l', r'⟩ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl)
      (by
        rintro ⟨e, u, v, y, z, l, r⟩ ha
        obtain ⟨_, hf⟩ := Finset.mem_sigma.mp ha
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩)
    rw [show s.card = ∑ e : E, (secondFailures G D K ell e).card from Finset.card_sigma ..,
      Nat.cast_sum, Finset.card_univ, show Fintype.card (Label G.T) = primeCount G.T by simp [Label, primeCount]] at hs
    exact hs.trans_eq (by ring)

theorem failureCounts_conditional : failureCountsStatement.{u,v,w,z,j} := by
  classical
  intro k d
  obtain ⟨a, ha, sides⟩ := three_sides.{u,v,w} (k := k) (d := d)
  obtain ⟨C₀, hC₀, merge⟩ := GridMerge.merge.{u,v} k d
  let c₀ := Nat.ceil C₀
  let b := ((a + 1) * ((k + 1) * k) + 1) * c₀
  let c := b + a + 8
  refine ⟨a, c, ?_⟩
  intro N X V E _ _ C G H Dmax hM hDmax hT hLen ell J A D hD
  dsimp only
  let U := H * Dmax
  let K := H ^ a
  let R := U ^ b
  let L := (G.J₀ : ℝ) * U ^ c
  let n : ℝ := Fintype.card V
  have hH : 2 ≤ H := hM.1
  have hMax : 2 ≤ Dmax := G.diameter_ge.trans hDmax
  have hU : 4 ≤ U := by
    dsimp [U]
    nlinarith [mul_nonneg (show 0 ≤ H - 2 by linarith) (show 0 ≤ Dmax - 2 by linarith)]
  have hK : 24 ≤ K := ha.trans (pow_le_pow_left₀ (by norm_num) hH a)
  have hHK : H ≤ U := by dsimp [U]; nlinarith
  have hDK : Dmax ≤ U := by dsimp [U]; nlinarith
  have hh : 2 * R * G.T ^ 3 ≤ G.windows.length := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hLen
    calc
      2 * R ≤ U ^ (b + 1) := by
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
      _ ≤ U ^ c := pow_le_pow_right₀ (by linarith) (by dsimp [c]; omega)
  have each (i : J) (hi : i ∈ A) :
      (∑ e : E, ((firstFailures G (D i) K ell e).card : ℝ)) ≤
        L * n * (primeCount G.T : ℝ) ^ 2 ∧
      (∑ e : E, ((secondFailures G (D i) K ell e).card : ℝ)) ≤
        L * n * (primeCount G.T : ℝ) ^ 3 := by
    have hd := G.diameter_ge.trans (hD i hi).1
    have hdK : 2 ≤ K * D i := by
      nlinarith [mul_nonneg (show 0 ≤ K - 1 by linarith) (show 0 ≤ D i - 2 by linarith)]
    have side := sides G.windows G.basis G.lattice G.T H (D i) G.T_pos hM
    have hPrimes (y y' : V) (l r : Label G.T) :
        ((candidatePrimes G (D i) K y y' l r).card : ℝ) ≤ R := by
      let S := candidatePrimes G (D i) K y y' l r
      by_cases hFail : ¬ compare G (K * D i) y y' l r
      · apply merge_for_targets G.windows G.basis G.lattice G.T_pos hM
          (label_band l) (label_band r) S ?_ (Nat.le_ceil C₀) merge ?_ hh hdK hFail
        · intro p hp
          obtain ⟨hp, _, q, u, u', h₁, h₂, h₃⟩ := Finset.mem_filter.mp hp
          exact ⟨mem_band.mp hp, side u u' y y' p q l r h₁ h₂ h₃⟩
        · have hdi := (hD i hi).2.trans hDK
          have hΔ : K * D i ≤ U ^ (a + 1) := by
            rw [pow_succ]
            exact mul_le_mul (pow_le_pow_left₀ (by linarith) hHK _) hdi (by linarith) (by positivity)
          have hB : max 1 ((K * D i) ^ ((k + 1) * k)) ≤
              U ^ ((a + 1) * ((k + 1) * k)) := by
            rw [show U ^ ((a + 1) * ((k + 1) * k)) =
              (U ^ (a + 1)) ^ ((k + 1) * k) from pow_mul ..]
            exact max_le (one_le_pow₀ (one_le_pow₀ (by linarith : 1 ≤ U))) 
              (pow_le_pow_left₀ (by linarith) hΔ _)
          rw [Real.rpow_natCast]
          dsimp [R, b]
          rw [show U ^ ((((a + 1) * ((k + 1) * k)) + 1) * c₀) =
            (U ^ ((a + 1) * ((k + 1) * k)) * U) ^ c₀ by rw [pow_mul, pow_succ]]
          have hbase : 0 ≤ H * max 1 ((K * D i) ^ ((k + 1) * k)) :=
            mul_nonneg (by linarith) (zero_le_one.trans (le_max_left ..))
          apply pow_le_pow_left₀ hbase
          rw [mul_comm H]
          exact mul_le_mul hB hHK (by linarith) (pow_nonneg (by linarith) _)
      · have hempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
          (fun p hp => hFail (Finset.mem_filter.mp hp).2.1)
        rw [show candidatePrimes G (D i) K y y' l r = S from rfl, hempty, Finset.card_empty, Nat.cast_zero]
        exact pow_nonneg (by linarith) _
    have hCounts := counts_at G (hD i hi).1 hdK hM.2.2.2.1 hPrimes
      (fun {u u' y y' p q l r} h₁ h₂ h₃ => by
        obtain ⟨_, _, hp, _⟩ := side u u' y y' p q l r h₁ h₂ h₃
        exact hp) ell
    have hdA : 3 * D i ≤ U ^ 2 := by
      rw [pow_succ, pow_one]
      exact mul_le_mul (show (3 : ℝ) ≤ U by linarith) ((hD i hi).2.trans hDK)
        (by linarith) (by linarith)
    have hdB : 3 * (K * D i) ≤ U ^ (a + 2) := by
      rw [pow_add]
      calc
        _ = K * (3 * D i) := by ring
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by linarith) hHK _) hdA (by linarith) (by positivity)
    have hLoss : 3 * (K * D i) * R * (3 * D i) ^ (3 : ℕ) * (G.J₀ : ℝ) ≤ L := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hdA 3)
          (show 0 ≤ 3 * (K * D i) * R by
            have : 0 ≤ R := pow_nonneg (by linarith) _
            positivity)) (Nat.cast_nonneg _)) ?_
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdB (pow_nonneg (by linarith) _))
          (by positivity)) (Nat.cast_nonneg _)) ?_
      dsimp [L, R]
      rw [← pow_mul, ← pow_add, ← pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by dsimp [c]; omega))
        (Nat.cast_nonneg _)
    exact ⟨hCounts.1.trans (by gcongr), hCounts.2.trans (by gcongr)⟩
  refine ⟨each, ?_⟩
  have hd := discard_bound G (K := K) (L := L * n) ell A D each
  exact hd.trans_eq (by ring)


open Filter

theorem spectralFailureCounts_conditional
    (budget : BudgetSpec.logarithmicBudgetStatement.{i}) :
    spectralFailureCountsStatement.{u,v,w,z,j,i} := by
  classical
  intro k d
  obtain ⟨a, c, finite⟩ := failureCounts_conditional.{u,v,w,z,j} k d
  refine ⟨a, ?_⟩
  intro ι f x Y N X V E _ _ C G H Dmax J A D B hx hY hSize hB hData
  let B' := B + 1
  have hB' : 0 < B' := by dsimp [B']; positivity
  refine ⟨B', hB', ?_⟩
  have hScale := budget f x Y (fun t => (G t).windows.length) hx hY hSize
  have hS : Tendsto (fun t => SpScaleSpec.S (Y t) (G t).windows.length) f atTop :=
    Real.tendsto_log_atTop.comp hScale.1
  have hSMin := tendsto_atTop.1 hS 1
  have hEnv : SpScaleSpec.IsSpectralBound f x (fun t => SpScaleSpec.spectralEnvelope B' (x t)) :=
    ⟨B', hB', Eventually.of_forall (fun t => by
      unfold SpScaleSpec.spectralEnvelope
      exact le_of_eq (abs_of_pos (Real.exp_pos _)))⟩
  have hEnvSmall := hScale.2.2.1 _ hEnv 1 zero_lt_one
  have hStar : Tendsto (fun t => SpScaleSpec.tStar (x t)) f atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hx))
  have hStarMin := tendsto_atTop.1 hStar ((2 * c + 3 : ℕ) : ℝ)
  filter_upwards [hData, hSMin, hEnvSmall, hStarMin] with t h htS htEnv htStar
  obtain ⟨_, hModel, hd, hST, hTLen, hH, hDmax, hJ₀, hA, hD⟩ := h
  let P := SpScaleSpec.spectralEnvelope B (x t)
  let Q := SpScaleSpec.spectralEnvelope B' (x t)
  let U := H t * Dmax t
  let M := (2 * c + 3 : ℕ)
  have hM : (M : ℝ) ≤ SpScaleSpec.tStar (x t) := htStar
  have hStarOne : 1 ≤ SpScaleSpec.tStar (x t) := by
    push_cast [M] at hM
    linarith
  have hP : 2 ≤ P := by
    unfold P SpScaleSpec.spectralEnvelope
    have hPow := Real.one_le_rpow hStarOne hB.le
    linarith [Real.add_one_le_exp (SpScaleSpec.tStar (x t) ^ B)]
  have hPQ : P ^ M ≤ Q := by
    unfold P Q SpScaleSpec.spectralEnvelope B'
    rw [← Real.exp_nat_mul, Real.rpow_add_one (by linarith : SpScaleSpec.tStar (x t) ≠ 0)]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg (by linarith) _)
  have hQT : Q ≤ (G t).T := by
    rw [Real.rpow_one] at htEnv
    exact (le_abs_self Q).trans (htEnv.trans hST)
  have hTOne : 1 ≤ (G t).T := htS.trans hST
  have hh : 0 ≤ H t := by linarith [hModel.1]
  have hh' : 0 ≤ Dmax t := by linarith [hd, (G t).diameter_ge]
  have hU : U ≤ P ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hH hDmax hh' (by linarith)
  have hUc : U ^ c ≤ P ^ (2 * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg hh hh') hU _
  have hPL : U ^ c * (G t).T ^ 3 ≤ (G t).windows.length := by
    have hUT : U ^ c ≤ (G t).T := hUc.trans
      ((pow_le_pow_right₀ (by linarith) (by dsimp [M]; omega)).trans (hPQ.trans hQT))
    calc
      _ ≤ (G t).T * (G t).T ^ 3 := mul_le_mul_of_nonneg_right hUT (by positivity)
      _ ≤ (G t).T ^ 10 := by
        rw [mul_comm, ← pow_succ]
        exact pow_le_pow_right₀ hTOne (by decide)
      _ ≤ _ := hTLen
  let loss := ((G t).J₀ : ℝ) * U ^ c
  have hLossP : loss ≤ P ^ (2 * c + 1) := by
    dsimp [loss]
    rw [pow_succ, mul_comm]
    exact mul_le_mul hUc hJ₀ (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have hLoss : loss ≤ Q := hLossP.trans
    ((pow_le_pow_right₀ (by linarith) (by dsimp [M]; omega)).trans hPQ)
  have hLossAll : 2 * ((A t).card : ℝ) * loss ≤ Q := by
    refine le_trans (mul_le_mul (mul_le_mul hP hA (Nat.cast_nonneg _) (by linarith))
      hLossP (by dsimp [loss, U]; positivity) (by positivity)) ?_
    rw [← pow_two, ← pow_add]
    exact (show P ^ ((2 : ℕ) + (2 * c + 1)) ≤ P ^ M from
      pow_le_pow_right₀ (by linarith) (by dsimp [M]; omega)).trans hPQ
  intro ell
  obtain ⟨hCounts, hDiscard⟩ := finite (G t) (H t) (Dmax t) hModel hd hTOne hPL ell (A t) (D t) hD
  dsimp only
  constructor
  · intro j hj
    exact ⟨(hCounts j hj).1.trans (by gcongr), (hCounts j hj).2.trans (by gcongr)⟩
  · exact hDiscard.trans (by dsimp only [loss] at hLossAll; gcongr)

end
end LocalUniformity.SpFailures

universe v8_closure_69f00db179594c7c_u0 v8_closure_69f00db179594c7c_u1 v8_closure_69f00db179594c7c_u2 v8_closure_69f00db179594c7c_u3 v8_closure_69f00db179594c7c_u4 v8_closure_69f00db179594c7c_u5
theorem _root_.«LocalUniformity».«SpFailures».«failureCounts» : _root_.«LocalUniformity».«SpFailuresSpec».«failureCountsStatement».{v8_closure_69f00db179594c7c_u0, v8_closure_69f00db179594c7c_u1, v8_closure_69f00db179594c7c_u2, v8_closure_69f00db179594c7c_u3, v8_closure_69f00db179594c7c_u4} :=
  @_root_.«LocalUniformity».«SpFailures».«failureCounts_conditional».{v8_closure_69f00db179594c7c_u0, v8_closure_69f00db179594c7c_u1, v8_closure_69f00db179594c7c_u2, v8_closure_69f00db179594c7c_u3, v8_closure_69f00db179594c7c_u4}
theorem _root_.«LocalUniformity».«SpFailures».«spectralFailureCounts» : _root_.«LocalUniformity».«SpFailuresSpec».«spectralFailureCountsStatement».{v8_closure_69f00db179594c7c_u0, v8_closure_69f00db179594c7c_u1, v8_closure_69f00db179594c7c_u2, v8_closure_69f00db179594c7c_u3, v8_closure_69f00db179594c7c_u4, v8_closure_69f00db179594c7c_u5} :=
  @_root_.«LocalUniformity».«SpFailures».«spectralFailureCounts_conditional».{v8_closure_69f00db179594c7c_u0, v8_closure_69f00db179594c7c_u1, v8_closure_69f00db179594c7c_u2, v8_closure_69f00db179594c7c_u3, v8_closure_69f00db179594c7c_u4, v8_closure_69f00db179594c7c_u5} (@_root_.«LocalUniformity».«Budget».«logarithmicBudget».{v8_closure_69f00db179594c7c_u5})
