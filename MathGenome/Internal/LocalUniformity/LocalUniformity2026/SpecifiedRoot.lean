import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpecifiedRoot
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolynomialCRT
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridMerge
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridStabilizer
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpGridtests
import Mathlib.Tactic.Group
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.SpecifiedRoot

open SpRelationSpec GridDSpec DiamSpec
open FilteredNilmanifold (dilate)
open private grid_mul grid_inv grid_multiple grid_nat_dvd grid_scale
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolynomialCRT
open scoped BigOperators
open scoped Classical

noncomputable section
universe u v w

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {Λ : Subgroup N.G} {V : Type w} {b : Module.Basis (Fin d) ℝ N.Algebra}
  {W : WindowFamily X.toFilteredLieGroup V} {H T D : ℝ}

private theorem prime_pos_real {p : ℕ} (hp : PrimeInBand T p) : 0 < (p : ℝ) := by
  exact_mod_cast hp.1.pos

local notation "Fil" => X.toFilteredLieGroup

private theorem adapted_dilate (s : ℝ) {f : ℝ → N.G} (hf : X.IsAdapted f) :
    X.IsAdapted (dilate s f) := by
  change X.IsAdapted (fun t => f (s * t))
  simpa only [add_zero] using Word.affine N k Fil s 0 f hf

private theorem grid_dilate {f : ℝ → N.G} {a r : ℝ} (ha : a ≠ 0)
    (hf : X.OnGrid (a * r) Λ f) : X.OnGrid r Λ (dilate a f) :=
  (grid_scale ha r).2 hf

/-- The ordered reciprocal-grid factorization gives a seed fitting both labels. -/
private theorem seed {i j : V × ℕ} {E γ : ℝ → N.G}
    (hij : Comparison W b Λ T D i j E γ) (hne : i.2 ≠ j.2) :
    ∃ β α ζ : ℝ → N.G, X.IsAdapted β ∧ X.OnGrid 1 Λ α ∧ X.OnGrid 1 Λ ζ ∧
      (∀ t, dilate (i.2 : ℝ) β t = W.trajectory i.1 t * α t) ∧
      (∀ t, dilate (j.2 : ℝ) β t = E ((i.2 : ℝ)⁻¹ * t) * W.trajectory j.1 t * ζ t) := by
  have hp := (prime_pos_real hij.1).ne'
  have hq := (prime_pos_real hij.2.1).ne'
  obtain ⟨A, B, hA, hB, hγ⟩ := (PolynomialCRT.reciprocalProduct Fil Λ i.2 j.2 γ
    hij.1.1.pos hij.2.1.1.pos ((Nat.coprime_primes hij.1.1 hij.2.1.1).2 hne)).1 hij.2.2.2.2.1
  let α := dilate (j.2 : ℝ)⁻¹ B⁻¹
  let ζ := dilate (i.2 : ℝ)⁻¹ A
  have hα : X.OnGrid 1 Λ α :=
    grid_dilate (inv_ne_zero hq) (by simpa only [mul_one] using grid_inv hB)
  have hζ : X.OnGrid 1 Λ ζ :=
    grid_dilate (inv_ne_zero hp) (by simpa only [mul_one] using hA)
  let β := dilate (i.2 : ℝ)⁻¹ (W.trajectory i.1 * α)
  refine ⟨β, α, ζ, adapted_dilate _ ((Word.adaptedGroup N k Fil).2.1 _ _
    (W.adapted _) hα.1), hα, hζ, ?_, ?_⟩
  · intro t
    simp [β, dilate, hp]
  · intro t
    have hs := hij.2.2.2.1 ((i.2 : ℝ)⁻¹ * t)
    have ht : (i.2 : ℝ)⁻¹ * ((j.2 : ℝ) * t) = (j.2 : ℝ) * ((i.2 : ℝ)⁻¹ * t) := by ring
    change W.trajectory i.1 ((i.2 : ℝ)⁻¹ * ((j.2 : ℝ) * t)) *
        (B ((j.2 : ℝ)⁻¹ * ((i.2 : ℝ)⁻¹ * ((j.2 : ℝ) * t))))⁻¹ =
      E ((i.2 : ℝ)⁻¹ * t) * W.trajectory j.1 t * A ((i.2 : ℝ)⁻¹ * t)
    rw [show (j.2 : ℝ)⁻¹ * ((i.2 : ℝ)⁻¹ * ((j.2 : ℝ) * t)) =
        (i.2 : ℝ)⁻¹ * t by rw [ht, ← mul_assoc, inv_mul_cancel₀ hq, one_mul], ht]
    simp only [dilate, hγ, Pi.mul_apply] at hs
    rw [show (i.2 : ℝ) * ((i.2 : ℝ)⁻¹ * t) = t by
      rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]] at hs
    simp only [← mul_assoc] at hs ⊢
    rw [hs]
    simp only [mul_assoc, mul_inv_cancel, mul_one]

private theorem transfer {i a : V × ℕ} {β U δ E γ : ℝ → N.G}
    (he : ∀ t, dilate (i.2 : ℝ) β t = U t * W.trajectory i.1 t * δ t)
    (hd : X.OnGrid 1 Λ δ) (hia : Comparison W b Λ T D i a E γ) :
    ∃ ρ : ℝ → N.G, X.OnGrid (i.2 : ℝ) Λ ρ ∧
      ∀ t, dilate (a.2 : ℝ) β t =
        (U ((i.2 : ℝ)⁻¹ * ((a.2 : ℝ) * t)) * E ((i.2 : ℝ)⁻¹ * t)) *
          W.trajectory a.1 t * ρ t := by
  have hp := (prime_pos_real hia.1).ne'
  let γ' := dilate (i.2 : ℝ)⁻¹ γ
  let δ' := dilate ((i.2 : ℝ)⁻¹ * (a.2 : ℝ)) δ
  have hg' : X.OnGrid (i.2 : ℝ) Λ γ' := grid_dilate (inv_ne_zero hp) (by
    simpa only [inv_mul_cancel₀ hp] using hia.2.2.2.2.1)
  have ha := (prime_pos_real hia.2.1).ne'
  have hd' : X.OnGrid (i.2 : ℝ) Λ δ' := grid_dilate (mul_ne_zero (inv_ne_zero hp) ha) (by
    rw [mul_right_comm, inv_mul_cancel₀ hp, one_mul]
    simpa only [one_mul] using grid_multiple a.2 hd)
  refine ⟨γ' * δ', grid_mul hg' hd', fun t => ?_⟩
  have h1 := he ((i.2 : ℝ)⁻¹ * ((a.2 : ℝ) * t))
  have h2 := hia.2.2.2.1 ((i.2 : ℝ)⁻¹ * t)
  simp only [dilate, ← mul_assoc, mul_inv_cancel₀ hp, one_mul] at h1 h2 ⊢
  rw [h1]
  have heq : (i.2 : ℝ)⁻¹ * (a.2 : ℝ) * t = (a.2 : ℝ) * (i.2 : ℝ)⁻¹ * t := by ring
  rw [show W.trajectory i.1 ((i.2 : ℝ)⁻¹ * (a.2 : ℝ) * t) =
      E ((i.2 : ℝ)⁻¹ * t) * W.trajectory a.1 t * γ ((i.2 : ℝ)⁻¹ * t) from heq ▸ h2]
  simp only [γ', δ', Pi.mul_apply, dilate, mul_assoc]

private theorem common_grid {p q : ℕ} {f g U V' ρ σ : ℝ → N.G}
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hρ : X.OnGrid (p : ℝ) Λ ρ) (hσ : X.OnGrid (q : ℝ) Λ σ)
    (h₁ : ∀ t, f t = U t * g t * ρ t) (h₂ : ∀ t, f t = V' t * g t * σ t) :
    (∀ z : ℤ, (g ((↑(p*q) : ℝ) * z))⁻¹ *
        ((U ((↑(p*q) : ℝ) * z))⁻¹ * V' ((↑(p*q) : ℝ) * z)) *
          g ((↑(p*q) : ℝ) * z) ∈ Λ) ∧
    ((∃ c ∈ Λ ⊓ Subgroup.center N.G, ∀ t, (U t)⁻¹ * V' t = c) → X.OnGrid 1 Λ ρ) := by
  have heq (t : ℝ) : (g t)⁻¹ * ((U t)⁻¹ * V' t) * g t = ρ t * (σ t)⁻¹ := by
    have hx : V' t = f t * (σ t)⁻¹ * (g t)⁻¹ := by rw [h₂ t]; group
    rw [hx, h₁ t]
    group
  constructor
  · intro z
    rw [heq]
    exact Λ.mul_mem ((grid_nat_dvd (dvd_mul_right p q) hρ).2 z)
      (Λ.inv_mem ((grid_nat_dvd (dvd_mul_left q p) hσ).2 z))
  · rintro ⟨c, hc', hUV⟩
    rw [← Nat.cast_one (R := ℝ), ← hc.gcd_eq_one]
    apply (PolynomialCRT.gcdGrid Fil Λ p q ρ hp hq).2
    refine ⟨hρ, hρ.1, fun z => ?_⟩
    let t := (q : ℝ) * (z : ℝ)
    have hcomm := Subgroup.mem_center_iff.mp hc'.2 (g t)
    have hx := heq t
    rw [hUV t] at hx
    have hy : ρ t = c * σ t := by
      calc
        ρ t = ((g t)⁻¹ * c * g t) * σ t := by rw [hx]; group
        _ = c * σ t := by rw [mul_assoc ((g t)⁻¹) c, ← hcomm, inv_mul_cancel_left]
    rw [hy]
    exact Λ.mul_mem hc'.1 (hσ.2 z)


open private diameter_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam

private theorem place_error {i a : V × ℕ} {s : ℝ} {E : ℝ → N.G}
    (hs : 0 < s) (hi : PrimeInBand T i.2) (ha : PrimeInBand T a.2)
    (hx : |(i.2 : ℝ) * position W i.1 - (a.2 : ℝ) * position W a.1| ≤ D * T)
    (he : HasDiameter Fil b ((window W i.1).divide s) D E) (hH : 2 ≤ H) :
    ErrorConstruction Fil b H D 1 (window W a.1)
      (fun t => E (((i.2 : ℝ)⁻¹ * (a.2 : ℝ)) / s * t)) := by
  have hi0 := prime_pos_real hi
  have ha0 := prime_pos_real ha
  have hT : 0 < T := by linarith [hi.2.2]
  have hD : 0 ≤ D := by linarith [he.2.2.1]
  have hw := W.length_pos
  let m := (i.2 : ℝ)⁻¹ * (a.2 : ℝ)
  have hm : 0 < m := mul_pos (inv_pos.mpr hi0) ha0
  have hshift :
      (m / s * (window W a.1).v + 0 - ((window W i.1).divide s).v) /
        ((window W i.1).divide s).length =
      ((a.2 : ℝ) * position W a.1 - (i.2 : ℝ) * position W i.1) / (i.2 : ℝ) := by
    change (m / s * W.left a.1 + 0 - W.left i.1 / s) / (W.length / s) = _
    unfold m position
    field_simp [hs.ne', hw.ne', hi0.ne']
    ring
  have hslope : m / s * (window W a.1).length / ((window W i.1).divide s).length = m := by
    change m / s * W.length / (W.length / s) = m
    field_simp [hs.ne', hw.ne']
  simpa only [add_zero] using
    (ErrorConstruction.affine (A := H) (D := D) (J := window W a.1)
      (a := m / s) (β := 0) (ErrorConstruction.input he) hw
      (by
        rw [hslope, abs_of_pos hm]
        dsimp [m]
        rw [← div_eq_inv_mul, div_le_iff₀ hi0]
        nlinarith [hi.2.1, ha.2.2])
      (by
        rw [hshift, abs_div, abs_of_pos hi0, abs_sub_comm, div_le_iff₀ hi0]
        exact hx.trans (by gcongr <;> nlinarith [hi.2.1])))

private theorem place_side {i j a : V × ℕ} {E γ : ℝ → N.G}
    (hij : Comparison W b Λ T D i j E γ) (hia : Related W b Λ T D i a)
    (hH : 2 ≤ H) :
    ErrorConstruction Fil b H D 1 (window W a.1)
      (fun t => E ((i.2 : ℝ)⁻¹ * ((j.2 : ℝ)⁻¹ * ((a.2 : ℝ) * t)))) := by
  obtain ⟨U, σ, h⟩ := hia
  have he := place_error (s := (j.2 : ℝ)) (prime_pos_real hij.2.1) h.1 h.2.1
    h.2.2.1 hij.2.2.2.2.2.1 hH
  have harg (t : ℝ) : ((i.2 : ℝ)⁻¹ * (a.2 : ℝ)) / (j.2 : ℝ) * t =
      (i.2 : ℝ)⁻¹ * ((j.2 : ℝ)⁻¹ * ((a.2 : ℝ) * t)) := by
    simp only [div_eq_mul_inv]
    ring
  simpa only [harg] using he

private theorem place_current_side {i a : V × ℕ} {E γ : ℝ → N.G}
    (hia : Comparison W b Λ T D i a E γ) (hH : 2 ≤ H) :
    ErrorConstruction Fil b H D 1 (window W a.1)
      (fun t => E ((i.2 : ℝ)⁻¹ * t)) := by
  have hp := (prime_pos_real hia.2.1).ne'
  have he := place_error (s := (a.2 : ℝ)) (prime_pos_real hia.2.1)
    hia.1 hia.2.1 hia.2.2.1 hia.2.2.2.2.2.1 hH
  simpa only [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hp, mul_one] using he

private theorem normalize {S : Finset (V × ℕ)} {a : ↥S} {L : ℝ}
    {β : ℝ → N.G} {E δ : ↥S → ℝ → N.G}
    (ha : PrimeInBand T a.val.2) (hβ : X.IsAdapted β)
    (hEa : X.IsAdapted (E a))
    (hδ : ∀ i, X.OnGrid 1 Λ (δ i))
    (he : ∀ i t, dilate (i.val.2 : ℝ) β t = E i t * W.trajectory i.val.1 t * δ i t)
    (hD : ∀ i, HasDiameter Fil b (window W i.val.1) L
      (fun t => (E a ((a.val.2 : ℝ)⁻¹ * ((i.val.2 : ℝ) * t)))⁻¹ * E i t)) :
    ∃ β' : ℝ → N.G, IsRootAt W b Λ L S a β' := by
  let β' := dilate (a.val.2 : ℝ)⁻¹ (E a)⁻¹ * β
  let E' (i : ↥S) (t : ℝ) := (E a ((a.val.2 : ℝ)⁻¹ * ((i.val.2 : ℝ) * t)))⁻¹ * E i t
  have hβ' : X.IsAdapted β' := (Word.adaptedGroup N k Fil).2.1 _ _
    (adapted_dilate _ ((Word.adaptedGroup N k Fil).2.2 _ hEa)) hβ
  refine ⟨β', hβ', E', δ, ?_, fun i => ⟨?_, hδ i, hD i⟩⟩
  · intro t
    simp [E', ← mul_assoc, (prime_pos_real ha).ne']
  · intro t
    have h := he i t
    simp only [dilate] at h
    simp only [dilate, β', E', Pi.mul_apply, Pi.inv_apply, h, mul_assoc]


private def GridFit (W : WindowFamily Fil V) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (Λ : Subgroup N.G) (L : ℝ) (β : ℝ → N.G) (a : V × ℕ) (m : ℝ) : Prop :=
  ∃ E δ : ℝ → N.G, HasDiameter Fil b (window W a.1) L E ∧ X.OnGrid m Λ δ ∧
    ∀ t, dilate (a.2 : ℝ) β t = E t * W.trajectory a.1 t * δ t

open private weight_exists weight_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam

private theorem error_bound {I : ShortInterval} {E : ℝ → N.G}
    (he : HasDiameter Fil b I D E) :
    GridMergeSpec.ErrorBound k b I (D ^ ((k+1)*k)) E := by
  obtain ⟨_, hI, hD, _, c, hc, hb⟩ := he
  refine ⟨c, fun m i => ?_, fun t => ?_⟩
  · obtain ⟨j, hj⟩ := weight_exists (F := X.toFilteredLieGroup) (b := b) i
    by_cases hm : (m : ℕ) ≤ j
    · exact ((hb i j hj m).1 hm).trans (pow_le_pow_right₀ (by linarith)
        ((Nat.sub_le ..).trans (Nat.mul_le_mul_left _ (weight_le hj))))
    · rw [(hb i j hj m).2 (lt_of_not_ge hm), abs_zero]
      positivity
  · rw [hc, show (I.v + I.length * t - I.v) / I.length = t by
      field_simp [hI.ne']; ring]

private theorem obstruction_mono {g : ℝ → N.G} {I : ShortInterval} {A A' : ℝ} {m : ℕ}
    (h : A ≤ A') (ho : GridObstruction X b g I A m) : GridObstruction X b g I A' m := by
  obtain ⟨χ, hm, hI, hA, hg, hn, hh, hi, hc, E, P, hE, hP, ⟨v,hv,hb⟩, hG, heq⟩ := ho
  refine ⟨χ, hm, hI, hA.trans h, hg, hn, hh, hi, ?_, E, P, hE, hP,
    ⟨v,hv,fun j hj => (hb j hj).trans h⟩, hG, heq⟩
  intro i
  obtain ⟨r, hr, h'⟩ := hc i
  exact ⟨r, hr, h'.trans h⟩

private theorem multiply_errors {c : ℕ} {I : ShortInterval} {U E : ℝ → N.G}
    (hc : ∀ n I E, ErrorConstruction Fil b H D n I E → HasDiameter Fil b I (H ^ (c * n) * D) E)
    (hu : HasDiameter Fil b I D U) (he : HasDiameter Fil b I D E) :
    HasDiameter Fil b I (H ^ c * D) (fun t => U t * E t) := by
  simpa only [Nat.zero_add, Nat.mul_one] using
    hc _ _ _ (ErrorConstruction.mul (ErrorConstruction.input hu) (ErrorConstruction.input he))

private theorem transfer_fit {c : ℕ} {i a : V × ℕ} {β : ℝ → N.G}
    (hH : 2 ≤ H) (hD : 2 ≤ D)
    (hc : ∀ L n I E, ErrorConstruction Fil b H L n I E →
      HasDiameter Fil b I (H ^ (c * n) * L) E)
    (hf : GridFit W b Λ (H ^ c * D) β i 1)
    (hia : Related W b Λ T D i a) :
    GridFit W b Λ (H ^ (3*c) * D) β a (i.2 : ℝ) := by
  obtain ⟨U, δ, hu, hd, he⟩ := hf
  obtain ⟨E, γ, h⟩ := hia
  have hpow (m n : ℕ) (hm : m ≤ n) : H ^ m * D ≤ H ^ n * D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hm) (by linarith)
  obtain ⟨ρ, hρ, heq⟩ := transfer he hd h
  have hu' : HasDiameter Fil b ((window W i.1).divide 1) (H ^ c * D) U := by
    simpa only [ShortInterval.divide, div_one] using hu
  have hplace := place_error (s := 1) (by norm_num) h.1 h.2.1
    (h.2.2.1.trans (mul_le_mul_of_nonneg_right
      (by simpa using hpow 0 c (Nat.zero_le _)) (by linarith [h.1.2.2, prime_pos_real h.1])))
    hu' hH
  have hU := hc _ _ _ _ hplace
  rw [Nat.mul_one, ← mul_assoc, ← pow_add] at hU
  simp only [div_one] at hU
  have hE := hc _ _ _ _ (place_current_side h hH)
  rw [Nat.mul_one] at hE
  refine ⟨_, ρ, ?_, hρ, heq⟩
  have hUE := multiply_errors (hc (H ^ (c+c) * D)) hU
    (diameter_mono (hpow _ _ (by omega)) hE)
  rw [← mul_assoc, ← pow_add, show c + (c+c) = 3*c by omega] at hUE
  simpa only [mul_assoc] using hUE

private theorem paired_fits {c s : ℕ} {i j : V × ℕ}
    (hH : 2 ≤ H) (hc : ∀ n I E, ErrorConstruction Fil b H D n I E →
      HasDiameter Fil b I (H ^ (c*n) * D) E)
    {B : ℝ} (hBd : (H ^ (c*6) * D) ^ ((k+1)*k) ≤ B)
    (hstab : ∀ a : V × ℕ, ∀ m : ℕ, 0 < m → ∀ K : ℝ → N.G,
      (∀ l, NewtonGridSpec.NormalizedCoefficientBound k (window W a.1).v W.length B
        (fun t => b.repr (N.log (K t)) l)) →
      (∀ z : ℤ, (W.trajectory a.1 ((m : ℝ)*z))⁻¹ * K ((m : ℝ)*z) *
        W.trajectory a.1 ((m : ℝ)*z) ∈ Λ) →
      (m : ℝ) * (H*B)^s ≤ W.length →
      (∃ a ∈ Λ ⊓ Subgroup.center N.G, ∀ t, K t = a) ∨
        GridObstruction X b (W.trajectory a.1) (window W a.1) ((H*B)^s) m)
    (hij : Related W b Λ T D i j) (hne : i.2 ≠ j.2)
    (hlen : ((i.2*j.2 : ℕ) : ℝ) * (H*B)^s ≤ W.length) :
    ∃ β : ℝ → N.G, X.IsAdapted β ∧
      ∀ a, Related W b Λ T D i a → Related W b Λ T D j a →
        GridFit W b Λ (H ^ c * D) β a 1 ∨
          GridObstruction X b (W.trajectory a.1) (window W a.1) ((H*B)^s) (i.2*j.2) := by
  obtain ⟨E, γ, h⟩ := hij
  obtain ⟨β, α, ζ, hβ, hα, hζ, hi, hj⟩ := seed h hne
  refine ⟨β, hβ, fun a hia hja => ?_⟩
  have hE := place_side h hia hH
  obtain ⟨U, ρ, hi'⟩ := hia
  obtain ⟨Z, σ, hj'⟩ := hja
  obtain ⟨ρ', hρ, hρeq⟩ := transfer (U := 1) (fun t => by simpa using hi t) hα hi'
  simp only [Pi.one_apply, one_mul] at hρeq
  obtain ⟨σ', hσ, hσeq⟩ := transfer hj hζ hj'
  have hp := h.1.1.pos
  have hq := h.2.1.1.pos
  have hcommon := common_grid hp hq ((Nat.coprime_primes h.1.1 h.2.1.1).2 hne)
    hρ hσ hρeq hσeq
  have hU := place_current_side hi' hH
  have hZ := place_current_side hj' hH
  have hK := ErrorConstruction.mul (ErrorConstruction.inv hU) (ErrorConstruction.mul hE hZ)
  have hK' := hc 6 _ _ hK
  have hs l := Diam.smoothness _ _ _ hK' l
  have hs' (l : Fin d) : NewtonGridSpec.NormalizedCoefficientBound k
      (window W a.1).v W.length B
      (fun t => b.repr (N.log ((U ((i.2 : ℝ)⁻¹ * t))⁻¹ *
        (E ((i.2 : ℝ)⁻¹ * ((j.2 : ℝ)⁻¹ * ((a.2 : ℝ) * t))) *
          Z ((j.2 : ℝ)⁻¹ * t)))) l) := by
    obtain ⟨v, hv, hb⟩ := hs l
    exact ⟨v, hv, fun j hj => (hb j hj).trans hBd⟩
  obtain hz | ho := hstab a (i.2*j.2) (Nat.mul_pos hp hq) _ hs' hcommon.1 hlen
  · exact Or.inl ⟨_, ρ', by simpa only [Nat.mul_one] using hc 1 _ _ hU,
      hcommon.2 hz, hρeq⟩
  · exact Or.inr ho


private theorem labels_bound {S : Finset (V × ℕ)} {J : ℕ}
    (hJ : ∀ p, labelMultiplicity S p ≤ J) :
    S.card ≤ J * (S.image Prod.snd).card := by
  classical
  calc
    S.card = ∑ p ∈ S.image Prod.snd, labelMultiplicity S p := by
      exact Finset.card_eq_sum_card_fiberwise (fun a ha => Finset.mem_image_of_mem _ ha)
    _ ≤ _ := by simpa [Nat.mul_comm] using Finset.sum_le_sum (fun p _ => hJ p)

private theorem many_good {α : Type*} (L : Finset α) {m q : ℕ}
    (bad : Fin m → α → Prop) (hm : 0 < m) (hq : 2*q ≤ m)
    (hb : ∀ a ∈ L, (Finset.univ.filter (fun i => bad i a)).card ≤ q) :
    ∃ i : Fin m, L.card ≤ 2 * (L.filter (fun a => ¬ bad i a)).card := by
  classical
  have hcount (i : Fin m) :
      (L.filter (fun a => bad i a)).card = ∑ a ∈ L, if bad i a then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  have hcount' (a : α) :
      (Finset.univ.filter (fun i => bad i a)).card = ∑ i : Fin m, if bad i a then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  have hsum : (∑ i : Fin m, (L.filter (fun a => bad i a)).card) ≤ L.card * q := by
    simp_rw [hcount]
    rw [Finset.sum_comm]
    simp_rw [← hcount']
    simpa using Finset.sum_le_sum hb
  by_contra! h
  have he (i : Fin m) := Finset.card_filter_add_card_filter_not (s := L) (p := fun a => bad i a)
  have hh : (∑ _i : Fin m, L.card) < ∑ i : Fin m, 2 * (L.filter (fun a => bad i a)).card := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    · intro i _
      have := h i
      have := he i
      omega
  rw [← Finset.mul_sum] at hh
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  have h' := Nat.mul_le_mul_left 2 hsum
  have h'' := Nat.mul_le_mul_right L.card hq
  have hh' : 2 * (L.card * q) ≤ m * L.card := by
    simpa only [Nat.mul_assoc, Nat.mul_comm q L.card] using h''
  exact (not_lt_of_ge (h'.trans hh')) hh

/-- On disjoint pairs of labels, each character witnesses at most one obstruction. -/
private theorem bad_count {g : ℝ → N.G} {I : ShortInterval} {A : ℝ}
    {m : ℕ} (label : Bool × Fin m → ℕ) (hinj : Function.Injective label)
    (hprime : ∀ u, PrimeInBand T (label u)) (hT : 0 < T)
    (hN : ¬ UnitGridObstruction X b g I A)
    (hlen : gridConstant k * A * (2*T)^4 ≤ I.length)
    (Q : Finset (N.Algebra →ₗ[ℝ] ℝ))
    (hQ : ∀ χ, CharacterHeightAtMost b χ A → χ ∈ Q) :
    (Finset.univ.filter fun i => GridObstruction X b g I A (label (false,i)*label (true,i))).card
      ≤ Q.card := by
  classical
  let P (χ : N.Algebra →ₗ[ℝ] ℝ) := Finset.univ.filter fun i =>
    ObstructionFor X b g I A (label (false,i)*label (true,i)) χ
  have hcover : (Finset.univ.filter fun i =>
      GridObstruction X b g I A (label (false,i)*label (true,i))) ⊆ Q.biUnion P := by
    intro i hi
    obtain ⟨χ, hc⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨χ, hQ χ hc.2.2.2.2.2.2.2.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have hone (χ) : (P χ).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hne (l : Fin m) : label (false,l) ≠ label (true,l) := by
      intro h
      have := congrArg Prod.fst (hinj h)
      cases this
    have he := SpGridtests.badPairsMeet T χ hT hlen hN _ _ (hprime _) (hprime _) (hne i)
      (Finset.mem_filter.mp hi).2 _ _ (hprime _) (hprime _) (hne j) (Finset.mem_filter.mp hj).2
    rcases he with h | h | h | h
    all_goals exact (congrArg Prod.snd (hinj h)).symm
  calc
    _ ≤ (Q.biUnion P).card := Finset.card_le_card hcover
    _ ≤ ∑ χ ∈ Q, (P χ).card := Finset.card_biUnion_le
    _ ≤ Q.card := by simpa using Finset.sum_le_sum (fun χ (_ : χ ∈ Q) => hone χ)


private theorem merged_fit {c : ℕ} {β : ℝ → N.G} {a : V × ℕ}
    {B : ℝ} (hB : 2 ≤ B) (hBd : (H ^ (3*c) * D) ^ ((k+1)*k) ≤ B)
    (G : Finset ℕ)
    (hfit : ∀ p ∈ G, PrimeInBand T p ∧ GridFit W b Λ (H ^ (3*c) * D) β a (p : ℝ))
    (m : ℝ)
    (hmerge : ∀ (E γ : ℕ → ℝ → N.G),
      (∀ p ∈ G, PrimeInBand T p ∧ X.IsAdapted (E p) ∧
        GridMergeSpec.ErrorBound k b (window W a.1) B (E p) ∧ X.OnGrid (p : ℝ) Λ (γ p) ∧
        ∀ t, dilate (a.2 : ℝ) β t = E p t * W.trajectory a.1 t * γ p t) →
      let R := H * max 1 B
      ((R ^ m < (G.card : ℝ) ∧ R ^ m * T ^ 2 ≤ W.length) ∨ (B = 0 ∧ 2 ≤ G.card)) →
      ∃ p ∈ G, X.OnGrid 1 Λ (γ p))
    (hcard : (H * B) ^ m < (G.card : ℝ))
    (hlen : (H * B) ^ m * T ^ 2 ≤ W.length) :
    GridFit W b Λ (H ^ (3*c) * D) β a 1 := by
  classical
  have hex p (hp : p ∈ G) := (hfit p hp).2
  choose E γ hd hg he using hex
  let E' p := if hp : p ∈ G then E p hp else 1
  let γ' p := if hp : p ∈ G then γ p hp else 1
  have hdata p (hp : p ∈ G) : PrimeInBand T p ∧ X.IsAdapted (E' p) ∧
      GridMergeSpec.ErrorBound k b (window W a.1) B (E' p) ∧ X.OnGrid (p : ℝ) Λ (γ' p) ∧
      ∀ t, dilate (a.2 : ℝ) β t = E' p t * W.trajectory a.1 t * γ' p t := by
    simp only [E', γ', dite_eq_left hp]
    have herror := error_bound (hd p hp)
    obtain ⟨v,hv,hq⟩ := herror
    exact ⟨(hfit p hp).1, (hd p hp).2.2.2.1, ⟨v,fun j i => (hv j i).trans hBd,hq⟩,
      hg p hp, he p hp⟩
  obtain ⟨p,hp,hg'⟩ := hmerge E' γ' hdata (Or.inl (by
    rw [max_eq_right (by linarith : 1 ≤ B)]
    exact ⟨hcard,hlen⟩))
  exact ⟨E p hp, γ p hp, hd p hp, by simpa only [γ', dite_eq_left hp] using hg', he p hp⟩

private theorem normalize_family {S : Finset (V × ℕ)} {c : ℕ} {β : ℝ → N.G}
    (hH : 2 ≤ H) (hD : 2 ≤ D)
    (hc : ∀ L n I E, ErrorConstruction Fil b H L n I E →
      HasDiameter Fil b I (H ^ (c * n) * L) E)
    (ha : X.IsAdapted β)
    (hfit : ∀ i ∈ S, GridFit W b Λ (H ^ (3*c) * D) β i 1)
    (hcl : IsCluster W b Λ T D S) (a : ↥S) :
    ∃ β' : ℝ → N.G, IsRootAt W b Λ (H ^ (5*c) * D) S a β' := by
  have hex (i : ↥S) := hfit i.val i.property
  choose E δ hE hδ he using hex
  have happ (i : ↥S) := hcl.2 a.val a.property i.val i.property
  obtain ⟨U,γ,ha'⟩ := happ a
  refine normalize ha'.1 ha (hE a).2.2.2.1 hδ he (fun i => ?_)
  obtain ⟨U',γ',hi⟩ := happ i
  have hpow (m n : ℕ) (hm : m ≤ n) : H ^ m * D ≤ H ^ n * D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hm) (by linarith)
  have hp := place_error (s := 1) (by norm_num) hi.1 hi.2.1
    (hi.2.2.1.trans (mul_le_mul_of_nonneg_right
      (by simpa using hpow 0 (3*c) (Nat.zero_le _)) (by linarith [hi.1.2.2, prime_pos_real hi.1])))
    (by simpa only [ShortInterval.divide, div_one] using hE a) hH
  have hp' := hc _ _ _ _ hp
  rw [Nat.mul_one, ← mul_assoc, ← pow_add] at hp'
  simp only [div_one] at hp'
  have hinv := Diam.diameterInv _ _ _ hp'
  have hresult := multiply_errors (hc (H ^ (c+3*c) * D)) hinv
    (diameter_mono (hpow _ _ (by omega)) (hE i))
  rw [← mul_assoc, ← pow_add, show c + (c+3*c) = 5*c by omega] at hresult
  simpa only [mul_assoc] using hresult

/-- Complete the comparisons on the unit grid and normalize at the specified member. -/
theorem specifiedRoot : SpecifiedRootSpec.specifiedRootStatement.{u,v,w} := by
  classical
  intro k d
  obtain ⟨c,hc⟩ := Diam.fixedOperations_controlledModel.{u,v} k d
  obtain ⟨s,hs⟩ := GridStabilizer.stabilizer.{u,v} k d
  obtain ⟨m₀, _, hm₀⟩ := GridMerge.merge.{u,v} k d
  obtain ⟨m,hm⟩ := exists_nat_ge m₀
  obtain ⟨z,hz⟩ := pow_unbounded_of_one_lt (16 * gridConstant k) (show (1 : ℝ) < 4 by norm_num)
  let u₀ := (k+1)*k
  let e := (c*6+1)*u₀+2
  let f := (e*s+1)*(4*d)
  refine ⟨max (e*s+z) (max (f+3) (e*m+1)), 5*c, ?_⟩
  intro C hC N V X Λ b W H T D S J hmodel hcl hJ hsize hlen hN anchor
  have hHp := hmodel.1
  have hDp := hcl.1
  have hH : 1 ≤ H := by linarith
  have hD : 1 ≤ D := by linarith
  let P := H*D
  have hP : 4 ≤ P := by dsimp [P]; nlinarith
  have hP₁ : 1 ≤ P := by linarith
  have hPH : H ≤ P := by dsimp [P]; nlinarith
  have hPD : D ≤ P := by dsimp [P]; nlinarith
  have hpow (n : ℕ) : H ^ n * D ≤ P ^ (n+1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) hPH _) hPD (by linarith) (by positivity)
  let B := max 2 ((H ^ (c*6) * D) ^ u₀)
  have hB : 2 ≤ B := le_max_left ..
  have hBd : (H ^ (c*6) * D) ^ u₀ ≤ B := le_max_right ..
  have hB3 : (H ^ (3*c) * D) ^ u₀ ≤ B :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hH (by omega)) (by positivity)) _).trans hBd
  have hHB : H*B ≤ P^e := by
    have hb' : B ≤ P^((c*6+1)*u₀+1) := by
      apply max_le
      · exact (by linarith : 2 ≤ P).trans (by
          simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ (c*6+1)*u₀+1 by omega))
      · rw [pow_succ, pow_mul P (c*6+1) u₀]
        exact (pow_le_pow_left₀ (by positivity) (hpow _) _).trans (le_mul_of_one_le_right
          (by positivity) hP₁)
    have hh := mul_le_mul hPH hb' (by linarith) (by positivity)
    rw [← pow_succ'] at hh
    exact hh
  let A := (H*B)^s
  have hA : 1 ≤ A := one_le_pow₀ (by nlinarith)
  have hA' : A ≤ P^(e*s) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hHB _
  have hGC : 16 ≤ gridConstant k := le_max_left ..
  have hbudget : 16 * gridConstant k * A ≤ P^C := by
    have hz' := hz.le.trans (pow_le_pow_left₀ (by norm_num) hP z)
    calc
      _ ≤ P^z * P^(e*s) := mul_le_mul hz' hA' (by linarith) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hP₁ (by omega)
  have hAP : A ≤ P^C := (le_mul_of_one_le_left (by linarith) (by nlinarith)).trans hbudget
  have hrel (i j : ↥S) := hcl.2 i.val i.property j.val j.property
  have hprime (i : ↥S) : PrimeInBand T i.val.2 := by
    obtain ⟨E,γ,h⟩ := hrel i i
    exact h.1
  have hband := (hprime anchor).2.2
  have hmin : (2 : ℝ) ≤ (anchor.val.2 : ℝ) := by exact_mod_cast (hprime anchor).1.two_le
  have hT : 1 < T := by linarith
  have hT2 : T^2 ≤ T^4 := pow_le_pow_right₀ hT.le (by decide)
  have hgrid : gridConstant k * A * (2*T)^4 ≤ W.length := by
    calc
      _ = (16 * gridConstant k * A) * T^4 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hbudget (by positivity)).trans hlen
  have hseedLen (i j : ↥S) : ((i.val.2*j.val.2 : ℕ) : ℝ) * A ≤ W.length := by
    have hpp := mul_le_mul (hprime i).2.2.le (hprime j).2.2.le
      (prime_pos_real (hprime j)).le (by linarith : 0 ≤ 2*T)
    rw [Nat.cast_mul]
    calc
      _ ≤ (2*T)*(2*T)*A := mul_le_mul_of_nonneg_right hpp (by linarith)
      _ = 4*A*T^2 := by ring
      _ ≤ (16*gridConstant k*A)*T^4 := by
        gcongr
        linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_right hbudget (by positivity)).trans hlen
  have hn (a : ↥S) : ¬ UnitGridObstruction X b (W.trajectory a.val.1) (window W a.val.1) A :=
    fun ho => hN a.val a.property (obstruction_mono hAP ho)
  let L := S.image Prod.snd
  have hJpos : 0 < J := by
    have ha' : anchor.val ∈ S.filter (fun x => x.2 = anchor.val.2) :=
      Finset.mem_filter.mpr ⟨anchor.property,rfl⟩
    exact (Finset.card_pos.mpr ⟨_,ha'⟩).trans_le (hJ _)
  have hlabels : P^C ≤ (L.card : ℝ) := by
    have hb' : (S.card : ℝ) ≤ (J : ℝ) * (L.card : ℝ) := by exact_mod_cast labels_bound hJ
    exact le_of_mul_le_mul_left (hsize.trans hb') (by exact_mod_cast hJpos)
  let Z : Set (N.Algebra →ₗ[ℝ] ℝ) := {χ | CharacterHeightAtMost b χ A}
  obtain ⟨hZ,hZcard⟩ := SpGridtests.characterCount b A hA
  let Q := hZ.toFinset
  have hQ : (Q.card : ℝ) ≤ P^f := by
    have hbound : 2*A ≤ P^(e*s+1) := by
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hA' (by norm_num : (0:ℝ) ≤ 2),
        mul_le_mul_of_nonneg_left (show 2 ≤ P by linarith) (show 0 ≤ P^(e*s) by positivity)]
    have hqc : (Q.card : ℝ) ≤ (2*A)^(4*d) := by
      simpa only [Q, ← Set.ncard_eq_toFinset_card Z hZ] using hZcard
    have hqpow := pow_le_pow_left₀ (show 0 ≤ 2*A by positivity) hbound (4*d)
    rw [← pow_mul] at hqpow
    exact hqc.trans hqpow
  let n := 2*Q.card+1
  have hnL : 2*n ≤ L.card := by
    have hp3 : 8 ≤ P^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hP 3]
    have hp0 : 1 ≤ P^f := one_le_pow₀ hP₁
    have hlarge : 8*P^f ≤ P^C := by
      calc
        _ ≤ P^f * P^3 := by rw [mul_comm 8]; gcongr
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hP₁ (by omega)
    exact_mod_cast (show (2*n : ℕ) ≤ (L.card : ℝ) by
      push_cast [n]
      linarith [hlarge.trans hlabels])
  obtain ⟨pair⟩ : Nonempty ((Bool × Fin n) ↪ ↥L) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hnL)
  have hrep (p : ↥L) : ∃ a : ↥S, a.val.2 = p.val := by
    obtain ⟨a,ha,hp⟩ := Finset.mem_image.mp p.property
    exact ⟨⟨a,ha⟩,hp⟩
  choose repr hre using hrep
  let member (u : Bool × Fin n) := repr (pair u)
  let label (u : Bool × Fin n) := (member u).val.2
  have hinj : Function.Injective label := by
    intro i j h
    apply pair.injective
    apply Subtype.ext
    simpa only [label, member, hre] using h
  have hseed (i : Fin n) := paired_fits hHp (hc X Λ b H D hmodel) hBd
    (fun a m hm' K hK hgrid' hlen' =>
      hs s le_rfl X Λ b H B (window W a.1) m K (W.trajectory a.1)
        hmodel hB hm' hK (W.adapted _) (fun z _ => hgrid' z) hlen')
    (hrel (member (false,i)) (member (true,i)))
    (fun h => by cases congrArg Prod.fst (hinj h))
    (hseedLen (member (false,i)) (member (true,i)))
  let bad (i : Fin n) (p : ℕ) :=
    ∃ hp : p ∈ L, GridObstruction X b (W.trajectory (repr ⟨p,hp⟩).val.1)
      (window W (repr ⟨p,hp⟩).val.1) A (label (false,i) * label (true,i))
  have hb (p) (hp : p ∈ L) : (Finset.univ.filter fun i => bad i p).card ≤ Q.card := by
    have hq := bad_count label hinj (fun u => hprime (member u)) (by linarith)
      (hn (repr ⟨p,hp⟩)) hgrid Q (fun χ hχ => hZ.mem_toFinset.mpr hχ)
    convert hq using 2
    ext i
    simp [bad, hp]
  obtain ⟨i,hi⟩ := many_good (m := n) (q := Q.card) L bad
    (by dsimp [n]; omega) (by dsimp [n]; omega) (fun p hp => by
      convert hb p hp using 2
      ext j
      simp)
  obtain ⟨β,hβ,hβfit⟩ := hseed i
  let G := L.filter fun p => ¬ bad i p
  have hgfit (p : ℕ) (hp : p ∈ G) :
      ∃ a : ↥S, a.val.2 = p ∧ GridFit W b Λ (H^c*D) β a.val 1 := by
    obtain ⟨hpL,hgood⟩ := Finset.mem_filter.mp hp
    let a := repr ⟨p,hpL⟩
    refine ⟨a,hre _,(hβfit a.val (hrel _ _) (hrel _ _)).resolve_right ?_⟩
    exact fun ho => hgood ⟨hpL,ho⟩
  have hmergeb : (H*B)^m ≤ P^(e*m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hHB _
  have hbudget' : 2 * (H*B)^m < P^C := by
    calc
      _ ≤ 2*P^(e*m) := by gcongr
      _ < P^(e*m+1) := by rw [pow_succ, mul_comm]; gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by omega)
  have hgoodcard : (H*B)^(m : ℝ) < (G.card : ℝ) := by
    rw [Real.rpow_natCast]
    have hcount : L.card ≤ 2*G.card := by
      dsimp [G]
      convert hi using 3
      ext p
      simp
    have hi' : (L.card : ℝ) ≤ 2*(G.card : ℝ) := by exact_mod_cast hcount
    linarith [hbudget'.trans_le hlabels]
  have hgoodlen : (H*B)^(m : ℝ)*T^2 ≤ W.length := by
    rw [Real.rpow_natCast]
    exact (mul_le_mul (by linarith [hbudget']) hT2 (by positivity) (by positivity)).trans hlen
  apply normalize_family hHp hDp (fun L => hc X Λ b H L hmodel) hβ _ hcl anchor
  intro a ha
  apply merged_fit hB hB3 G _ (m : ℝ) _ hgoodcard hgoodlen
  · intro p hp
    obtain ⟨j,hj,hf⟩ := hgfit p hp
    refine ⟨hj ▸ hprime j, hj ▸ transfer_fit hHp hDp (fun L => hc X Λ b H L hmodel)
      hf (hrel j (⟨a,ha⟩ : ↥S))⟩
  · intro E γ hdata
    dsimp only
    intro hbound
    exact hm₀ (m : ℝ) hm X Λ b H B T (window W a.1) G
      (dilate (a.2 : ℝ) β) (W.trajectory a.1) E γ hmodel (by linarith) (by linarith)
      W.length_pos (adapted_dilate _ hβ) (W.adapted _) hdata hbound

end

end LocalUniformity.SpecifiedRoot
