import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.EdgeError
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpecifiedRoot

namespace LocalUniformity.EdgeError

open GridDSpec SpRelationSpec DiamSpec EdgeErrorSpec
open FilteredNilmanifold (dilate)
open private grid_mul grid_inv grid_multiple grid_scale from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolynomialCRT
open private adapted_dilate grid_dilate prime_pos_real error_bound obstruction_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpecifiedRoot
open private diameter_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam

noncomputable section
universe u v w

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {Λ : Subgroup N.G} {V : Type w} {b : Module.Basis (Fin d) ℝ N.Algebra}
  {W : WindowFamily X.toFilteredLieGroup V} {H T D : ℝ}

local notation "Fil" => X.toFilteredLieGroup

private theorem divide_pos (y : V) {s : ℝ} (hs : 0 < s) :
    0 < ((window W y).divide s).length :=
  div_pos W.length_pos hs

/-- A comparison transports a bounded construction between windows in
possibly different arguments. -/
private theorem move_error {i j : V × ℕ} {s t : ℝ} {n : ℕ} {E : ℝ → N.G}
    (hs : 0 < s) (ht : 0 < t) (hi : PrimeInBand T i.2) (hj : PrimeInBand T j.2)
    (hgap : |(i.2 : ℝ) * position W i.1 - (j.2 : ℝ) * position W j.1| ≤ D * T)
    (hH : 2 ≤ H) (hD : 0 ≤ D)
    (he : ErrorConstruction Fil b H D n ((window W i.1).divide s) E) :
    ErrorConstruction Fil b H D (n + 1) ((window W j.1).divide t)
      (fun z => E (((j.2 : ℝ) / i.2 * t / s) * z)) := by
  have hi0 := prime_pos_real hi
  have hj0 := prime_pos_real hj
  have hw := W.length_pos
  let a := (j.2 : ℝ) / i.2 * t / s
  have hslope : a * ((window W j.1).divide t).length /
      ((window W i.1).divide s).length = (j.2 : ℝ) / i.2 := by
    change a * (W.length / t) / (W.length / s) = _
    dsimp [a]
    field_simp [hs.ne', ht.ne', hw.ne', hi0.ne']
  have hshift : (a * ((window W j.1).divide t).v + 0 -
      ((window W i.1).divide s).v) / ((window W i.1).divide s).length =
      ((j.2 : ℝ) * position W j.1 - (i.2 : ℝ) * position W i.1) / i.2 := by
    change (a * (W.left j.1 / t) + 0 - W.left i.1 / s) / (W.length / s) = _
    dsimp [a, position]
    field_simp [hs.ne', ht.ne', hw.ne', hi0.ne']
    ring
  simpa only [add_zero] using
    (ErrorConstruction.affine (a := a) (β := 0) he (divide_pos j.1 ht)
      (by
        rw [hslope, abs_of_pos (div_pos hj0 hi0), div_le_iff₀ hi0]
        calc
          (j.2 : ℝ) ≤ 2 * T := hj.2.2.le
          _ ≤ 2 * (i.2 : ℝ) := by linarith [hi.2.1]
          _ ≤ H * (i.2 : ℝ) := mul_le_mul_of_nonneg_right hH hi0.le)
      (by
        rw [hshift, abs_div, abs_of_pos hi0, abs_sub_comm, div_le_iff₀ hi0]
        calc
          _ ≤ D * T := hgap
          _ ≤ D * (i.2 : ℝ) := mul_le_mul_of_nonneg_left hi.2.1 hD
          _ ≤ H * D * (i.2 : ℝ) := mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left hD (by linarith)) hi0.le))

private theorem matched_comparison {x y : V} {p q ℓ r : ℕ}
    {Ee γe βx βy : ℝ → N.G} {Sx Sy : Finset (V × ℕ)}
    (hH : 2 ≤ H) (hD : 0 ≤ D)
    (hedge : Comparison W b Λ T D (x, p) (y, q) Ee γe)
    (hcx : IsCluster W b Λ T D Sx) (hcy : IsCluster W b Λ T D Sy)
    (hx : (x, ℓ) ∈ Sx) (hy : (y, ℓ) ∈ Sy)
    (hm : HasMatch W b Λ T D Sx Sy p q r βx βy) :
    PrimeInBand T r ∧
    ∃ U ρ : ℝ → N.G,
      ErrorConstruction Fil b H D 8 ((window W y).divide ((p : ℝ) / ℓ)) U ∧
      X.OnGrid (r : ℝ) Λ ρ ∧
      ∀ t, dilate (q : ℝ) βx t = U t * dilate (p : ℝ) βy t * ρ t := by
  obtain ⟨x', y', hx', hy', A, B, E, a, b', c, hA, hB, ha, hb, hax, hby, he⟩ := hm
  obtain ⟨E₁, γ₁, hxrel⟩ := hcx.2 _ hx' _ hx
  obtain ⟨E₂, γ₂, hyrel⟩ := hcy.2 _ hy' _ hy
  have hp := prime_pos_real hedge.1
  have hq := prime_pos_real hedge.2.1
  have hr := prime_pos_real hxrel.1
  have hℓ := prime_pos_real hxrel.2.1
  have hs := div_pos hp hℓ
  have hAx := move_error (t := 1) zero_lt_one zero_lt_one hxrel.1 hxrel.2.1
    hxrel.2.2.1 hH hD (ErrorConstruction.input (by simpa [ShortInterval.divide] using hA))
  have hEx := move_error (t := 1) hq zero_lt_one hxrel.1 hxrel.2.1 hxrel.2.2.1
    hH hD (ErrorConstruction.input he.2.2.2.2.2.1)
  have hAy := move_error zero_lt_one hs hedge.1 hedge.2.1 hedge.2.2.1 hH hD hAx
  have hEy := move_error zero_lt_one hs hedge.1 hedge.2.1 hedge.2.2.1 hH hD hEx
  have hBy := move_error zero_lt_one hs hyrel.1 hyrel.2.1 hyrel.2.2.1
    hH hD (ErrorConstruction.input (by simpa [ShortInterval.divide] using hB))
  have hA' (t : ℝ) :
      ((ℓ : ℝ) / r * 1 / 1) * (((q : ℝ) / p * ((p : ℝ) / ℓ) / 1) * t) =
        ((q : ℝ) / r) * t := by field_simp [hp.ne', hℓ.ne', hr.ne']
  have hE' (t : ℝ) :
      ((ℓ : ℝ) / r * 1 / q) * (((q : ℝ) / p * ((p : ℝ) / ℓ) / 1) * t) =
        (1 / (r : ℝ)) * t := by field_simp [hp.ne', hq.ne', hℓ.ne', hr.ne']
  have hB' (t : ℝ) :
      ((ℓ : ℝ) / r * ((p : ℝ) / ℓ) / 1) * t = ((p : ℝ) / r) * t := by
    field_simp [hℓ.ne', hr.ne']
  let U : ℝ → N.G := fun t => A (((q : ℝ) / r) * t) * E ((1 / (r : ℝ)) * t) *
    (B (((p : ℝ) / r) * t))⁻¹
  let ρ := (dilate ((p : ℝ) / r) b')⁻¹ * dilate (1 / (r : ℝ)) c * dilate ((q : ℝ) / r) a
  have hU : ErrorConstruction Fil b H D 8 ((window W y).divide ((p : ℝ) / ℓ)) U := by
    simpa only [U, hA', hE', hB'] using
      ErrorConstruction.mul (ErrorConstruction.mul hAy hEy) (ErrorConstruction.inv hBy)
  have hscaled {f : ℝ → N.G} (m : ℕ) (hm : 0 < m) (hf : X.OnGrid 1 Λ f) :
      X.OnGrid (r : ℝ) Λ (dilate ((m : ℝ) / r) f) := by
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    apply grid_dilate (div_ne_zero hm'.ne' hr.ne')
    rw [div_mul_cancel₀ _ hr.ne']
    simpa only [one_mul] using grid_multiple m hf
  refine ⟨hxrel.1, U, ρ, hU, ?_, ?_⟩
  · exact grid_mul (grid_mul (grid_inv (hscaled p hedge.1.1.pos hb))
      (by simpa only [Nat.cast_one] using hscaled 1 Nat.one_pos he.2.2.2.2.1)) (hscaled q hedge.2.1.1.pos ha)
  · intro t
    have h1 := hax (((q : ℝ) / r) * t)
    have h2 := hby (((p : ℝ) / r) * t)
    have h3 := he.2.2.2.1 ((1 / (r : ℝ)) * t)
    simp only [dilate] at h1 h2 h3 ⊢
    rw [show (r : ℝ) * ((q : ℝ) / r * t) = (q : ℝ) * t by field_simp [hr.ne']] at h1
    rw [show (r : ℝ) * ((p : ℝ) / r * t) = (p : ℝ) * t by field_simp [hr.ne']] at h2
    rw [show (q : ℝ) * (1 / (r : ℝ) * t) = (q : ℝ) / r * t by ring,
        show (p : ℝ) * (1 / (r : ℝ) * t) = (p : ℝ) / r * t by ring] at h3
    rw [h1, h2, h3]
    simp only [U, ρ, Pi.mul_apply, Pi.inv_apply, dilate]
    group

/-- Rescaling the merged error back to the terminal edge window preserves
its normalized argument. The original prescribed inverse is bounded there. -/
private theorem stabilizer_error {y : V} {p ℓ : ℕ} {E U : ℝ → N.G}
    (hp : 0 < (p : ℝ)) (hℓ : 0 < (ℓ : ℝ)) (hH : 2 ≤ H) (hD : 0 ≤ D)
    (he : HasDiameter Fil b ((window W y).divide (p : ℝ)) D (fun t => (E t)⁻¹))
    (hu : ErrorConstruction Fil b H D 8 ((window W y).divide ((p : ℝ) / ℓ)) U) :
    ErrorConstruction Fil b H D 10 ((window W y).divide (p : ℝ))
      (fun t => (E t)⁻¹ * U ((ℓ : ℝ) * t)) := by
  have hw := W.length_pos
  have hslope : (ℓ : ℝ) * ((window W y).divide (p : ℝ)).length /
      ((window W y).divide ((p : ℝ) / ℓ)).length = 1 := by
    change (ℓ : ℝ) * (W.length / p) / (W.length / ((p : ℝ) / ℓ)) = 1
    field_simp [hp.ne', hℓ.ne', hw.ne']
  have hshift : (ℓ : ℝ) * ((window W y).divide (p : ℝ)).v + 0 -
      ((window W y).divide ((p : ℝ) / ℓ)).v = 0 := by
    change (ℓ : ℝ) * (W.left y / p) + 0 - W.left y / ((p : ℝ) / ℓ) = 0
    field_simp [hp.ne', hℓ.ne']
    ring
  have h := ErrorConstruction.affine (a := (ℓ : ℝ)) (β := 0) hu (divide_pos y hp)
    (by rw [hslope, abs_one]; linarith)
    (by rw [hshift, zero_div, abs_zero]; exact mul_nonneg (by linarith) hD)
  simpa only [add_zero] using ErrorConstruction.mul (ErrorConstruction.input he) h

private theorem anchor_grid {S : Finset (V × ℕ)} {a : ↥S} {x : V} {ℓ : ℕ}
    {β : ℝ → N.G} {L : ℝ} (ha : a.val = (x, ℓ)) (h : IsRootAt W b Λ L S a β) :
    ∃ α : ℝ → N.G, X.OnGrid 1 Λ α ∧ ∀ t, dilate (ℓ : ℝ) β t = W.trajectory x t * α t := by
  obtain ⟨_, E, δ, hE, hh⟩ := h
  refine ⟨δ a, (hh a).2.1, fun t => ?_⟩
  simpa only [ha, hE, one_mul] using (hh a).1 t

private theorem integral_dilate {f : ℝ → N.G} (p : ℕ) (hp : 0 < p)
    (hf : X.OnGrid 1 Λ f) : X.OnGrid 1 Λ (dilate (p : ℝ) f) := by
  apply grid_dilate (by exact_mod_cast hp.ne')
  simpa only [one_mul, mul_one] using grid_multiple p hf

private theorem anchor_conjugation {x y : V} {p q ℓ : ℕ}
    {Ee γe βx βy αx αy U ρ : ℝ → N.G}
    (hedge : Comparison W b Λ T D (x, p) (y, q) Ee γe)
    (hx : ∀ t, dilate (ℓ : ℝ) βx t = W.trajectory x t * αx t)
    (hy : ∀ t, dilate (ℓ : ℝ) βy t = W.trajectory y t * αy t)
    (hm : ∀ t, dilate (q : ℝ) βx t = U t * dilate (p : ℝ) βy t * ρ t)
    (t : ℝ) :
    let g := dilate (p : ℝ) (W.trajectory y) t
    g⁻¹ * ((Ee t)⁻¹ * U ((ℓ : ℝ) * t)) * g =
      γe t * dilate (q : ℝ) αx t * (dilate (ℓ : ℝ) ρ t)⁻¹ *
        (dilate (p : ℝ) αy t)⁻¹ := by
  have h := hm ((ℓ : ℝ) * t)
  have hex := hedge.2.2.2.1 t
  simp only [dilate] at h hex hx hy ⊢
  rw [show (q : ℝ) * ((ℓ : ℝ) * t) = (ℓ : ℝ) * ((q : ℝ) * t) by ring,
      show (p : ℝ) * ((ℓ : ℝ) * t) = (ℓ : ℝ) * ((p : ℝ) * t) by ring,
      hx, hy, hex] at h
  calc
    _ = ((W.trajectory y ((p : ℝ) * t))⁻¹ * (Ee t)⁻¹) *
        (U ((ℓ : ℝ) * t) * (W.trajectory y ((p : ℝ) * t) * αy ((p : ℝ) * t)) *
          ρ ((ℓ : ℝ) * t)) *
        (ρ ((ℓ : ℝ) * t))⁻¹ * (αy ((p : ℝ) * t))⁻¹ := by group
    _ = _ := by rw [← h]; group

private theorem exceptional_primes {y : V} {A : ℝ} (hT : 0 < T) (hA : 1 ≤ A)
    (hL : gridConstant k * A * (2 * T) ^ 2 ≤ W.length)
    (hN : ¬ UnitGridObstruction X b (W.trajectory y) (window W y) A) :
    ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ (2 * A) ^ (4 * d) ∧
      ∀ p, p ∈ bad ↔ PrimeInBand T p ∧
        UnitGridObstruction X b (dilate (p : ℝ) (W.trajectory y)) ((window W y).divide p) A := by
  classical
  obtain ⟨bound, hbound⟩ := exists_nat_gt (2 * T)
  let bad := (Finset.range bound).filter fun p => PrimeInBand T p ∧
    UnitGridObstruction X b (dilate (p : ℝ) (W.trajectory y)) ((window W y).divide p) A
  have hb p : p ∈ bad ↔ PrimeInBand T p ∧
      UnitGridObstruction X b (dilate (p : ℝ) (W.trajectory y)) ((window W y).divide p) A := by
    refine ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast hp.1.2.2.trans hbound), hp⟩
  have hobstruction (p : bad) :
      ∃ χ, ObstructionFor X b (W.trajectory y) (window W y) A p.val χ := by
    obtain ⟨hp, χ, hχ⟩ := (hb p.val).1 p.property
    exact ⟨χ, SpGridtests.dilatedObstruction p.val χ hp.1.pos (W.adapted y) hχ⟩
  choose χ hχ using hobstruction
  let Q : Set (N.Algebra →ₗ[ℝ] ℝ) := {ψ | CharacterHeightAtMost b ψ A}
  obtain ⟨hfinite, hcount⟩ := SpGridtests.characterCount b A hA
  let assign (p : bad) : Q := ⟨χ p, (hχ p).2.2.2.2.2.2.2.1⟩
  have hinj : Function.Injective assign := by
    intro p q heq
    have hsame : χ p = χ q := congrArg Subtype.val heq
    exact Subtype.ext (SpGridtests.uniqueBadPrime T (χ p) hT hL hN p.val q.val
      ((hb _).1 p.property).1 ((hb _).1 q.property).1 (hχ p) (hsame ▸ hχ q))
  let : Finite Q := hfinite
  have hcard : bad.card ≤ Q.ncard := by
    simpa using Nat.card_le_card_of_injective assign hinj
  exact ⟨bad, (by exact_mod_cast hcard : (bad.card : ℝ) ≤ (Q.ncard : ℝ)).trans hcount, hb⟩

theorem preservingEdgeError : EdgeErrorSpec.preservingEdgeErrorStatement.{u,v,w} := by
  classical
  intro k d
  obtain ⟨c, hc⟩ := Diam.fixedOperations_controlledModel.{u,v} k d
  obtain ⟨s, hs⟩ := GridStabilizer.stabilizer.{u,v} k d
  obtain ⟨m₀, _, hm₀⟩ := GridMerge.merge.{u,v} k d
  obtain ⟨m, hm⟩ := exists_nat_ge m₀
  obtain ⟨z, hz⟩ := pow_unbounded_of_one_lt (4 * gridConstant k) (show (1 : ℝ) < 4 by norm_num)
  let u₀ := (k + 1) * k
  let e := (10 * c + 1) * u₀ + 2
  refine ⟨max (e*s+z) (e*m+1), (e*s+1)*(4*d), ?_⟩
  intro C hC N V X Λ b W H T D hmodel hT hD hlen y hN
  by_cases hT₁ : 1 ≤ T
  swap
  · refine ⟨∅, by simp; exact pow_nonneg (mul_nonneg (by linarith [hmodel.1]) (by linarith)) _, by simp, ?_⟩
    intro x p q ℓ Ee γe βx βy Sx Sy ax ay Dx Dy labels _ he
    have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast he.1.1.two_le
    linarith [he.1.2.2]
  let P := H * D
  have hH := hmodel.1
  have hP : 4 ≤ P := by dsimp [P]; nlinarith
  have hP₁ : 1 ≤ P := by linarith
  have hPH : H ≤ P := by dsimp [P]; nlinarith
  have hPD : D ≤ P := by dsimp [P]; nlinarith
  have hpow (n : ℕ) : H ^ n * D ≤ P ^ (n+1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) hPH _) hPD (by linarith) (by positivity)
  let B := max 2 ((H ^ (10*c) * D) ^ u₀)
  have hB : 2 ≤ B := le_max_left ..
  have hBd : (H ^ (10*c) * D) ^ u₀ ≤ B := le_max_right ..
  have hHB : H * B ≤ P ^ e := by
    have hb' : B ≤ P ^ ((10*c+1)*u₀+1) := by
      apply max_le
      · exact (by linarith : 2 ≤ P).trans (by
          simpa only [pow_one] using
            pow_le_pow_right₀ hP₁ (show 1 ≤ (10*c+1)*u₀+1 by omega))
      · rw [pow_succ, pow_mul P (10*c+1) u₀]
        exact (pow_le_pow_left₀ (by positivity) (hpow _) _).trans
          (le_mul_of_one_le_right (by positivity) hP₁)
    have h := mul_le_mul hPH hb' (by linarith) (by positivity)
    rw [← pow_succ'] at h
    exact h
  let A := (H * B) ^ s
  have hA : 1 ≤ A := one_le_pow₀ (by nlinarith)
  have hA' : A ≤ P ^ (e*s) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hHB _
  have hGC : 16 ≤ gridConstant k := le_max_left ..
  have hbudget : 4 * gridConstant k * A ≤ P ^ C := by
    have hz' := hz.le.trans (pow_le_pow_left₀ (by norm_num) hP z)
    calc
      _ ≤ P ^ z * P ^ (e*s) := mul_le_mul hz' hA' (by linarith) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hP₁ (by omega)
  have hAP : A ≤ P ^ C := (le_mul_of_one_le_left (by linarith) (by linarith)).trans hbudget
  have hT2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT₁ (by decide)
  have hgrid : gridConstant k * A * (2*T)^2 ≤ W.length := by
    calc
      _ = (4 * gridConstant k * A) * T ^ 2 := by ring
      _ ≤ P ^ C * T ^ 4 := mul_le_mul hbudget hT2 (by positivity) (by positivity)
      _ ≤ _ := hlen
  have hnon : ¬ UnitGridObstruction X b (W.trajectory y) (window W y) A :=
    fun h => hN (obstruction_mono hAP h)
  obtain ⟨bad, hbad, hb⟩ := exceptional_primes hT hA hgrid hnon
  have hbad' : (bad.card : ℝ) ≤ P ^ ((e*s+1)*(4*d)) := by
    apply hbad.trans
    rw [pow_mul P (e*s+1) (4*d), pow_succ' P (e*s)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (show (2 : ℝ) ≤ P by linarith) hA' (by positivity)
      (by linarith)) _
  refine ⟨bad, hbad', fun p hp => ((hb p).1 hp).1, ?_⟩
  intro x p q ℓ Ee γe βx βy Sx Sy ax ay Dx Dy labels hnot hed hcx hcy hx hy hβx hβy hcard hmatch
  have hax : (x, ℓ) ∈ Sx := hx ▸ ax.property
  have hay : (y, ℓ) ∈ Sy := hy ▸ ay.property
  obtain ⟨F₀, δ₀, hanchor⟩ := hcy.2 _ hay _ hay
  have hp := prime_pos_real hed.1
  have hℓ := prime_pos_real hanchor.1
  let J := (window W y).divide ((p : ℝ) / ℓ)
  have hJ := divide_pos (W := W) y (div_pos hp hℓ)
  have hhalf : W.length / 2 ≤ J.length := by
    have hdil : (p : ℝ) / ℓ ≤ 2 := (div_le_iff₀ hℓ).2 (by linarith [hed.1.2.2, hanchor.1.2.1])
    exact div_le_div_of_nonneg_left W.length_pos.le (div_pos hp hℓ) hdil
  have hmatch' r (hr : r ∈ labels) :=
    (matched_comparison hH (by linarith : 0 ≤ D) hed hcx hcy hax hay (hmatch r hr)).2
  choose U ρ hU hρ hcomp using hmatch'
  let U' r := if hr : r ∈ labels then U r hr else 1
  let ρ' r := if hr : r ∈ labels then ρ r hr else 1
  have hdata r (hr : r ∈ labels) :
      PrimeInBand T r ∧ X.IsAdapted (U' r) ∧ GridMergeSpec.ErrorBound k b J B (U' r) ∧
      X.OnGrid (r : ℝ) Λ (ρ' r) ∧
      ∀ t, dilate (q : ℝ) βx t = U' r t * dilate (p : ℝ) βy t * ρ' r t := by
    simp only [U', ρ', dite_eq_left hr]
    have hd := hc X Λ b H D hmodel _ _ _ (hU r hr)
    have hdiam : H ^ (c*8) * D ≤ H ^ (10*c) * D := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply pow_le_pow_right₀ (by linarith)
      omega
    obtain ⟨v, hv, hq⟩ := error_bound (diameter_mono hdiam hd)
    exact ⟨(matched_comparison hH (by linarith) hed hcx hcy hax hay (hmatch r hr)).1,
      hd.2.2.2.1, ⟨v, fun j i => (hv j i).trans hBd, hq⟩, hρ r hr, hcomp r hr⟩
  have hEm : (H * B) ^ m ≤ P ^ (e*m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hHB _
  have heC : e*m+1 ≤ C := (le_max_right _ _).trans hC
  have hroom : 2 * ((H * B) ^ m * T ^ 2) ≤ W.length := by
    calc
      _ = (2 * (H * B) ^ m) * T ^ 2 := by ring
      _ ≤ (P * P ^ (e*m)) * T ^ 4 :=
        mul_le_mul (mul_le_mul (show (2 : ℝ) ≤ P by linarith) hEm (by positivity) (by positivity))
          hT2 (by positivity) (by positivity)
      _ = P ^ (e*m+1) * T ^ 4 := by rw [pow_succ' P (e*m)]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ heC) (by positivity)).trans hlen
  have hrpow : (H * max 1 B) ^ (m : ℝ) = (H * B) ^ m := by
    rw [max_eq_right (by linarith), Real.rpow_natCast]
  obtain ⟨r, hr, hρr'⟩ := hm₀ (m : ℝ) hm X Λ b H B T J labels
    (dilate (q : ℝ) βx) (dilate (p : ℝ) βy) U' ρ' hmodel (by linarith) hT hJ
    (adapted_dilate _ hβx.1) (adapted_dilate _ hβy.1) hdata (Or.inl (by
      rw [hrpow]
      exact ⟨(hEm.trans (pow_le_pow_right₀ hP₁ (by omega))).trans_lt hcard,
        (by linarith : (H * B) ^ m * T ^ 2 ≤ W.length / 2) |>.trans hhalf⟩))
  have hρr : X.OnGrid 1 Λ (ρ r hr) := by simpa only [ρ', dite_eq_left hr] using hρr'
  let K : ℝ → N.G := fun t => (Ee t)⁻¹ * U r hr ((ℓ : ℝ) * t)
  let I := (window W y).divide (p : ℝ)
  have hkConstruction : ErrorConstruction X.toFilteredLieGroup b H D 10 I K :=
    stabilizer_error hp hℓ hH (by linarith) hed.2.2.2.2.2.2 (hU r hr)
  have hdK : HasDiameter X.toFilteredLieGroup b I (H ^ (10*c) * D) K := by
    simpa only [Nat.mul_comm c 10] using hc X Λ b H D hmodel _ _ _ hkConstruction
  have hcoeff i : NewtonGridSpec.NormalizedCoefficientBound k I.v I.length B
      (fun t => b.repr (N.log (K t)) i) := by
    obtain ⟨v, hv, hc'⟩ := Diam.smoothness I (H ^ (10*c) * D) K hdK i
    exact ⟨v, hv, fun j hj => (hc' j hj).trans hBd⟩
  obtain ⟨αx, hαx, hαxeq⟩ := anchor_grid hx hβx
  obtain ⟨αy, hαy, hαyeq⟩ := anchor_grid hy hβy
  let g := dilate (p : ℝ) (W.trajectory y)
  have hsamp (n : ℤ) (_ : (1 : ℝ) * n ∈ I.points) :
      (g ((1 : ℝ) * n))⁻¹ * K ((1 : ℝ) * n) * g ((1 : ℝ) * n) ∈ Λ := by
    have heq := anchor_conjugation hed hαxeq hαyeq (hcomp r hr) ((1 : ℝ) * n)
    change (g ((1 : ℝ) * n))⁻¹ * K ((1 : ℝ) * n) * g ((1 : ℝ) * n) = _ at heq
    rw [heq]
    exact Λ.mul_mem (Λ.mul_mem (Λ.mul_mem (hed.2.2.2.2.1.2 n)
      ((integral_dilate q hed.2.1.1.pos hαx).2 n))
      (Λ.inv_mem ((integral_dilate ℓ hanchor.1.1.pos hρr).2 n)))
      (Λ.inv_mem ((integral_dilate p hed.1.1.pos hαy).2 n))
  have hstabLen : A ≤ I.length := by
    have hAT : A * (p : ℝ) ≤ W.length := by
      calc
        _ ≤ A * (2*T) := mul_le_mul_of_nonneg_left hed.1.2.2.le (by positivity)
        _ ≤ gridConstant k * A * (2*T)^2 := by
          have ht' : 1 ≤ 2*T := by linarith
          have hle : 2*T ≤ (2*T)^2 := by nlinarith
          calc
            _ ≤ A * (2*T)^2 := mul_le_mul_of_nonneg_left hle (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left (by positivity) (show 1 ≤ gridConstant k by linarith))
              (by positivity)
        _ ≤ W.length := hgrid
    exact (le_div_iff₀ hp).2 hAT
  rcases hs s le_rfl X Λ b H B I 1 K g hmodel hB Nat.one_pos hcoeff
    (adapted_dilate _ (W.adapted y)) (by simpa only [Nat.cast_one] using hsamp)
    (by simpa only [Nat.cast_one, one_mul] using hstabLen)
    with ⟨z, hz, hzK⟩ | hob
  · let σ := dilate (1 / (ℓ : ℝ)) K
    have hσ : X.OnGrid 1 Λ σ := ⟨adapted_dilate _ hdK.2.2.2.1, fun n => by
      change K _ ∈ Λ
      rw [hzK]
      exact hz.1⟩
    refine ⟨σ * ρ r hr, grid_mul hσ hρr, fun t => ?_⟩
    have ht : (ℓ : ℝ) * (t / (ℓ : ℝ)) = t := by field_simp [hℓ.ne']
    have he := hzK (t / (ℓ : ℝ))
    change (Ee (t / (ℓ : ℝ)))⁻¹ * U r hr ((ℓ : ℝ) * (t / (ℓ : ℝ))) = z at he
    rw [ht] at he
    have hu : U r hr t = Ee (t / (ℓ : ℝ)) * z := by
      rw [← he]
      group
    rw [hcomp r hr t, hu]
    simp only [Pi.mul_apply, σ, dilate, hzK]
    have hcomm := Subgroup.mem_center_iff.mp hz.2 (βy ((p : ℝ) * t))
    rw [mul_assoc (Ee (t / (ℓ : ℝ))) z, hcomm.symm]
    simp only [mul_assoc]
  · exact (hnot ((hb p).2 ⟨hed.1, hob⟩)).elim

end

end LocalUniformity.EdgeError
