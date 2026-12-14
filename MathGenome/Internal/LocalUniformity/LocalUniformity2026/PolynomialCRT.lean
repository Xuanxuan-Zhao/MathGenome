import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PolynomialCRT
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.NewtonGrids
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Group
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.PolynomialCRT

open BchSpec NewtonGridSpec PolynomialCRTSpec

open private lowerCentral_trivial wordPrefix prefix_succ prefix_adapted prefix_grid_mem factor
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
open private idealProjection quotient_cutoff law_of_lie_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

noncomputable section

universe u v

variable {N : NilpotentLieGroup.{u,v}} {k : ℕ} {F : FilteredLieGroup N k}
variable {Γ : Subgroup N.G}

private theorem grid_one (F : FilteredLieGroup N k) (Γ : Subgroup N.G) (r : ℝ) :
    F.OnGrid r Γ 1 :=
  ⟨(Word.adaptedGroup N k F).1, fun _ => Γ.one_mem⟩

private theorem grid_mul {r : ℝ} {g h : ℝ → N.G}
    (hg : F.OnGrid r Γ g) (hh : F.OnGrid r Γ h) : F.OnGrid r Γ (g * h) :=
  ⟨(Word.adaptedGroup N k F).2.1 g h hg.1 hh.1, fun n => Γ.mul_mem (hg.2 n) (hh.2 n)⟩

private theorem grid_inv {r : ℝ} {g : ℝ → N.G}
    (hg : F.OnGrid r Γ g) : F.OnGrid r Γ g⁻¹ :=
  ⟨(Word.adaptedGroup N k F).2.2 g hg.1, fun n => Γ.inv_mem (hg.2 n)⟩

private theorem grid_multiple {r : ℝ} {g : ℝ → N.G} (m : ℕ)
    (hg : F.OnGrid r Γ g) : F.OnGrid (r * (m : ℝ)) Γ g := by
  refine ⟨hg.1, fun n => ?_⟩
  simpa only [Int.cast_mul, Int.cast_natCast, mul_assoc] using hg.2 ((m : ℤ) * n)

private theorem grid_nat_dvd {m n : ℕ} {g : ℝ → N.G}
    (hmn : m ∣ n) (hg : F.OnGrid (m : ℝ) Γ g) : F.OnGrid (n : ℝ) Γ g := by
  obtain ⟨q, rfl⟩ := hmn
  simpa only [Nat.cast_mul] using grid_multiple q hg

private theorem grid_reciprocal_dvd {m n : ℕ} {g : ℝ → N.G}
    (hmn : m ∣ n) (hn : 0 < n) (hg : F.OnGrid ((n : ℝ)⁻¹) Γ g) :
    F.OnGrid ((m : ℝ)⁻¹) Γ g := by
  obtain ⟨q, rfl⟩ := hmn
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mul_pos_left hn).ne'
  rw [Nat.cast_mul] at hg
  simpa only [mul_inv_rev, mul_comm ((q : ℝ)⁻¹), mul_assoc, mul_inv_cancel₀ hq, mul_one]
    using grid_multiple q hg

private theorem grid_scale {g : ℝ → N.G} {s : ℝ} (hs : s ≠ 0) (r : ℝ) :
    F.OnGrid r Γ (fun t => g (s * t)) ↔ F.OnGrid (s * r) Γ g := by
  have affine (a : ℝ) (p : ℝ → N.G) (hp : F.IsAdapted p) :
      F.IsAdapted (fun t => p (a * t)) := by
    simpa only [add_zero] using Word.affine N k F a 0 p hp
  constructor
  · intro h
    have ha : F.IsAdapted g := by
      simpa only [← mul_assoc, mul_inv_cancel₀ hs, one_mul] using affine s⁻¹ _ h.1
    exact ⟨ha, fun n => by simpa only [mul_assoc] using h.2 n⟩
  · intro h
    exact ⟨affine s g h.1, fun n => by simpa only [mul_assoc] using h.2 n⟩

/-- A filtration layer is an ideal since the degree-zero layer is the whole algebra. -/
private def layerIdeal (L : LieFiltration N k) (i : ℕ) : LieIdeal ℝ N.Algebra where
  toSubmodule := (L.layer i).toSubmodule
  lie_mem := by
    intro x y hy
    have hx : x ∈ L.layer 0 := by rw [L.layer_zero]; trivial
    change ⁅x, y⁆ ∈ L.layer i
    simpa only [zero_add] using L.bracket_mem 0 i hx hy

section GradedLayer

variable (L : LieFiltration N k)
variable (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
variable (i : ℕ)

private def project (g : N.G) : N.Algebra ⧸ layerIdeal L (i + 1) :=
  idealProjection (layerIdeal L (i + 1)) (N.log g)

include hL

private theorem log_mem_layer {j : ℕ} {g : N.G} (hg : g ∈ F.layer j) :
    N.log g ∈ L.layer j := by
  change N.log g ∈ (L.layer j : Set N.Algebra)
  rw [hL j]
  change N.exp (N.log g) ∈ F.layer j
  rw [(Bch.diffeomorphism N).2.1]
  exact hg

private theorem project_eq_zero (g : N.G) :
    project L i g = 0 ↔ g ∈ F.layer (i + 1) := by
  change Submodule.Quotient.mk (p := (layerIdeal L (i + 1)).toSubmodule) (N.log g) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change N.log g ∈ (L.layer (i + 1) : Set N.Algebra) ↔ _
  rw [hL (i + 1)]
  change N.exp (N.log g) ∈ F.layer (i + 1) ↔ _
  rw [(Bch.diffeomorphism N).2.1]

/-- Modulo the next layer, a bracket with an element of layer `i` vanishes. -/
private theorem project_mul {g h : N.G} (hg : g ∈ F.layer i) :
    project L i (g * h) = project L i g + project L i h := by
  have hs := lowerCentral_trivial L
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra k = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  let q := idealProjection (layerIdeal L (i + 1))
  change q (N.log (g * h)) = q (N.log g) + q (N.log h)
  rw [Bch.coordinateLaw N k hs,
    BchPolynomial.naturality k k hs' (quotient_cutoff _ hs') q]
  apply law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality
    (quotient_cutoff _ hs')
  rw [← LieHom.map_lie]
  apply (Submodule.Quotient.mk_eq_zero (layerIdeal L (i + 1)).toSubmodule).mpr
  change ⁅N.log g, N.log h⁆ ∈ L.layer (i + 1)
  have hg' := log_mem_layer L hL hg
  have hh₁ : N.log h ∈ L.layer 1 := by rw [L.layer_one]; trivial
  exact L.bracket_mem i 1 hg' hh₁

private theorem project_one : project L i 1 = 0 :=
  (project_eq_zero L hL i 1).2 (F.layer (i + 1)).one_mem

private theorem project_inv {g : N.G} (hg : g ∈ F.layer i) :
    project L i g⁻¹ = -project L i g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← project_mul L hL i ((F.layer i).inv_mem hg), inv_mul_cancel, project_one L hL i]

omit hL in
private theorem project_power (g : N.G) (t : ℝ) :
    project L i (N.realPower g t) = t • project L i g := by
  unfold project NilpotentLieGroup.realPower
  rw [(Bch.diffeomorphism N).1, map_smul]

private def projectedSamples (Γ : Subgroup N.G) : AddSubgroup (N.Algebra ⧸ layerIdeal L (i + 1)) where
  carrier := {y | ∃ g : N.G, g ∈ Γ ∧ g ∈ F.layer i ∧ project L i g = y}
  zero_mem' := ⟨1, Γ.one_mem, (F.layer i).one_mem, project_one L hL i⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, hgi, rfl⟩ ⟨h, hh, hhi, rfl⟩
    exact ⟨g * h, Γ.mul_mem hg hh, (F.layer i).mul_mem hgi hhi, project_mul L hL i hgi⟩
  neg_mem' := by
    rintro _ ⟨g, hg, hgi, rfl⟩
    exact ⟨g⁻¹, Γ.inv_mem hg, (F.layer i).inv_mem hgi, project_inv L hL i hgi⟩

private theorem projected_degree {g : ℝ → N.G} (hg : F.IsAdapted g) :
    HasDegreeAtMost i (fun t => project L i (g t)) := by
  obtain ⟨p, rfl⟩ := hg
  let q := idealProjection (layerIdeal L (i + 1))
  let c (j : ℕ) := if hj : j < k + 1 then q (p.coefficient ⟨j, hj⟩) else 0
  have hc (j : ℕ) (hj : i < j) : c j = 0 := by
    unfold c
    split
    · rename_i hjk
      apply (Submodule.Quotient.mk_eq_zero (layerIdeal L (i + 1)).toSubmodule).mpr
      change p.coefficient ⟨j, hjk⟩ ∈ L.layer (i + 1)
      apply L.decreasing (Nat.succ_le_of_lt hj)
      change p.coefficient ⟨j, hjk⟩ ∈ (L.layer j : Set N.Algebra)
      rw [hL j]
      exact p.mem_layer ⟨j, hjk⟩
    · rfl
  refine ⟨c, fun t => ?_⟩
  change q (N.log (N.exp _)) = _
  rw [(Bch.diffeomorphism N).1, map_sum]
  simp only [map_smul, evalCoefficients]
  have he : (∑ j : Fin (k + 1), t ^ (j : ℕ) • q (p.coefficient j)) =
      ∑ j ∈ Finset.range (k + 1), t ^ j • c j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp only [c, dite_eq_left j.isLt]
  rw [he]
  let S := Finset.range (min k i + 1)
  have h₁ : (∑ j ∈ S, t ^ j • c j) = ∑ j ∈ Finset.range (k + 1), t ^ j • c j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    rw [hc j (by omega), smul_zero]
  have h₂ : (∑ j ∈ S, t ^ j • c j) = ∑ j ∈ Finset.range (i + 1), t ^ j • c j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    have hjk : ¬ j < k + 1 := by omega
    simp only [c, dite_eq_right hjk, smul_zero]
  exact h₁.symm.trans h₂

/-- Lift the Newton coefficients to sampled group elements and take their Taylor word. -/
private theorem lift_projected {r : ℝ} (hr : 0 < r)
    {P : ℝ → N.Algebra ⧸ layerIdeal L (i + 1)} (hP : HasDegreeAtMost i P)
    (hgrid : GridValued (projectedSamples L hL i Γ) r P) :
    ∃ g : ℝ → N.G, F.OnGrid r Γ g ∧ (∀ t, g t ∈ F.layer i) ∧
      ∀ t, project L i (g t) = P t := by
  classical
  obtain ⟨c, hval, hmem⟩ := NewtonGrids.newtonExpansion _ i r P hr.ne' hP
  have hcoeff (j : ℕ) : ∃ x : N.G, x ∈ Γ ∧ x ∈ F.layer i ∧
      (j ≤ i → project L i x = c j) := by
    by_cases hj : j ≤ i
    · obtain ⟨x, hx, hx', he⟩ := hmem.mp hgrid j hj
      exact ⟨x, hx, hx', fun _ => he⟩
    · exact ⟨1, Γ.one_mem, (F.layer i).one_mem, fun h => (hj h).elim⟩
  choose x hx hx' hproj using hcoeff
  have hfactor (m : ℕ) (t : ℝ) : factor r m (x m) t ∈ F.layer i := by
    change Ring.choose (t / r) m • N.log (x m) ∈ F.lieLayer i
    rw [← hL i]
    exact (L.layer i).smul_mem _ (log_mem_layer L hL (hx' m))
  have hlayer (m : ℕ) (t : ℝ) : wordPrefix r x m t ∈ F.layer i := by
    induction m with
    | zero => exact (F.layer i).one_mem
    | succ m ih =>
      rw [prefix_succ]
      exact (F.layer i).mul_mem ih (hfactor m t)
  refine ⟨wordPrefix r x (i + 1), ⟨?_, ?_⟩, hlayer _, ?_⟩
  · exact prefix_adapted Bch.logarithmFiltration Word.adaptedGroup Bch.diffeomorphism F r x
      (i + 1) (fun j hj => F.decreasing (by omega) (hx' j))
  · exact prefix_grid_mem Bch.integerPower hr.ne' Γ x (i + 1) (fun j _ => hx j)
  · intro t
    rw [hval]
    have he (m : ℕ) (hm : m ≤ i + 1) :
        project L i (wordPrefix r x m t) = ∑ j ∈ Finset.range m, Ring.choose (t / r) j • c j := by
      induction m with
      | zero => simpa [wordPrefix] using project_one L hL i
      | succ m ih =>
        rw [prefix_succ, Finset.sum_range_succ]
        rw [project_mul L hL i (hlayer m t), ih (by omega)]
        change _ + project L i (N.realPower _ _) = _
        rw [project_power, hproj m (by omega)]
    exact he (i + 1) le_rfl

private theorem sampled_projection {r : ℝ} {g : ℝ → N.G}
    (hg : F.OnGrid r Γ g) (hi : ∀ t, g t ∈ F.layer i) :
    GridValued (projectedSamples L hL i Γ) r (fun t => project L i (g t)) :=
  fun n => ⟨_, hg.2 n, hi _, rfl⟩

end GradedLayer

private theorem eq_one_of_last_layer {g : ℝ → N.G}
    (hi : ∀ t, g t ∈ F.layer (k + 1)) : g = 1 := by
  funext t
  have ht := hi t
  rwa [F.trivial (k + 1) (by omega), Subgroup.mem_bot] at ht

private theorem gcdGrid_in_layer (F : FilteredLieGroup N k) (Γ : Subgroup N.G)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (i : ℕ) (hi : i ≤ k + 1)
    (g : ℝ → N.G) (hg : ∀ t, g t ∈ F.layer i)
    (hgm : F.OnGrid (m : ℝ) Γ g) (hgn : F.OnGrid (n : ℝ) Γ g) :
    F.OnGrid (m.gcd n : ℝ) Γ g := by
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  let hL' := fun j => (hL j).1
  let Step (j : ℕ) := ∀ f : ℝ → N.G, (∀ t, f t ∈ F.layer j) →
    F.OnGrid (m : ℝ) Γ f → F.OnGrid (n : ℝ) Γ f → F.OnGrid (m.gcd n : ℝ) Γ f
  refine (Nat.decreasingInduction' (P := Step) (n := k + 1) (m := i) ?_ hi ?_) g hg hgm hgn
  · intro j _ _ ih g hg hgm hgn
    let P := fun t => project L j (g t)
    have hdeg : HasDegreeAtMost j P := projected_degree L hL' j hgm.1
    have hproj := (NewtonGrids.gcdGrid (projectedSamples L hL' j Γ)
      j m n P hm hn hdeg).2
      ⟨sampled_projection L hL' j hgm hg,
       sampled_projection L hL' j hgn hg⟩
    have hd : 0 < (m.gcd n : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left n hm
    obtain ⟨C, hC, hCi, hCp⟩ :=
      lift_projected L hL' j hd hdeg hproj
    have hres : ∀ t, (C⁻¹ * g) t ∈ F.layer (j + 1) := by
      intro t
      apply (project_eq_zero L hL' j _).mp
      change project L j ((C t)⁻¹ * g t) = 0
      rw [project_mul L hL' j ((F.layer j).inv_mem (hCi t)),
        project_inv L hL' j (hCi t), hCp t]
      exact neg_add_cancel _
    have hR := ih (C⁻¹ * g) hres
      (grid_mul (grid_inv (grid_nat_dvd (Nat.gcd_dvd_left m n) hC)) hgm)
      (grid_mul (grid_inv (grid_nat_dvd (Nat.gcd_dvd_right m n) hC)) hgn)
    simpa only [mul_inv_cancel_left] using grid_mul hC hR
  · intro g hg _ _
    rw [eq_one_of_last_layer hg]
    exact grid_one F Γ _

theorem gcdGrid : gcdGridStatement.{u,v} := by
  intro N k F Γ m n g hm hn
  constructor
  · exact fun h => ⟨grid_nat_dvd (Nat.gcd_dvd_left m n) h, grid_nat_dvd (Nat.gcd_dvd_right m n) h⟩
  · rintro ⟨hgm, hgn⟩
    exact gcdGrid_in_layer F Γ m n hm hn 0 (by omega) g (fun t => by
      rw [F.layer_zero]; trivial) hgm hgn

theorem reciprocalIntersection : reciprocalIntersectionStatement.{u,v} := by
  intro N k F Γ a b g ha hb hab
  constructor
  · exact fun h => ⟨grid_reciprocal_dvd (dvd_mul_right a b) (Nat.mul_pos ha hb) h,
      grid_reciprocal_dvd (dvd_mul_left b a) (Nat.mul_pos ha hb) h⟩
  · rintro ⟨hga, hgb⟩
    let r : ℝ := ((↑(a * b) : ℝ)⁻¹)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hr : r ≠ 0 := by simp [r, ha', hb']
    have hra : r * (a : ℝ) = (b : ℝ)⁻¹ := by
      simp [r, Nat.cast_mul, mul_inv_rev, ha']
    have hrb : r * (b : ℝ) = (a : ℝ)⁻¹ := by
      simp [r, Nat.cast_mul, mul_inv_rev, mul_comm ((b : ℝ)⁻¹), hb']
    have ha₀ := (grid_scale (Γ := Γ) (F := F) hr (a : ℝ)).2 (by simpa only [hra] using hgb : F.OnGrid (r * (a : ℝ)) Γ g)
    have hb₀ := (grid_scale (Γ := Γ) (F := F) hr (b : ℝ)).2 (by simpa only [hrb] using hga : F.OnGrid (r * (b : ℝ)) Γ g)
    have h := (gcdGrid F Γ a b (fun t => g (r * t)) ha hb).2 ⟨ha₀, hb₀⟩
    rw [hab.gcd_eq_one, Nat.cast_one] at h
    simpa only [mul_one] using (grid_scale hr 1).1 h


private theorem reciprocalProduct_in_layer (F : FilteredLieGroup N k) (Γ : Subgroup N.G)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (i : ℕ) (hi : i ≤ k + 1) (g : ℝ → N.G) (hg : ∀ t, g t ∈ F.layer i)
    (hint : F.OnGrid 1 Γ g) :
    ∃ A B : ℝ → N.G, F.OnGrid ((a : ℝ)⁻¹) Γ A ∧ F.OnGrid ((b : ℝ)⁻¹) Γ B ∧
      g = A * B := by
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  let hL' := fun j => (hL j).1
  let Step (j : ℕ) := ∀ f : ℝ → N.G, (∀ t, f t ∈ F.layer j) → F.OnGrid 1 Γ f →
    ∃ A B : ℝ → N.G, F.OnGrid ((a : ℝ)⁻¹) Γ A ∧ F.OnGrid ((b : ℝ)⁻¹) Γ B ∧
      f = A * B
  refine (Nat.decreasingInduction' (P := Step) (n := k + 1) (m := i) ?_ hi ?_) g hg hint
  · intro j _ _ ih g hg hint
    let P := fun t => project L j (g t)
    have hdeg : HasDegreeAtMost j P := projected_degree L hL' j hint.1
    obtain ⟨Q, R, hQ, hR, hQint, hRint, he⟩ :=
      (NewtonGrids.reciprocalGrids (projectedSamples L hL' j Γ) j a b P ha hb hab hdeg).1
        (sampled_projection L hL' j hint hg)
    obtain ⟨A, hA, hAi, hAp⟩ := lift_projected L hL' j (by positivity) hQ hQint
    obtain ⟨B, hB, hBi, hBp⟩ := lift_projected L hL' j (by positivity) hR hRint
    have hAunit : F.OnGrid 1 Γ A := by
      simpa only [Nat.cast_one, inv_one] using grid_reciprocal_dvd (one_dvd a) ha hA
    have hBunit : F.OnGrid 1 Γ B := by
      simpa only [Nat.cast_one, inv_one] using grid_reciprocal_dvd (one_dvd b) hb hB
    have hres : ∀ t, (A⁻¹ * g * B⁻¹) t ∈ F.layer (j + 1) := by
      intro t
      apply (project_eq_zero L hL' j _).mp
      have hAt := (F.layer j).inv_mem (hAi t)
      change project L j ((A t)⁻¹ * g t * (B t)⁻¹) = 0
      rw [project_mul L hL' j ((F.layer j).mul_mem hAt (hg t)),
        project_mul L hL' j hAt, project_inv L hL' j (hAi t),
        project_inv L hL' j (hBi t), hAp t, hBp t]
      change -(Q t) + P t + -(R t) = 0
      rw [he t, neg_add_cancel_left, add_neg_cancel]
    obtain ⟨C, D, hC, hD, hCD⟩ := ih _ hres
      (grid_mul (grid_mul (grid_inv hAunit) hint) (grid_inv hBunit))
    refine ⟨A * C, D * B, grid_mul hA hC, grid_mul hD hB, ?_⟩
    calc
      g = A * (A⁻¹ * g * B⁻¹) * B := by group
      _ = (A * C) * (D * B) := by rw [hCD]; group
  · intro g hg _
    exact ⟨1, 1, grid_one F Γ _, grid_one F Γ _, by rw [eq_one_of_last_layer hg, mul_one]⟩

theorem reciprocalProduct : reciprocalProductStatement.{u,v} := by
  intro N k F Γ a b g ha hb hab
  constructor
  · exact reciprocalProduct_in_layer F Γ a b ha hb hab 0 (by omega) g
      (fun t => by rw [F.layer_zero]; trivial)
  · rintro ⟨A, B, hA, hB, rfl⟩
    have hA' := grid_reciprocal_dvd (one_dvd a) ha hA
    have hB' := grid_reciprocal_dvd (one_dvd b) hb hB
    simpa only [Nat.cast_one, inv_one] using grid_mul hA' hB'

theorem leastSamplingInteger : leastSamplingIntegerStatement.{u,v} := by
  classical
  intro N k F Γ g hex
  let d := Nat.find hex
  obtain ⟨hd, hdg⟩ := Nat.find_spec hex
  refine ⟨d, hd, hdg, fun n hn hng => Nat.find_min' hex ⟨hn, hng⟩, ?_⟩
  intro n hn
  refine ⟨fun hng => ?_, fun hdn => grid_nat_dvd hdn hdg⟩
  have hgcd := (gcdGrid F Γ d n g hd hn).2 ⟨hdg, hng⟩
  have hle : d ≤ d.gcd n := Nat.find_min' hex ⟨Nat.gcd_pos_of_pos_left n hd, hgcd⟩
  have he : d.gcd n = d := le_antisymm (Nat.gcd_le_left n hd) hle
  exact he ▸ Nat.gcd_dvd_right d n

private theorem simultaneous_residuals {s : ℕ} (F : FilteredLieGroup N k)
    (Γ : Subgroup N.G) (a : Fin s → ℕ) (g : Fin s → ℝ → N.G)
    (ha : ∀ j, 0 < a j) (hab : Pairwise (fun i j => (a i).Coprime (a j)))
    (hg : ∀ j, F.OnGrid 1 Γ (g j)) (S : Finset (Fin s)) :
    ∃ γ : ℝ → N.G, F.OnGrid 1 Γ γ ∧
      ∀ j ∈ S, F.OnGrid ((a j : ℝ)⁻¹) Γ (γ⁻¹ * g j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, grid_one F Γ 1, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨γ, hγ, hγj⟩ := ih
    let A := ∏ l ∈ S, a l
    have hA : 0 < A := Finset.prod_pos fun l _ => ha l
    have hAj : A.Coprime (a j) := Nat.coprime_prod_left_iff.2 fun l hl =>
      hab (fun he => hj (he ▸ hl))
    obtain ⟨U, V, hU, hV, hUV⟩ := (reciprocalProduct F Γ A (a j) _ hA (ha j) hAj).1
      (grid_mul (grid_inv hγ) (hg j))
    have hUunit : F.OnGrid 1 Γ U := by
      simpa only [Nat.cast_one, inv_one] using grid_reciprocal_dvd (one_dvd A) hA hU
    refine ⟨γ * U, grid_mul hγ hUunit, ?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · have he : (γ * U)⁻¹ * g l = V := by
        calc
          (γ * U)⁻¹ * g l = U⁻¹ * (γ⁻¹ * g l) := by group
          _ = V := by rw [hUV]; group
      rwa [he]
    · have hdiv : a l ∣ A := Finset.dvd_prod_of_mem a hl
      have h := grid_mul (grid_inv (grid_reciprocal_dvd hdiv hA hU)) (hγj l hl)
      have he : (γ * U)⁻¹ * g l = U⁻¹ * (γ⁻¹ * g l) := by group
      rwa [he]

theorem simultaneous : simultaneousStatement.{u,v} := by
  intro N k s F Γ a g ha hab hg
  obtain ⟨γ, hγ, hres⟩ := simultaneous_residuals F Γ a g ha hab hg Finset.univ
  refine ⟨γ, hγ, fun j => ?_⟩
  simpa only [mul_inv_rev, inv_inv] using grid_inv (hres j (Finset.mem_univ j))

theorem commonCore : commonCoreStatement.{u,v} := by
  intro N k s F Γ a h hj ε g ha hab hh hg he
  obtain ⟨γ, hγ, hres⟩ := simultaneous_residuals F Γ a g ha hab hg Finset.univ
  refine ⟨γ, hγ, (Word.adaptedGroup N k F).2.1 h γ hh hγ.1, ?_, ?_⟩
  · intro n
    apply QuotientGroup.eq.mpr
    change (h (n : ℝ) * γ (n : ℝ))⁻¹ * h (n : ℝ) ∈ Γ
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, one_mul] using
      Γ.inv_mem (by simpa only [one_mul] using hγ.2 n)
  · intro j
    refine ⟨hres j (Finset.mem_univ j), ?_⟩
    rw [he j]
    group

end

end LocalUniformity.PolynomialCRT
