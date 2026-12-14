import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpTorsion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Coef
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolynomialCRT
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.SpTorsion

open SpTorsionSpec SpRecordsSpec FilteredNilmanifold
open private layer_normal from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
open private grid_nat_dvd from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolynomialCRT

universe u v w z

noncomputable section

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
variable {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}

/-- Pull the quotient lattice back to the ambient group so grid arithmetic
can be applied to the original adapted polynomial. -/
private def quotientLattice (F : FilteredLieGroup N k) (Λ : Subgroup N.G) (j : ℕ) :
    Subgroup N.G := by
  letI := layer_normal F j
  exact (Λ.map (QuotientGroup.mk' (F.layer j))).comap (QuotientGroup.mk' (F.layer j))

private theorem mem_quotientLattice (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (j : ℕ) (g : N.G) :
    g ∈ quotientLattice F Λ j ↔ ∃ b ∈ Λ, g * b⁻¹ ∈ F.layer j := by
  let normal := layer_normal F j
  change (∃ b ∈ Λ, QuotientGroup.mk' (F.layer j) b = QuotientGroup.mk' (F.layer j) g) ↔ _
  constructor
  · rintro ⟨b, hb, eq⟩
    refine ⟨b, hb, (QuotientGroup.eq_one_iff (N := F.layer j) _).1 ?_⟩
    change QuotientGroup.mk' (F.layer j) (g * b⁻¹) = 1
    rw [map_mul, map_inv, eq, mul_inv_cancel]
  · rintro ⟨b, hb, hgb⟩
    refine ⟨b, hb, ?_⟩
    have eq := (QuotientGroup.eq_one_iff (N := F.layer j) _).2 hgb
    change QuotientGroup.mk' (F.layer j) (g * b⁻¹) = 1 at eq
    rw [map_mul, map_inv, mul_inv_eq_one] at eq
    exact eq.symm

private theorem subset_quotientLattice (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (j : ℕ) : Λ ≤ quotientLattice F Λ j := by
  intro g hg
  exact (mem_quotientLattice F Λ j g).2 ⟨g, hg, by simp⟩

private theorem quotientSampling_iff (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (g : ℝ → N.G) (j n : ℕ) :
    QuotientSampling F Λ g j n ↔ F.OnGrid (n : ℝ) (quotientLattice F Λ j) g := by
  simp only [QuotientSampling, FilteredLieGroup.OnGrid, mem_quotientLattice]

private theorem quotientSampling_mono (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (g : ℝ → N.G) {j l n : ℕ} (hjl : j ≤ l)
    (h : QuotientSampling F Λ g l n) :
    QuotientSampling F Λ g j n := by
  refine ⟨h.1, fun z => ?_⟩
  obtain ⟨b, hb, hgb⟩ := h.2 z
  exact ⟨b, hb, F.decreasing hjl hgb⟩

private theorem label_primes (G : ComparisonGraph X d V E C) (e : E) :
    (G.incidence.p e).Prime ∧ (G.incidence.q e).Prime :=
  ⟨(G.comparison e).1.1, (G.comparison e).2.1.1⟩

omit [Fintype V] [Fintype E] in
private theorem reverse_retained (I : Incidence V E) {m : ℕ} {e : E}
    (h : Retained I m e) : Retained I m (I.reverse e) := by
  simpa only [Retained, I.reverse_p, I.reverse_q, and_comm] using h

private theorem edge_sampling (G : ComparisonGraph X d V E C) (A : Lift G)
    (ρ : V → ℝ → N.G) (m : V → ℕ) (h : SplitSamples G A ρ m)
    (j : ℕ) (e : E) (s : ℕ)
    (hs : QuotientSampling X.toFilteredLieGroup G.lattice (ρ (G.incidence.dst e)) j s) :
    QuotientSampling X.toFilteredLieGroup G.lattice (ρ (G.incidence.src e)) j
      (G.incidence.q e * s) := by
  let F := X.toFilteredLieGroup
  let Γ := quotientLattice F G.lattice j
  have hΓ := subset_quotientLattice F G.lattice j
  obtain ⟨ℓ, hℓ⟩ := h.2
  apply (quotientSampling_iff ..).2
  refine ⟨(h.1 _).2.1.1, fun n => ?_⟩
  have hs' := (quotientSampling_iff ..).1 hs
  let t : ℝ := (s : ℝ) * (n : ℝ)
  have hw : ρ (G.incidence.dst e) ((G.incidence.p e : ℝ) * t) ∈ Γ := by
    simpa only [t, ← mul_assoc, Nat.cast_mul, mul_comm (G.incidence.p e : ℝ) (s : ℝ)]
      using (grid_nat_dvd (dvd_mul_right s (G.incidence.p e)) hs').2 n
  have hR : A.rightFactor e t ∈ Γ := by
    simpa only [t, one_mul, Int.cast_mul, Int.cast_natCast] using
      hΓ ((A.sampled e).2 ((s : ℤ) * n))
  have hi := hℓ e t
  change ρ (G.incidence.src e) ((G.incidence.q e : ℝ) * t) =
    (ℓ e : N.G)⁻¹ * ρ (G.incidence.dst e) ((G.incidence.p e : ℝ) * t) *
      A.rightFactor e t at hi
  rw [Nat.cast_mul, mul_assoc]
  change ρ (G.incidence.src e) ((G.incidence.q e : ℝ) * t) ∈ Γ
  rw [hi]
  exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (hΓ (ℓ e).property)) hw) hR

theorem chain : chainStatement.{u,v,w,z} := by
  intro N k d X V E _ _ C G A ρ m root h hm
  let F := X.toFilteredLieGroup
  have hfull (a : V) : QuotientSampling F G.lattice (ρ a) (k + 1) (m a) :=
    ⟨(h.1 a).2.1.1, fun n => ⟨_, (h.1 a).2.1.2 n, by simp⟩⟩
  have existsLeast (a : V) (j : ℕ) :
      ∃ s, IsLeastQuotientSampling F G.lattice (ρ a) j s ∧
        ∀ n : ℕ, 0 < n → (QuotientSampling F G.lattice (ρ a) j n ↔ s ∣ n) := by
    have hex : ∃ n : ℕ, 0 < n ∧ F.OnGrid (n : ℝ) (quotientLattice F G.lattice j) (ρ a) :=
      ⟨m a, (h.1 a).1, (h.1 a).2.1.1, fun n =>
        subset_quotientLattice F G.lattice j ((h.1 a).2.1.2 n)⟩
    obtain ⟨s, hs, hsg, hmin, hdvd⟩ :=
      PolynomialCRT.leastSamplingInteger F _ (ρ a) hex
    exact ⟨s, ⟨hs, (quotientSampling_iff ..).2 hsg,
      fun n hn hg => hmin n hn ((quotientSampling_iff ..).1 hg)⟩,
      fun n hn => (quotientSampling_iff ..).trans (hdvd n hn)⟩
  choose s hs hsdvd using existsLeast
  have hpos (a : V) (j : ℕ) := (hs a j).1
  have hend (a : V) : s a (k + 1) = m a := by
    apply le_antisymm ((hs a _).2.2 _ (h.1 a).1 (hfull a))
    apply (h.1 a).2.2 _ (hpos a _)
    refine ⟨(hs a (k + 1)).2.1.1, fun n => ?_⟩
    obtain ⟨b, hb, hgb⟩ := (hs a (k + 1)).2.1.2 n
    rw [F.trivial _ (by omega), Subgroup.mem_bot, mul_inv_eq_one] at hgb
    exact hgb ▸ hb
  have hstart (a : V) : s a 1 = 1 := by
    apply le_antisymm _ (hpos a 1)
    apply (hs a 1).2.2 1 Nat.one_pos
    exact ⟨(h.1 a).2.1.1, fun n => ⟨1, G.lattice.one_mem, by rw [F.layer_one]; trivial⟩⟩
  have hlink (j : ℕ) (e : E) :
      s (G.incidence.src e) j ∣ G.incidence.q e * s (G.incidence.dst e) j :=
    (hsdvd _ j _ (Nat.mul_pos (label_primes G e).2.pos (hpos _ j))).1
      (edge_sampling G A ρ m h j e _ (hs _ j).2.1)
  have hback (j : ℕ) (e : E) :
      s (G.incidence.dst e) j ∣ G.incidence.p e * s (G.incidence.src e) j := by
    simpa only [G.incidence.reverse_src, G.incidence.reverse_dst, G.incidence.reverse_q]
      using hlink j (G.incidence.reverse e)
  have hsame (j : ℕ) {a : V}
      (ha : Relation.ReflTransGen (RetainedStep G.incidence (m root)) root a) :
      m a = m root ∧ (j ≤ k + 1 → s a j = s root j) := by
    induction ha with
    | refl => exact ⟨rfl, fun _ => rfl⟩
    | tail _ hab ih =>
      obtain ⟨e, he, rfl, rfl⟩ := hab
      have hq := (label_primes G e).2.coprime_iff_not_dvd.2 he.2
      have hp := (label_primes G e).1.coprime_iff_not_dvd.2 he.1
      have hd := hlink (k + 1) e
      rw [hend, hend, ih.1] at hd
      have hdst := Nat.le_antisymm (hm _) (Nat.le_of_dvd (h.1 _).1 (hq.symm.dvd_of_dvd_mul_left hd))
      refine ⟨hdst, fun hj => ?_⟩
      have hds (a : V) : s a j ∣ m a :=
        (hsdvd a j _ (h.1 a).1).1 (quotientSampling_mono F G.lattice (ρ a) hj (hfull a))
      have hqs := hq.coprime_dvd_right (ih.1 ▸ hds (G.incidence.src e))
      have hps := hp.coprime_dvd_right (hdst ▸ hds (G.incidence.dst e))
      exact (Nat.dvd_antisymm (hqs.symm.dvd_of_dvd_mul_left (hlink j e))
        (hps.symm.dvd_of_dvd_mul_left (hback j e))).symm.trans (ih.2 hj)
  refine ⟨fun a => (hsame 0 a.property).1, s root, hstart root, hend root, ?_, ?_⟩
  · intro j _
    exact (hsdvd root j _ (hpos root (j + 1))).1
      (quotientSampling_mono F G.lattice (ρ root) (Nat.le_succ _) (hs root (j + 1)).2.1)
  · intro a j hj
    rw [← (hsame j a.property).2 hj]
    exact hs a j

private theorem mem_band (T : ℝ) (p : ℕ) :
    p ∈ bandPrimes T ↔ GridDSpec.PrimeInBand T p := by
  classical
  simp only [bandPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  exact ⟨fun h => h.2, fun h => ⟨h.2.2, h⟩⟩

private theorem band_divisor_bound (T : ℝ) (m : ℕ) (hT : 1 < T) (hm : 0 < m) :
    (((bandPrimes T).filter (· ∣ m)).card : ℝ) ≤ Real.log (m : ℝ) / Real.log T := by
  classical
  let B := (bandPrimes T).filter (· ∣ m)
  have hp : ∀ p ∈ B, T ≤ (p : ℝ) := fun p hp =>
    ((mem_band T p).1 (Finset.mem_filter.1 hp).1).2.1
  have hprod : (∏ p ∈ B, p) ∣ m := by
    refine (Finset.prod_dvd_prod_of_subset B m.primeFactors id ?_).trans
      (Nat.prod_primeFactors_dvd m)
    intro p hp
    obtain ⟨hband, hdvd⟩ := Finset.mem_filter.1 hp
    exact Nat.mem_primeFactors.2 ⟨((mem_band T p).1 hband).1, hdvd, hm.ne'⟩
  have hpow : T ^ B.card ≤ (m : ℝ) := calc
    T ^ B.card = ∏ _p ∈ B, T := by simp
    _ ≤ ∏ p ∈ B, (p : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) hp
    _ ≤ (m : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hm hprod
  apply (le_div_iff₀ (Real.log_pos hT)).2
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hpow

theorem deletion : deletionStatement.{u,v,w,z} := by
  intro N k d X V E _ _ C G m hT hm a
  classical
  let I := G.incidence
  let P := bandPrimes G.T
  let B := P.filter (· ∣ m)
  let out := recordsBetween I {a} Finset.univ
  let lost := out.filter (fun e => ¬ Retained I m e)
  have hcount : edgeCount I {a} Finset.univ - retainedDegree I m a = lost.card := by
    have heq : out.filter (fun e => Retained I m e) =
        Finset.univ.filter (fun e => I.src e = a ∧ Retained I m e) := by
      ext e
      simp [out, recordsBetween]
    have hsum := Finset.card_filter_add_card_filter_not (s := out) (p := fun e => Retained I m e)
    rw [heq] at hsum
    change retainedDegree I m a + lost.card = edgeCount I {a} Finset.univ at hsum
    omega
  let labels (e : E) : ℕ × ℕ := (I.p e, I.q e)
  have hmaps : ∀ e ∈ lost, labels e ∈ B ×ˢ P ∪ P ×ˢ B := by
    intro e he
    have hp : I.p e ∈ P := (mem_band ..).2 (G.comparison e).1
    have hq : I.q e ∈ P := (mem_band ..).2 (G.comparison e).2.1
    have hb : I.p e ∣ m ∨ I.q e ∣ m := by
      simpa only [Retained, not_and_or, not_not] using (Finset.mem_filter.1 he).2
    simpa [labels, B, hp, hq] using hb
  have hcard : lost.card ≤ 2 * G.J₀ * P.card * B.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      _ ≤ ∑ l ∈ B ×ˢ P ∪ P ×ˢ B, G.J₀ := by
        apply Finset.sum_le_sum
        intro l _
        refine (Finset.card_le_card ?_).trans (G.multiplicity_le a l.1 l.2)
        intro e he
        obtain ⟨helost, hl⟩ := Finset.mem_filter.1 he
        have hsrc : I.src e = a := by
          simpa [out, recordsBetween] using (Finset.mem_filter.1 helost).1
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsrc, Prod.mk.inj hl⟩
      _ ≤ (B.card * P.card + P.card * B.card) * G.J₀ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply Nat.mul_le_mul_right
        simpa only [Nat.cast_id, Finset.card_product] using Finset.card_union_le (B ×ˢ P) (P ×ˢ B)
      _ = _ := by ring
  change ((edgeCount I {a} Finset.univ - retainedDegree I m a : ℕ) : ℝ) ≤ _
  rw [hcount]
  have hcast : (lost.card : ℝ) ≤ 2 * (G.J₀ : ℝ) * (P.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast hcard
  exact hcast.trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (band_divisor_bound G.T m hT hm) (by positivity))

theorem smallLoss : smallLossStatement := by
  intro B ε hB hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max 1 (2 * B / (ε * Real.log 2)), ?_⟩
  intro S T δ J P m hS hT hδ hJ hδS hP hm hlogm
  have hs₁ := (le_max_left _ _).trans hS
  have hs : 0 ≤ S := by linarith
  have hbase := (div_le_iff₀ (mul_pos hε hlog2)).1 ((le_max_right _ _).trans hS)
  have hδs : 1 ≤ δ * S := by
    simpa only [mul_comm, div_eq_inv_mul, mul_one] using (div_le_iff₀ hδ).1
      (show 1 / δ ≤ S by simpa using hδS)
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlt : 0 < Real.log T := hlog2.trans_le hlogT
  have hpow : S ^ 4 ≤ (P : ℝ) := (pow_le_pow_right₀ hs₁ (by norm_num)).trans hP
  have hδp : S ^ 3 ≤ δ * P := calc
    S ^ 3 = 1 * S ^ 3 := by ring
    _ ≤ (δ * S) * S ^ 3 := mul_le_mul_of_nonneg_right hδs (by positivity)
    _ = δ * S ^ 4 := by ring
    _ ≤ δ * P := mul_le_mul_of_nonneg_left hpow hδ.le
  have hm' : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hbound : 2 * (J : ℝ) * Real.log (m : ℝ) ≤ ε * δ * P * Real.log T := calc
    _ ≤ 2 * S * (B * S) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hJ (by norm_num)) hlogm hm' (by positivity)
    _ = (2 * B) * S ^ 2 := by ring
    _ ≤ (S * (ε * Real.log 2)) * S ^ 2 :=
      mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = (ε * S ^ 3) * Real.log 2 := by ring
    _ ≤ (ε * (δ * P)) * Real.log T :=
      mul_le_mul (mul_le_mul_of_nonneg_left hδp hε.le) hlogT hlog2.le (by positivity)
    _ = _ := by ring
  apply (div_le_iff₀ hlt).2
  calc
    _ = (P : ℝ) * (2 * J * Real.log (m : ℝ)) := by ring
    _ ≤ P * (ε * δ * P * Real.log T) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

theorem componentDegree : componentDegreeStatement.{u,v,w,z} := by
  intro B ε hB hε
  obtain ⟨S₀, hS₀⟩ := smallLoss B ε hB hε
  refine ⟨S₀, ?_⟩
  intro N k d X V E _ _ C G m root δ S P hS hT hδ hJ hδS hP hm hlogm hmin
  refine ⟨fun e he => reverse_retained G.incidence he, ?_, ?_⟩
  · intro e he hs
    exact hs.tail ⟨e, he, rfl, rfl⟩
  · intro v
    have hsubset : retainedDegree G.incidence m v.val ≤ edgeCount G.incidence {v.val} Finset.univ := by
      classical
      apply Finset.card_le_card
      intro e he
      simpa [recordsBetween] using (Finset.mem_filter.1 he).2.1
    have hdeletion := deletion N k d X V E C G m (by linarith) hm v.val
    rw [Nat.cast_sub hsubset] at hdeletion
    have hsmall := hS₀ S G.T δ G.J₀ (primeCount G.T) m hS hT hδ hJ hδS hP hm hlogm
    change _ ≤ ε * δ * P ^ 2 at hsmall
    linarith [hmin v.val, hdeletion.trans hsmall]


open WordSpec BchSpec NewtonGridSpec
open private factor factor_grid_int
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
open private layerIdeal project project_eq_zero project_mul projectedSamples
  projected_degree sampled_projection grid_mul grid_inv
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolynomialCRT
open private log_inv from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Coef
open private idealProjection from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

/-- Lift the Taylor coefficients with their filtration weights and compare
the resulting words on the sampling grid. -/
private theorem split_at_layer {F : FilteredLieGroup N k} {Λ : Subgroup N.G}
    (g : ℝ → N.G) {j q m : ℕ} (hq : 0 < q) (hqm : q ∣ m)
    (hg : QuotientSampling F Λ g j q) (hgm : F.OnGrid (m : ℝ) Λ g) :
    ∃ s r : ℝ → N.G, F.OnGrid (q : ℝ) Λ s ∧ F.OnGrid (m : ℝ) Λ r ∧
      ∀ t, g t = r t * s t ∧ r t ∈ F.layer j := by
  classical
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  let Γ := quotientLattice F Λ j
  let normal := layer_normal F j
  let π := QuotientGroup.mk' (F.layer j)
  obtain ⟨c, hc, _⟩ := Word.taylor N k F (q : ℝ) hqr g hg.1
  have hcg : ∀ a, c.coefficient a ∈ Γ :=
    (Word.grid N k F _ hqr Γ c).1 (hc.symm ▸ (quotientSampling_iff ..).1 hg)
  have liftCoeff (a : Fin (k + 1)) :
      ∃ b ∈ Λ, b ∈ F.layer a ∧ π b = π (c.coefficient a) := by
    by_cases ha : (a : ℕ) ≤ j
    · obtain ⟨b, hb, hab⟩ := (mem_quotientLattice ..).1 (hcg a)
      refine ⟨b, hb, ?_, ?_⟩
      · have he : b = (c.coefficient a * b⁻¹)⁻¹ * c.coefficient a := by group
        nth_rw 1 [he]
        exact (F.layer a).mul_mem ((F.layer a).inv_mem (F.decreasing ha hab)) (c.mem_layer a)
      · have h1 := (QuotientGroup.eq_one_iff (N := F.layer j) _).2 hab
        change π (c.coefficient a * b⁻¹) = 1 at h1
        rw [map_mul, map_inv, mul_inv_eq_one] at h1
        exact h1.symm
    · have h1 := (QuotientGroup.eq_one_iff (N := F.layer j) _).2
        (F.decreasing (by omega : j ≤ (a : ℕ)) (c.mem_layer a))
      exact ⟨1, Λ.one_mem, (F.layer a).one_mem, (map_one π).trans h1.symm⟩
  choose b hb hbl hbπ using liftCoeff
  let cs : TaylorCoefficients F := ⟨b, hbl⟩
  let s := taylorWord (q : ℝ) cs.coefficient
  let r := g * s⁻¹
  have hs : F.OnGrid (q : ℝ) Λ s := (Word.grid N k F _ hqr Λ cs).2 hb
  have hr : F.OnGrid (m : ℝ) Λ r := grid_mul hgm (grid_inv (grid_nat_dvd hqm hs))
  refine ⟨s, r, hs, hr, fun t => ⟨by simp [r], ?_⟩⟩
  refine (Word.gridLayer N k F _ hqr j r hr.1).1 (fun n => ?_) t
  apply (QuotientGroup.eq_one_iff (N := F.layer j) _).1
  change π (g ((q : ℝ) * n) * (s ((q : ℝ) * n))⁻¹) = 1
  rw [map_mul, map_inv, mul_inv_eq_one, ← congrFun hc]
  change π (taylorWord (q : ℝ) c.coefficient ((q : ℝ) * n)) =
    π (taylorWord (q : ℝ) b ((q : ℝ) * n))
  unfold taylorWord
  rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  congr 2
  funext a
  change π (factor (q : ℝ) a (c.coefficient a) ((q : ℝ) * n)) =
    π (factor (q : ℝ) a (b a) ((q : ℝ) * n))
  rw [factor_grid_int Bch.integerPower hqr.ne', factor_grid_int Bch.integerPower hqr.ne',
    map_zpow, map_zpow, hbπ]

section Coefficients

open Polynomial
open private binomialCoeff binomialCoeff_eval scalarPolynomial scalarPolynomial_eval
  scalarPolynomial_coeff cleared_binomialCoeff mem_integerLattice
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.NewtonGrids

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

private theorem evalCoefficients_inj {a : ℕ} {c e : ℕ → W}
    (h : ∀ t, evalCoefficients a c t = evalCoefficients a e t) {i : ℕ} (hi : i ≤ a) :
    c i = e i := by
  let b := Module.Basis.ofVectorSpace ℝ W
  apply b.repr.injective
  ext j
  let ℓ := b.coord j
  have he : scalarPolynomial a (fun l => ℓ (c l)) = scalarPolynomial a (fun l => ℓ (e l)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    simp only [Set.mem_ofPred_eq]
    rw [scalarPolynomial_eval, scalarPolynomial_eval]
    simpa only [evalCoefficients, map_sum, map_smul] using congrArg ℓ (h t)
  have he' := congrArg (fun p : ℝ[X] => p.coeff i) he
  change ℓ (c i) = ℓ (e i)
  simpa only [scalarPolynomial_coeff, ite_eq_left hi] using he'

/-- Newton interpolation clears each monomial coefficient at its own power
of the grid spacing, with a single factorial for the binomial denominators. -/
private theorem factorial_coefficient {Λ : AddSubgroup W} {a k : ℕ}
    {r : ℝ} (hak : a ≤ k) (c : ℕ → W)
    (h : GridValued Λ r (evalCoefficients a c)) (i : ℕ) (hi : i ≤ a) :
    (k.factorial : ℝ) • (r ^ i • c i) ∈ Λ := by
  classical
  let e : ℕ → W := fun j => r ^ j • c j
  have he (t : ℝ) : evalCoefficients a e t = evalCoefficients a c (r * t) := by
    simp only [evalCoefficients, e, smul_smul, mul_pow, mul_comm]
  have hgrid : GridValued Λ 1 (evalCoefficients a e) := by
    intro z
    simpa only [he, one_mul] using h z
  obtain ⟨b, hb, hbmem⟩ := NewtonGrids.newtonExpansion Λ a 1 (evalCoefficients a e)
    one_ne_zero ⟨e, fun _ => rfl⟩
  let f : ℕ → W := fun j =>
    ∑ l ∈ Finset.range (a + 1), if j ≤ l then binomialCoeff 1 l j • b l else 0
  have heq (t : ℝ) : evalCoefficients a e t = evalCoefficients a f t := by
    rw [hb]
    simp only [div_one]
    conv_lhs => enter [2, l]; rw [← one_mul t, ← binomialCoeff_eval]
    simp only [evalCoefficients, f, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    rw [← Finset.sum_subset (Finset.range_mono (show l + 1 ≤ a + 1 by
      have := Finset.mem_range.1 hl
      omega)) (f := fun j => t ^ j • if j ≤ l then binomialCoeff 1 l j • b l else 0)]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [show j ≤ l from Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
    · intro j hj hj'
      simp [show ¬ j ≤ l by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj']
  change (k.factorial : ℝ) • e i ∈ Λ
  rw [evalCoefficients_inj heq hi]
  simp only [f, Finset.smul_sum]
  apply Λ.sum_mem
  intro l hl
  by_cases hil : i ≤ l
  · rw [ite_eq_left hil, smul_smul]
    have hl' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hcoef := cleared_binomialCoeff 1 k l i (by decide) (hl'.trans hak) hil
    obtain ⟨v, hv⟩ := (mem_integerLattice _).1 hcoef
    simp only [Nat.cast_one, one_pow, one_mul, inv_one] at hv
    rw [← hv, Int.cast_smul_eq_zsmul]
    exact Λ.zsmul_mem (hbmem.1 hgrid l hl') v
  · simp [hil]

end Coefficients

private theorem large_jump (k M : ℕ) (q : ℕ → ℕ) (hM : 1 < M)
    (h₁ : q 1 = 1) (hend : q (k + 1) = M)
    (hdvd : ∀ j ≤ k, q j ∣ q (j + 1)) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ M ≤ (q (j + 1) / q j) ^ k := by
  have hk : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    simp [h₁] at hend
    omega
  let ratio (j : ℕ) := q (j + 1) / q j
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.Icc 1 k) ratio
    ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hk⟩⟩
  have htel (l : ℕ) (hl : l ≤ k) : q (l + 1) ≤ ratio j ^ l := by
    induction l with
    | zero => simp [h₁]
    | succ l ih =>
      have he : q (l + 1) * ratio (l + 1) = q (l + 1 + 1) :=
        Nat.mul_div_cancel' (hdvd _ hl)
      rw [← he, pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) (hjmax _ (Finset.mem_Icc.2 ⟨by omega, hl⟩))
  exact ⟨j, (Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2, hend ▸ htel k le_rfl⟩

section Layer

variable {F : FilteredLieGroup N k} (L : LieFiltration N k)
variable (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i) (j : ℕ)

local notation "W" => N.Algebra ⧸ (layerIdeal L (j + 1))
local notation "π" => project L j

private theorem project_inv_any (x : N.G) : π x⁻¹ = -π x := by
  unfold project
  rw [log_inv, map_neg]

include hL in
private theorem project_mul_right {x y : N.G} (hy : y ∈ F.layer j) :
    π (x * y) = π x + π y := by
  apply neg_injective
  rw [← project_inv_any, mul_inv_rev, project_mul L hL j ((F.layer j).inv_mem hy),
    project_inv_any, project_inv_any, neg_add_rev]

include hL in
private theorem project_conj (x : N.G) {y : N.G} (hy : y ∈ F.layer j) :
    π (x * y * x⁻¹) = π y := by
  let hnorm := layer_normal F j
  have hxy := hnorm.conj_mem y hy x
  have he := project_mul L hL j (h := x) hxy
  rw [inv_mul_cancel_right, project_mul_right L hL j hy] at he
  exact add_right_cancel (he.symm.trans (add_comm _ _))

private theorem layer_of_projected_mem (Λ : Subgroup N.G) {x : N.G}
    (hx : π x ∈ projectedSamples L hL j Λ) :
    ∃ b ∈ Λ, x * b⁻¹ ∈ F.layer (j + 1) := by
  obtain ⟨b, hbΛ, hbj, hproj⟩ := hx
  refine ⟨b, hbΛ, (project_eq_zero L hL j _).1 ?_⟩
  rw [project_mul_right L hL j ((F.layer j).inv_mem hbj), project_inv_any, hproj,
    add_neg_cancel]

/-- In the graded layer the edge discrepancy has samples in the projected
lattice because its remaining factors are all sampled at the coarser scale. -/
private theorem projected_edge_samples (Λ : Subgroup N.G) {q p Q : ℕ}
    (l : Λ) (rv rw sv sw R : ℝ → N.G)
    (hrw : ∀ t, rw t ∈ F.layer j) (hrv : ∀ t, rv t ∈ F.layer j)
    (hsv : F.OnGrid (Q : ℝ) Λ sv) (hsw : F.OnGrid (Q : ℝ) Λ sw)
    (hR : F.OnGrid 1 Λ R)
    (he : ∀ t : ℝ, rv ((q : ℝ) * t) * sv ((q : ℝ) * t) =
      (l : N.G)⁻¹ * (rw ((p : ℝ) * t) * sw ((p : ℝ) * t)) * R t) :
    GridValued (projectedSamples L hL j Λ) (Q : ℝ)
      (fun t => π (rv ((q : ℝ) * t)) - π (rw ((p : ℝ) * t))) := by
  intro z
  let t : ℝ := (Q : ℝ) * (z : ℝ)
  let b : N.G :=
    (l : N.G)⁻¹ * sw ((p : ℝ) * t) * R t * (sv ((q : ℝ) * t))⁻¹
  let y : N.G := (l : N.G)⁻¹ * rw ((p : ℝ) * t) * (l : N.G)
  have hy : y ∈ F.layer j := by
    simpa only [inv_inv] using (layer_normal F j).conj_mem _ (hrw _) (l : N.G)⁻¹
  have hv : rv ((q : ℝ) * t) = y * b := calc
    _ = (rv ((q : ℝ) * t) * sv ((q : ℝ) * t)) * (sv ((q : ℝ) * t))⁻¹ := by group
    _ = _ := by rw [he]; dsimp only [y, b]; group
  have hb : b ∈ F.layer j := by
    have e : b = y⁻¹ * rv ((q : ℝ) * t) := by rw [hv]; group
    rw [e]
    exact (F.layer j).mul_mem ((F.layer j).inv_mem hy) (hrv _)
  have hsp : sw ((p : ℝ) * t) ∈ Λ := by
    simpa only [t, Int.cast_mul, Int.cast_natCast, ← mul_assoc,
      mul_comm (Q : ℝ) (p : ℝ)] using hsw.2 ((p : ℤ) * z)
  have hsq : sv ((q : ℝ) * t) ∈ Λ := by
    simpa only [t, Int.cast_mul, Int.cast_natCast, ← mul_assoc,
      mul_comm (Q : ℝ) (q : ℝ)] using hsv.2 ((q : ℤ) * z)
  have hRt : R t ∈ Λ := by
    simpa only [t, Int.cast_mul, Int.cast_natCast, one_mul] using hR.2 ((Q : ℤ) * z)
  refine ⟨b, Λ.mul_mem (Λ.mul_mem (Λ.mul_mem (Λ.inv_mem l.property) hsp) hRt)
    (Λ.inv_mem hsq), hb, ?_⟩
  change π b = π (rv ((q : ℝ) * t)) - π (rw ((p : ℝ) * t))
  rw [hv, project_mul L hL j hy]
  have hp : π y = π (rw ((p : ℝ) * t)) := by
    simpa only [y, inv_inv] using project_conj L hL j (l : N.G)⁻¹ (hrw _)
  rw [hp]
  abel

private theorem torsion_order_dvd (Λ : AddSubgroup W) (c : ℕ → W) {M Q i : ℕ}
    (hQM : Q ∣ M) (hj : j ≤ k) (hi : i ≤ j)
    (hc : GridValued Λ (M : ℝ) (evalCoefficients j c)) :
    addOrderOf (QuotientAddGroup.mk ((k.factorial : ℝ) • ((Q : ℝ) ^ i • c i)) :
      W ⧸ Λ) ∣ (M / Q) ^ i := by
  have hclear := factorial_coefficient hj c hc i hi
  have hm : (Q : ℝ) * (M / Q : ℕ) = M := by exact_mod_cast Nat.mul_div_cancel' hQM
  apply addOrderOf_dvd_iff_nsmul_eq_zero.2
  change _ • (QuotientAddGroup.mk' Λ _) = 0
  rw [← map_nsmul (QuotientAddGroup.mk' Λ)]
  apply (QuotientAddGroup.eq_zero_iff _).2
  convert hclear using 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_smul, smul_smul, smul_smul,
    ← hm, mul_pow]
  congr 1
  ring

end Layer

section Cyclic

variable {A : Type*} [AddCommGroup A]

private theorem zmultiples_nsmul_of_coprime {x : A} {b : ℕ}
    (h : b.Coprime (addOrderOf x)) :
    AddSubgroup.zmultiples (b • x) = AddSubgroup.zmultiples x := by
  have he : (b : ℤ).gcd (addOrderOf x : ℤ) = (1 : ℤ).gcd (addOrderOf x : ℤ) := by
    simpa using h.gcd_eq_one
  simpa using (AddSubgroup.zmultiples_eq_zmultiples_iff' x (b : ℤ) 1).2 he

private theorem cyclic_coordinates {U : Type*} (b : U → A) (v₀ : U)
    (hn : 0 < addOrderOf (b v₀))
    (hgen : ∀ v, AddSubgroup.zmultiples (b v) = AddSubgroup.zmultiples (b v₀)) :
    ∃ (φ : ZMod (addOrderOf (b v₀)) →+ A) (a : U → (ZMod (addOrderOf (b v₀)))ˣ),
      Function.Injective φ ∧ ∀ v, φ (a v : ZMod (addOrderOf (b v₀))) = b v := by
  classical
  let n := addOrderOf (b v₀)
  let nonzero : NeZero n := ⟨hn.ne'⟩
  let H := AddSubgroup.zmultiples (b v₀)
  let x : H := ⟨b v₀, AddSubgroup.mem_zmultiples _⟩
  have hx (h : H) : h ∈ AddSubgroup.zmultiples x := by
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 h.property
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨z, Subtype.ext hz⟩
  let φ₀ : ZMod n ≃+ H := zmodAddEquivOfGenerator hx (Nat.card_zmultiples _)
  let φ := H.subtype.comp φ₀.toAddMonoidHom
  have hinj : Function.Injective φ := Subtype.coe_injective.comp φ₀.injective
  let x' (v : U) : H := ⟨b v, by
    change b v ∈ AddSubgroup.zmultiples (b v₀)
    rw [← hgen v]
    exact AddSubgroup.mem_zmultiples _⟩
  let coord (v : U) : ZMod n := φ₀.symm (x' v)
  have hcoord (v : U) : φ (coord v) = b v := by
    change ((φ₀ (φ₀.symm (x' v))) : A) = _
    rw [AddEquiv.apply_symm_apply]
  have hu (v : U) : IsUnit (coord v) := by
    have hv : addOrderOf (b v) = n := by
      simpa only [Nat.card_zmultiples] using
        congrArg (fun H : AddSubgroup A => Nat.card ↥H) (hgen v)
    have hc : addOrderOf (coord v) = n := (addOrderOf_injective φ hinj _).symm.trans
      ((congrArg addOrderOf (hcoord v)).trans hv)
    let c := (coord v).val
    have he : (c : ZMod n) = coord v := ZMod.natCast_zmod_val _
    rw [← he, ZMod.isUnit_iff_coprime]
    have hd : n / n.gcd c = n := (ZMod.addOrderOf_coe c hn.ne').symm.trans
      ((congrArg addOrderOf he).trans hc)
    have heq := Nat.mul_div_cancel' (Nat.gcd_dvd_left n c)
    rw [hd, mul_comm] at heq
    exact (Nat.coprime_comm).1 (show n.gcd c = 1 by
      apply Nat.eq_of_mul_eq_mul_left hn
      simpa using heq)
  choose a ha using hu
  exact ⟨φ, a, hinj, fun v => by rw [ha v, hcoord]⟩

end Cyclic

private theorem clearing_grid {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Λ : AddSubgroup W) (c : ℕ → W) (k j Q : ℕ) (hzero : c 0 ∈ Λ) :
    let B (i : ℕ) := QuotientAddGroup.mk ((k.factorial : ℝ) • ((Q : ℝ) ^ i • c i)) (s := Λ)
    let D := ∏ i ∈ Finset.Icc 1 j, k.factorial * addOrderOf (B i)
    GridValued Λ ((Q * D : ℕ) : ℝ) (evalCoefficients j c) := by
  classical
  intro B D z
  unfold evalCoefficients
  apply Λ.sum_mem
  intro i hi
  by_cases hi₀ : i = 0
  · simpa [hi₀] using hzero
  have him : i ∈ Finset.Icc 1 j := Finset.mem_Icc.2
    ⟨by omega, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)⟩
  have hdiv : k.factorial * addOrderOf (B i) ∣ D ^ i :=
    (Finset.dvd_prod_of_mem (fun i => k.factorial * addOrderOf (B i)) him).trans
      (dvd_pow_self _ hi₀)
  obtain ⟨b, hb⟩ := hdiv
  have hmem : addOrderOf (B i) • ((k.factorial : ℝ) • ((Q : ℝ) ^ i • c i)) ∈ Λ := by
    apply (QuotientAddGroup.eq_zero_iff _).1
    change QuotientAddGroup.mk' Λ _ = 0
    rw [map_nsmul]
    exact addOrderOf_nsmul_eq_zero (B i)
  have he :
      ((((Q * D : ℕ) : ℝ) * (z : ℝ)) ^ i) • c i =
        ((b : ℤ) * z ^ i) •
          (addOrderOf (B i) • ((k.factorial : ℝ) • ((Q : ℝ) ^ i • c i))) := by
    have hbr : (D : ℝ) ^ i = (k.factorial : ℝ) * addOrderOf (B i) * b := by exact_mod_cast hb
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    simp only [mul_pow, hbr, smul_smul]
    congr 1
    ring
  rw [he]
  exact Λ.zsmul_mem hmem _

set_option maxHeartbeats 1600000 in
theorem torsion : torsionStatement.{u,v,w,z} := by
  classical
  intro N k d X V E _ _ C G A ρ m root h hm hM
  dsimp only
  let F := X.toFilteredLieGroup
  let I := G.incidence
  let M := m root
  let U := Component I M root
  let rootU : U := ⟨root, .refl⟩
  obtain ⟨hmU, q, h₁, hend, hdvd, hleast⟩ := chain N k d X V E C G A ρ m root h hm
  have hqpos (l : ℕ) (hl : l ≤ k + 1) : 0 < q l := (hleast rootU l hl).1
  obtain ⟨j, hj₁, hjk, hjump⟩ := large_jump k M q hM h₁ hend hdvd
  let Q := q j
  have hQ : 0 < Q := hqpos j (by omega)
  have hdivAux (l r : ℕ) (hlr : l + r ≤ k + 1) : q l ∣ q (l + r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      exact (ih (by omega)).trans (hdvd (l + r) (by omega))
  have hQM : Q ∣ M := by
    have e := hdivAux j (k + 1 - j) (by omega)
    rwa [show j + (k + 1 - j) = k + 1 by omega, hend] at e
  have hRatio : q (j + 1) = Q * (q (j + 1) / Q) := (Nat.mul_div_cancel' (hdvd j hjk)).symm
  have hjump' : q j ^ k * M ≤ q (j + 1) ^ k := by
    conv_rhs => rw [hRatio, mul_pow]
    exact Nat.mul_le_mul_left _ hjump
  have hMpos : 0 < M := by omega
  have hquotPos : 0 < M / Q := Nat.div_pos (Nat.le_of_dvd hMpos hQM) hQ
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  let hL' := fun l => (hL l).1
  let W := N.Algebra ⧸ (layerIdeal L (j + 1))
  let π := project L j
  let Λj := projectedSamples L hL' j G.lattice
  let proj : W →+ W ⧸ Λj := QuotientAddGroup.mk' Λj
  have hsplits (v : U) :
      ∃ s r : ℝ → N.G, X.OnGrid (Q : ℝ) G.lattice s ∧ X.OnGrid (M : ℝ) G.lattice r ∧
        ∀ t, ρ v.val t = r t * s t ∧ r t ∈ X.layer j := by
    have hmgrid := (h.1 v.val).2.1
    rw [hmU v] at hmgrid
    exact split_at_layer (ρ v.val) hQ hQM (hleast v j (by omega)).2.1 hmgrid
  choose s r hs hr hsplit using hsplits
  have hcoeff (v : U) : ∃ c : ℕ → W, ∀ t, π (r v t) = evalCoefficients j c t :=
    projected_degree L hL' j (hr v).1
  choose c hc using hcoeff
  let b (v : U) (i : ℕ) := proj ((k.factorial : ℝ) • ((Q : ℝ) ^ i • c v i))
  have hborder (v : U) (i : ℕ) (hi : i ≤ j) : addOrderOf (b v i) ∣ (M / Q) ^ i := by
    apply torsion_order_dvd L j Λj (c v) hQM hjk hi
    intro z
    rw [← hc v]
    exact sampled_projection L hL' j (hr v) (fun t => (hsplit v t).2) z
  have horderPos (v : U) (i : ℕ) (hi : i ≤ j) : 0 < addOrderOf (b v i) :=
    Nat.pos_of_dvd_of_pos (hborder v i hi) (pow_pos hquotPos _)
  have hc₀ : c rootU 0 ∈ Λj := by
    have hz := sampled_projection L hL' j (hr rootU) (fun t => (hsplit rootU t).2) 0
    change π (r rootU ((M : ℝ) * ((0 : ℤ) : ℝ))) ∈ Λj at hz
    rw [Int.cast_zero, mul_zero, hc] at hz
    rw [evalCoefficients, Finset.sum_eq_single 0] at hz
    · simpa using hz
    · intro l _ hl
      simp [zero_pow hl]
    · simp
  -- Clearing all positive-degree coefficients gives a grid in the next quotient.
  let D := ∏ i ∈ Finset.Icc 1 j, k.factorial * addOrderOf (b rootU i)
  have hD : 0 < D := Finset.prod_pos (fun i hi =>
    Nat.mul_pos (Nat.factorial_pos _) (horderPos rootU i (Finset.mem_Icc.1 hi).2))
  have hgrid := clearing_grid Λj (c rootU) k j Q hc₀
  change GridValued Λj ((Q * D : ℕ) : ℝ) (evalCoefficients j (c rootU)) at hgrid
  have hclear : QuotientSampling F G.lattice (ρ root) (j + 1) (Q * D) := by
    refine ⟨(h.1 root).2.1.1, fun z => ?_⟩
    let t : ℝ := ((Q * D : ℕ) : ℝ) * (z : ℝ)
    have hz := hgrid z
    change evalCoefficients j (c rootU) t ∈ Λj at hz
    rw [← hc rootU] at hz
    obtain ⟨g, hg, hg'⟩ := layer_of_projected_mem L hL' j G.lattice hz
    have hst := (grid_nat_dvd (dvd_mul_right Q D) (hs rootU)).2 z
    refine ⟨g * s rootU t, G.lattice.mul_mem hg hst, ?_⟩
    change ρ rootU.val t * (g * s rootU t)⁻¹ ∈ F.layer (j + 1)
    rw [(hsplit rootU t).1, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    exact hg'
  have hratioD : q (j + 1) / Q ≤ D := by
    have hmin := (hleast rootU (j + 1) (by omega)).2.2 _ (Nat.mul_pos hQ hD) hclear
    rw [hRatio] at hmin
    exact (Nat.mul_le_mul_left_iff hQ).1 hmin
  obtain ⟨i, hiI, hiMax⟩ := Finset.exists_max_image (Finset.Icc 1 j)
    (fun i => addOrderOf (b rootU i)) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hj₁⟩⟩
  have ⟨hi₁, hij⟩ := Finset.mem_Icc.1 hiI
  let n := addOrderOf (b rootU i)
  have hn : 0 < n := horderPos rootU i hij
  have hDn : D ≤ (k.factorial * n) ^ k := calc
    _ ≤ ∏ _l ∈ Finset.Icc 1 j, k.factorial * n :=
      Finset.prod_le_prod (fun l hl => Nat.mul_le_mul_left _ (hiMax l hl))
    _ = (k.factorial * n) ^ j := by simp
    _ ≤ (k.factorial * n) ^ k := Nat.pow_le_pow_right (by positivity) hjk
  have hsize : M ≤ (k.factorial * n) ^ (k * k) := by
    rw [pow_mul]
    exact hjump.trans (Nat.pow_le_pow_left (hratioD.trans hDn) _)
  obtain ⟨ℓ, hℓ⟩ := h.2
  have hbEdge (e : E)
      (hv : Relation.ReflTransGen (RetainedStep I M) root (I.src e))
      (hw : Relation.ReflTransGen (RetainedStep I M) root (I.dst e)) :
      I.q e ^ i • b ⟨I.src e, hv⟩ i = I.p e ^ i • b ⟨I.dst e, hw⟩ i := by
    let v : U := ⟨I.src e, hv⟩
    let w : U := ⟨I.dst e, hw⟩
    have he (t : ℝ) : r v ((I.q e : ℝ) * t) * s v ((I.q e : ℝ) * t) =
        (ℓ e : N.G)⁻¹ * (r w ((I.p e : ℝ) * t) * s w ((I.p e : ℝ) * t)) *
          A.rightFactor e t := by
      rw [← (hsplit v _).1, ← (hsplit w _).1]
      exact hℓ e t
    have hp := projected_edge_samples L hL' j G.lattice (ℓ e)
      (r v) (r w) (s v) (s w) (A.rightFactor e)
      (fun t => (hsplit w t).2) (fun t => (hsplit v t).2)
      (hs v) (hs w) (A.sampled e) he
    let cs l := (I.q e : ℝ) ^ l • c v l - (I.p e : ℝ) ^ l • c w l
    have hcs (t : ℝ) :
        π (r v ((I.q e : ℝ) * t)) - π (r w ((I.p e : ℝ) * t)) =
          evalCoefficients j cs t := by
      simp only [hc, evalCoefficients, cs, mul_pow, smul_sub, Finset.sum_sub_distrib, smul_smul]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro l hl <;> rw [mul_comm]
    have hcsGrid : GridValued Λj (Q : ℝ) (evalCoefficients j cs) := by
      intro z
      rw [← hcs]
      exact hp z
    have hmem := factorial_coefficient hjk cs hcsGrid i hij
    have hz : proj ((k.factorial : ℝ) • ((Q : ℝ) ^ i • cs i)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 hmem
    have hvw :
        (k.factorial : ℝ) • ((Q : ℝ) ^ i • cs i) =
          I.q e ^ i • ((k.factorial : ℝ) • ((Q : ℝ) ^ i • c v i)) -
            I.p e ^ i • ((k.factorial : ℝ) • ((Q : ℝ) ^ i • c w i)) := by
      simp only [cs, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_smul]
      congr 2 <;> ring
    rw [hvw, map_sub, map_nsmul, map_nsmul, sub_eq_zero] at hz
    exact hz
  have hstep {v w : V} (hv : Relation.ReflTransGen (RetainedStep I M) root v)
      (hw : Relation.ReflTransGen (RetainedStep I M) root w)
      (hvw : RetainedStep I M v w) :
      AddSubgroup.zmultiples (b ⟨v, hv⟩ i) = AddSubgroup.zmultiples (b ⟨w, hw⟩ i) := by
    obtain ⟨e, he, rfl, rfl⟩ := hvw
    have hdiv (u : U) : addOrderOf (b u i) ∣ M ^ i :=
      (hborder u i hij).trans (pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd hQM) _)
    have hp := (((label_primes G e).1.coprime_iff_not_dvd.2 he.1).pow i i).coprime_dvd_right
      (hdiv ⟨I.dst e, hw⟩)
    have hq := (((label_primes G e).2.coprime_iff_not_dvd.2 he.2).pow i i).coprime_dvd_right
      (hdiv ⟨I.src e, hv⟩)
    rw [← zmultiples_nsmul_of_coprime hq, ← zmultiples_nsmul_of_coprime hp, hbEdge e hv hw]
  have hgen (v : U) : AddSubgroup.zmultiples (b v i) = AddSubgroup.zmultiples (b rootU i) := by
    obtain ⟨v, hv⟩ := v
    induction hv with
    | refl => rfl
    | tail hv hw ih => exact (hstep hv (hv.tail hw) hw).symm.trans ih
  obtain ⟨φ, a, hφ, ha⟩ := cyclic_coordinates (fun v => b v i) rootU hn hgen
  refine ⟨q, i, j, n, h₁, hend, hdvd, hleast, hi₁, hij, hjk, hjump', hn,
    hborder rootU i hij, (hborder rootU i hij).trans
      (pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd hQM) _), hsize, L, hL', Λj, fun _ => Iff.rfl, c, s, r, φ, a, hφ, ?_, ?_⟩
  · intro v
    exact ⟨hs v, hr v, fun t => ⟨(hsplit v t).1, (hsplit v t).2, hc v t⟩, ha v⟩
  · intro e _ hv hw
    apply hφ
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul,
      map_nsmul, map_nsmul, ha, ha]
    exact hbEdge e hv hw

end

end LocalUniformity.SpTorsion
