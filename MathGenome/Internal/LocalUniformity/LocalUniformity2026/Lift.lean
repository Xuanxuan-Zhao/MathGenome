import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Lift
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolynomialCRT
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpReach
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpSeeds
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpRoots
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Budget
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Group
import Batteries.Tactic.OpenPrivate

open Filter
open scoped Classical BigOperators

namespace LocalUniformity.Lift

open LiftSpec SpRecordsSpec SpExpandSpec SpReachSpec SpRootsSpec SpRelationSpec SpScaleSpec
open FilteredNilmanifold (dilate)

open private grid_scale from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolynomialCRT

noncomputable section

private theorem mem_band {T : ℝ} {p : ℕ} (hp : p ∈ bandPrimes T) :
    GridDSpec.PrimeInBand T p := (Finset.mem_filter.mp hp).2

private theorem mem_records {V E : Type*} [Fintype E] (I : Incidence V E)
    (A B : Finset V) (e : E) :
    e ∈ recordsBetween I A B ↔ I.src e ∈ A ∧ I.dst e ∈ B := by
  simp [recordsBetween]

private theorem minimal_product (h target : ℝ) (good : Finset ℕ)
    (hfull : target ≤ h * ∏ p ∈ good, (p : ℝ)) :
    ∃ labels ⊆ good, target ≤ h * ∏ p ∈ labels, (p : ℝ) ∧
      ∀ p ∈ labels, h * ∏ q ∈ labels.erase p, (q : ℝ) < target := by
  induction good using Finset.strongInductionOn with
  | _ good ih =>
    by_cases hr : ∃ p ∈ good, target ≤ h * ∏ q ∈ good.erase p, (q : ℝ)
    · obtain ⟨p, hp, hcross⟩ := hr
      obtain ⟨labels, hsub, hl, he⟩ := ih _ (Finset.erase_ssubset hp) hcross
      exact ⟨labels, hsub.trans (Finset.erase_subset _ _), hl, he⟩
    · exact ⟨good, Finset.Subset.rfl, hfull, fun p hp => lt_of_not_ge fun he => hr ⟨p, hp, he⟩⟩

private theorem select_labels {T h scale Ch P m : ℝ} {good : Finset ℕ}
    (hT : 1 < T) (hh : 1 ≤ h) (hscale : 0 < scale)
    (hshort : h < scale ^ Ch) (henough : scale ^ Ch ≤ h * T ^ (m / P))
    (hcard : m / P ≤ (good.card : ℝ)) (hband : good ⊆ bandPrimes T) :
    ∃ labels ⊆ good, labels.Nonempty ∧
      (labels.card : ℝ) ≤ 1 + Ch * Real.log scale / Real.log T ∧
      scale ^ Ch ≤ (∏ p ∈ labels, (p : ℝ)) * h ∧
      (∏ p ∈ labels, (p : ℝ)) * h ≤ 2 * T * scale ^ Ch := by
  have hTp : 0 < T := by linarith
  have logTp := Real.log_pos hT
  have hp (A : Finset ℕ) (hA : A ⊆ good) :
      T ^ A.card ≤ ∏ p ∈ A, (p : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hTp.le) (fun p hp => (mem_band (hband (hA hp))).2.1)
  have hfull : scale ^ Ch ≤ h * ∏ p ∈ good, (p : ℝ) := calc
    _ ≤ h * T ^ (m / P) := henough
    _ ≤ h * T ^ good.card := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT.le hcard) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hp good Finset.Subset.rfl) (by linarith)
  obtain ⟨A, hA, hlo, hmin⟩ := minimal_product h (scale ^ Ch) good hfull
  have hne : A.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.prod_empty, mul_one] at hlo
    exact hshort.not_ge hlo
  obtain ⟨p, hpa⟩ := hne
  have he := hmin p hpa
  have hep := hp (A.erase p) ((Finset.erase_subset _ _).trans hA)
  have hn : T ^ (A.erase p).card < scale ^ Ch := calc
    _ ≤ ∏ q ∈ A.erase p, (q : ℝ) := hep
    _ ≤ h * ∏ q ∈ A.erase p, (q : ℝ) :=
      le_mul_of_one_le_left ((pow_pos hTp _).le.trans hep) hh
    _ < _ := he
  have hlog := Real.log_lt_log (pow_pos hTp _) hn
  rw [Real.log_pow, Real.log_rpow hscale] at hlog
  have hcnt := (lt_div_iff₀ logTp).2 hlog
  have hcast : ((A.erase p).card : ℝ) + 1 = (A.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hpa
  refine ⟨A, hA, ⟨p, hpa⟩, by linarith, by simpa [mul_comm] using hlo, ?_⟩
  rw [← Finset.mul_prod_erase A (fun q : ℕ => (q : ℝ)) hpa]
  have hpl := (mem_band (hband (hA hpa))).2
  have hhp : 0 ≤ h * ∏ q ∈ A.erase p, (q : ℝ) :=
    mul_nonneg (by linarith) ((pow_pos hTp _).le.trans hep)
  calc
    _ = (p : ℝ) * (h * ∏ q ∈ A.erase p, (q : ℝ)) := by ring
    _ ≤ (2 * T) * (h * ∏ q ∈ A.erase p, (q : ℝ)) := mul_le_mul_of_nonneg_right hpl.2.le hhp
    _ ≤ _ := mul_le_mul_of_nonneg_left he.le (by positivity)

private theorem card_difference {A : Type*} {R U : Finset A} (h : R ⊆ U) :
    ((U \ R).card : ℝ) + R.card = U.card := by
  exact_mod_cast Finset.card_sdiff_add_card_eq_card h

private theorem intersection_loss {J A : Type*} (s : Finset J) (U Q : Finset A)
    (R : J → Finset A) (b : ℝ)
    (hq : ∀ a, a ∈ Q ↔ a ∈ U ∧ ∀ j ∈ s, a ∈ R j)
    (hloss : ∀ j ∈ s, ((U \ R j).card : ℝ) ≤ b) :
    ((U \ Q).card : ℝ) ≤ (s.card : ℝ) * b := by
  have he : U \ Q = s.biUnion (fun j => U \ R j) := by
    ext a
    simp only [Finset.mem_sdiff, hq, Finset.mem_biUnion]
    push Not
    aesop
  rw [he]
  calc
    _ ≤ ∑ j ∈ s, (((U \ R j).card : ℝ)) := by
      exact_mod_cast (Finset.card_biUnion_le (s := s) (t := fun j => U \ R j))
    _ ≤ _ := by simpa using Finset.sum_le_sum hloss

private theorem prune {V E : Type*} [Fintype E] (I : Incidence V E) (A : Finset V)
    (R : Finset E) (r : ℝ)
    (hend : R ⊆ recordsBetween I A A)
    (hsym : ∀ e ∈ R, I.reverse e ∈ R)
    (hcard : 2 * r * (A.card : ℝ) < (R.card : ℝ)) :
    ∃ B ⊆ A, ∃ Q ⊆ R, B.Nonempty ∧ Q ⊆ recordsBetween I B B ∧
      (∀ e ∈ Q, I.reverse e ∈ Q) ∧ ∀ a ∈ B, r ≤ volume I Q {a} := by
  induction A using Finset.strongInductionOn generalizing R with
  | _ A ih =>
    by_cases hall : ∀ a ∈ A, r ≤ volume I R {a}
    · have hne : A.Nonempty := by
        by_contra hn
        have hR : R = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          have := ((mem_records I A A e).1 (hend he)).1
          simp [Finset.not_nonempty_iff_eq_empty.mp hn] at this
        simp [hR, Finset.not_nonempty_iff_eq_empty.mp hn] at hcard
      exact ⟨A, Finset.Subset.rfl, R, Finset.Subset.rfl, hne, hend, hsym, hall⟩
    · push Not at hall
      obtain ⟨a, ha, hsmall⟩ := hall
      let Q := R.filter (fun e => I.src e ≠ a ∧ I.dst e ≠ a)
      have hQR : Q ⊆ R := Finset.filter_subset _ _
      have hend' : Q ⊆ recordsBetween I (A.erase a) (A.erase a) := by
        intro e he
        have hab := (mem_records I A A e).1 (hend (hQR he))
        have hne := (Finset.mem_filter.mp he).2
        exact (mem_records I _ _ _).2 ⟨Finset.mem_erase.mpr ⟨hne.1, hab.1⟩,
          Finset.mem_erase.mpr ⟨hne.2, hab.2⟩⟩
      have hsym' : ∀ e ∈ Q, I.reverse e ∈ Q := by
        intro e he
        obtain ⟨he, hs, hd⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨hsym e he, by simpa [I.reverse_src, I.reverse_dst] using And.intro hd hs⟩
      let O := R.filter (fun e => I.src e = a)
      let D := R.filter (fun e => I.dst e = a)
      have hD : D.card ≤ O.card := by
        apply Finset.card_le_card_of_injOn I.reverse
        · intro e he
          obtain ⟨he, hd⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨hsym e he, (I.reverse_src e).trans hd⟩
        · exact I.reverse_involutive.injective.injOn
      have heq : R \ Q = O ∪ D := by
        ext e
        simp only [Q, O, D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union]
        tauto
      have hle : ((R \ Q).card : ℝ) ≤ 2 * volume I R {a} := by
        rw [heq]
        have hn := (Finset.card_union_le O D).trans (Nat.add_le_add_left hD O.card)
        simp only [volume, Finset.mem_singleton]
        exact_mod_cast (show (O ∪ D).card ≤ 2 * O.card by omega)
      have hsum : ((R \ Q).card : ℝ) + Q.card = R.card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hQR
      have hasum : ((A.erase a).card : ℝ) + 1 = A.card := by
        exact_mod_cast Finset.card_erase_add_one ha
      have hcard' : 2 * r * ((A.erase a).card : ℝ) < Q.card := by
        rw [← hasum, mul_add, mul_one] at hcard
        linarith
      obtain ⟨B, hB, Q', hQ', hn, he, hs, hm⟩ :=
        ih _ (Finset.erase_ssubset ha) Q hend' hsym' hcard'
      exact ⟨B, hB.trans (Finset.erase_subset _ _), Q', hQ'.trans hQR, hn, he, hs, hm⟩

universe u v w z

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}

private theorem adapted_scale {F : FilteredLieGroup N k} {g : ℝ → N.G}
    (hg : F.IsAdapted g) (a : ℝ) : F.IsAdapted (fun t => g (a * t)) := by
  simpa only [add_zero] using Word.affine N k F a 0 g hg

private theorem dilate_diameter {F : FilteredLieGroup N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {I : ShortInterval} {D P : ℝ} {g : ℝ → N.G}
    (hP : 0 < P) (hg : HasDiameter F b I D g) :
    HasDiameter F b ⟨P * I.v, P * I.length⟩ D (fun t => g (t / P)) := by
  obtain ⟨hb, hI, hD, ha, c, hc, hh⟩ := hg
  refine ⟨hb, mul_pos hP hI, hD, ?_, c, fun t => ?_, hh⟩
  · simpa only [dilate, div_eq_inv_mul] using adapted_scale ha P⁻¹
  · have he : (t / P - I.v) / I.length = (t - P * I.v) / (P * I.length) := by
      field_simp
    simpa only [he] using hc (t / P)

private theorem on_unit_grid {F : FilteredLieGroup N k} {Λ : Subgroup N.G}
    (s : Finset ℕ) (hs : s.Nonempty) (hprime : ∀ p ∈ s, p.Prime) (g : ℝ → N.G)
    (hg : ∀ p ∈ s, F.OnGrid ((∏ q ∈ s.erase p, q : ℕ) : ℝ) Λ g) :
    F.OnGrid 1 Λ g := by
  have hpos (p : ℕ) : 0 < ∏ q ∈ s.erase p, q :=
    Finset.prod_pos fun q hq => (hprime q (Finset.mem_of_mem_erase hq)).pos
  obtain ⟨p, hp⟩ := hs
  obtain ⟨m, hm, hgrid, _, hdiv⟩ :=
    PolynomialCRT.leastSamplingInteger F Λ g ⟨_, hpos p, hg p hp⟩
  have hm1 : m = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hne
    have hqn : q.Prime := hq
    have hd (j : ℕ) (hj : j ∈ s) : q ∣ ∏ a ∈ s.erase j, a :=
      hqm.trans ((hdiv _ (hpos j)).mp (hg j hj))
    have hf (j : ℕ) (hj : j ∈ s) : q ∈ s.erase j := by
      obtain ⟨a, ha, hqa⟩ := (Prime.dvd_finsetProd_iff hqn.prime id).mp (hd j hj)
      have hea := ((Nat.dvd_prime (hprime a (Finset.mem_of_mem_erase ha))).mp hqa).resolve_left hqn.ne_one
      rwa [hea]
    exact Finset.notMem_erase q s (hf q (Finset.mem_of_mem_erase (hf p hp)))
  simpa [hm1] using hgrid

private theorem corrections {F : FilteredLieGroup N k} {Λ : Subgroup N.G}
    (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime) (δ : ℕ → ℝ → N.G)
    (hδ : ∀ p ∈ s, F.OnGrid 1 Λ (δ p)) :
    ∃ Δ : ℝ → N.G, F.OnGrid 1 Λ Δ ∧
      ∀ p ∈ s, F.OnGrid ((p : ℝ)⁻¹) Λ ((δ p)⁻¹ * Δ) := by
  let f := (Fintype.equivFin ↥s).symm
  obtain ⟨Δ, hΔ, hc⟩ := PolynomialCRT.simultaneous F Λ
    (fun j => (f j).val) (fun j => δ (f j).val)
    (fun j => (hprime _ (f j).property).pos)
    (fun j j' hj => (hprime _ (f j).property).coprime_iff_not_dvd.mpr (by
      intro h
      have he := ((Nat.dvd_prime (hprime _ (f j').property)).mp h).resolve_left
        (hprime _ (f j).property).ne_one
      exact hj (f.injective (Subtype.ext he))))
    (fun j => hδ _ (f j).property)
  refine ⟨Δ, hΔ, fun p hp => ?_⟩
  simpa using hc (f.symm ⟨p, hp⟩)


private theorem assemble_edge (G : ComparisonGraph X d V E C)
    (s : Finset ℕ) (hs : s.Nonempty) (hprime : ∀ p ∈ s, p.Prime)
    (e : E) (g : V → ℝ → N.G)
    (hga : X.IsAdapted (g (G.incidence.src e)))
    (hgb : X.IsAdapted (g (G.incidence.dst e)))
    (hlocal : ∀ ell ∈ s,
      ∃ (a b α β r : ℝ → N.G),
        X.OnGrid 1 G.lattice α ∧ X.OnGrid 1 G.lattice β ∧ X.OnGrid 1 G.lattice r ∧
        (∀ t, g (G.incidence.src e) ((∏ q ∈ s.erase ell, (q : ℝ)) * t) = a t * α t) ∧
        (∀ t, g (G.incidence.dst e) ((∏ q ∈ s.erase ell, (q : ℝ)) * t) = b t * β t) ∧
        ∀ t, a ((G.incidence.q e : ℝ) * t) =
          G.error e (t / (ell : ℝ)) * b ((G.incidence.p e : ℝ) * t) * r t) :
    ∃ ρ : ℝ → N.G, X.OnGrid 1 G.lattice ρ ∧
      ∀ t, dilate (G.incidence.q e : ℝ) (g (G.incidence.src e)) t =
        G.error e (t / (∏ p ∈ s, (p : ℝ))) *
          dilate (G.incidence.p e : ℝ) (g (G.incidence.dst e)) t * ρ t := by
  let I := G.incidence
  let P := ∏ p ∈ s, (p : ℝ)
  let L := (fun t => G.error e (t / P)) * dilate (I.p e : ℝ) (g (I.dst e))
  let R := dilate (I.q e : ℝ) (g (I.src e))
  let ρ := L⁻¹ * R
  have hp (j : ℕ) (hj : j ∈ s) : 0 < (j : ℝ) := by exact_mod_cast (hprime j hj).pos
  have hP : 0 < P := Finset.prod_pos hp
  have hadapted := Word.adaptedGroup N k X.toFilteredLieGroup
  have hR : X.IsAdapted R := adapted_scale hga _
  have hL : X.IsAdapted L := by
    apply hadapted.2.1
    · simpa only [dilate, div_eq_inv_mul] using
        adapted_scale (G.comparison e).2.2.2.2.2.1.2.2.2.1 P⁻¹
    · exact adapted_scale hgb _
  have hρ : X.IsAdapted ρ := hadapted.2.1 _ _ (hadapted.2.2 _ hL) hR
  -- Evaluate on each erased-product grid. The left error becomes exactly
  -- the one in the individual comparison at the corresponding label.
  refine ⟨ρ, on_unit_grid s hs hprime ρ (fun ell hell => ?_), fun t => ?_⟩
  · refine ⟨hρ, fun n => ?_⟩
    obtain ⟨a, b, α, β, r, hα, hβ, hr, ha, hb, hab⟩ := hlocal ell hell
    let M := ∏ j ∈ s.erase ell, (j : ℝ)
    have hM : 0 < M := Finset.prod_pos fun j hj => hp j (Finset.mem_of_mem_erase hj)
    have hPM : P = (ell : ℝ) * M := (Finset.mul_prod_erase s (fun j : ℕ => (j : ℝ)) hell).symm
    have hcast : ((∏ j ∈ s.erase ell, j : ℕ) : ℝ) = M := by simp [M]
    have hdiv : M * (n : ℝ) / P = (n : ℝ) / (ell : ℝ) := by
      rw [hPM]
      field_simp
    have hl : L (M * (n : ℝ)) =
        G.error e ((n : ℝ) / (ell : ℝ)) *
          (b ((I.p e : ℝ) * (n : ℝ)) * β ((I.p e : ℝ) * (n : ℝ))) := by
      simp only [L, Pi.mul_apply, dilate, hdiv]
      rw [show (I.p e : ℝ) * (M * (n : ℝ)) = M * ((I.p e : ℝ) * (n : ℝ)) by ring, hb]
    have hrr : R (M * (n : ℝ)) =
        a ((I.q e : ℝ) * (n : ℝ)) * α ((I.q e : ℝ) * (n : ℝ)) := by
      simp only [R, dilate]
      rw [show (I.q e : ℝ) * (M * (n : ℝ)) = M * ((I.q e : ℝ) * (n : ℝ)) by ring, ha]
    have heq : ρ (M * (n : ℝ)) =
        (β ((I.p e : ℝ) * (n : ℝ)))⁻¹ * r (n : ℝ) * α ((I.q e : ℝ) * (n : ℝ)) := by
      simp only [ρ, Pi.mul_apply, Pi.inv_apply, hl, hrr]
      have hab' := hab (n : ℝ)
      change a ((I.q e : ℝ) * (n : ℝ)) = _ at hab'
      rw [hab']
      exact (show ∀ x y a b r : N.G, (x * (y * b))⁻¹ * (x * y * r * a) = b⁻¹ * r * a by
        intro x y a b r
        group) _ _ _ _ _
    rw [hcast, heq]
    exact G.lattice.mul_mem
      (G.lattice.mul_mem
        (G.lattice.inv_mem (by simpa using hβ.2 ((I.p e : ℤ) * n)))
        (by simpa using hr.2 n))
      (by simpa using hα.2 ((I.q e : ℤ) * n))
  · change R t = L t * ((L t)⁻¹ * R t)
    group

set_option maxHeartbeats 1200000 in
theorem assemble.{a,b,c,e} : assembleStatement.{a,b,c,e} := by
  intro N k d X V E _ _ C G U labels P B Ch η
  dsimp only
  intro hT hh hCh hP hB hd hU hm hη hηmax hshort henough hbudget hroots
  let n : ℝ := U.card
  let m : ℝ := primeCount G.T
  let s := S G.Y G.windows.length
  let I := G.incidence
  let cost := B * s ^ (-(10 : ℝ))
  let EU := recordsBetween I U U
  let dU := density G U
  have hscale : 0 < graphScale G := div_pos G.Y_pos G.windows.length_pos
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Finset.card_pos.mpr hU
  obtain ⟨Dstar, Droot, good, _, _, _, _, _, hgood, hgoodcard, hgoodroot⟩ := hroots
  obtain ⟨pick, hpick, hpickne, hpickcard, hlo, hhi⟩ :=
    select_labels hT hh hscale hshort henough hgoodcard hgood
  let Pn := ∏ p ∈ pick, p
  have hpband := hpick.trans hgood
  have hpprime (p : ℕ) (hp : p ∈ pick) := (mem_band (hpband hp)).1
  have hPn : 0 < Pn := Finset.prod_pos fun p hp => (hpprime p hp).pos
  have hPnp : 0 < (Pn : ℝ) := by exact_mod_cast hPn
  have hPnc : (Pn : ℝ) = ∏ p ∈ pick, (p : ℝ) := by simp [Pn]
  have hdata (p : ↥pick) := hgoodroot p (hpick p.property)
  choose assigned fine bad retained root δ right hdata using hdata
  let A := U.filter (fun a => ∀ j ∈ (Finset.univ : Finset ↥pick), a ∈ assigned j)
  let R := EU.filter (fun e => ∀ j ∈ (Finset.univ : Finset ↥pick), e ∈ retained j)
  have hA : A ⊆ U := Finset.filter_subset _ _
  have hR : R ⊆ EU := Finset.filter_subset _ _
  have ha (a : V) (ha : a ∈ A) (j : ↥pick) : a ∈ assigned j :=
    (Finset.mem_filter.mp ha).2 j (Finset.mem_univ j)
  have he (e : E) (he : e ∈ R) (j : ↥pick) : e ∈ retained j :=
    (Finset.mem_filter.mp he).2 j (Finset.mem_univ j)
  have hroot (j : ↥pick) (a : V) (ham : a ∈ A) :=
    (hdata j).2.2.2.2.2.2.2.2.1 a (ha a ham j)
  have hedge (j : ↥pick) (e : E) (hmem : e ∈ R) :=
    (hdata j).2.2.2.2.2.2.2.2.2 e (he e hmem j)
  have hend (e : E) (hmem : e ∈ R) : I.src e ∈ A ∧ I.dst e ∈ A := by
    have hAU := (mem_records I U U e).mp (hR hmem)
    exact ⟨Finset.mem_filter.mpr ⟨hAU.1, fun j _ => (hedge j e hmem).1⟩,
      Finset.mem_filter.mpr ⟨hAU.2, fun j _ => (hedge j e hmem).2.1⟩⟩
  have hsym (e : E) (hmem : e ∈ R) : I.reverse e ∈ R := by
    have hAU := (mem_records I U U e).mp (hR hmem)
    refine Finset.mem_filter.mpr ⟨(mem_records I U U _).mpr ?_, fun j _ => ?_⟩
    · simpa [I.reverse_src, I.reverse_dst] using And.intro hAU.2 hAU.1
    · exact (hdata j).2.2.2.2.2.1 e (he e hmem j)
  have hAE : SymmetricRecords G A R :=
    ⟨fun e he => (mem_records I A A e).mpr (hend e he), hsym⟩
  have hcost : 0 ≤ cost := mul_nonneg hB (Real.rpow_nonneg (by
    change 0 ≤ Real.log (graphScale G)
    have hg : 1 < graphScale G := lt_of_not_ge fun hle =>
      (hh.trans_lt hshort).not_ge (Real.rpow_le_one hscale.le hle hCh.le)
    exact (Real.log_pos hg).le) _)
  have hc : (pick.card : ℝ) * cost ≤ η * dU := by
    calc
      _ ≤ (1 + Ch * s / Real.log G.T) * cost := mul_le_mul_of_nonneg_right hpickcard hcost
      _ = (1 + Ch * s / Real.log G.T) * B * s ^ (-(10 : ℝ)) := by ring
      _ ≤ _ := hbudget
  have hAloss : ((U \ A).card : ℝ) ≤ η * dU * n := by
    have hb := intersection_loss (Finset.univ : Finset ↥pick) U A assigned (cost * n) (fun _ => Finset.mem_filter)
      (fun j _ => (hdata j).2.2.2.2.2.2.1)
    rw [Finset.card_univ, Fintype.card_coe, ← mul_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hc hn.le)
  have hRloss : (EU.card : ℝ) - R.card ≤ η * dU * n * m ^ 2 := by
    have hpart : ∀ j : ↥pick, ((EU \ retained j).card : ℝ) + (retained j).card = EU.card := by
      intro j
      exact card_difference ((hdata j).2.2.2.2.1.trans (hdata j).2.1)
    have hsum := card_difference hR
    have hbound : ((EU \ R).card : ℝ) ≤ ((Finset.univ : Finset ↥pick).card : ℝ) * (cost * n * m ^ 2) :=
      intersection_loss _ _ R retained _ (fun _ => Finset.mem_filter) (fun j _ => by
        have hj := (hdata j).2.2.2.2.2.2.2.1
        change (EU.card : ℝ) - (retained j).card ≤ cost * n * m ^ 2 at hj
        linarith only [hj, hpart j])
    calc
      (EU.card : ℝ) - R.card = ((EU \ R).card : ℝ) := by linarith only [hsum]
      _ ≤ _ := hbound
      _ = (pick.card : ℝ) * cost * (n * m ^ 2) := by
        rw [Finset.card_univ, Fintype.card_coe]
        ring
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc (show 0 ≤ n * m ^ 2 by positivity)
  have hcount : (EU.card : ℝ) = dU * n * m ^ 2 := by
    have hnm : n * m ^ 2 ≠ 0 := by positivity
    change _ = (EU.card : ℝ) / (n * m ^ 2) * n * m ^ 2
    rw [mul_assoc, div_mul_cancel₀ _ hnm]
  have hhalf : dU * n * m ^ 2 / 2 ≤ (R.card : ℝ) := by
    have hf := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hηmax hd.le) hn.le)
      (sq_nonneg m)
    linarith only [hRloss, hcount, hf]
  have hprune : 2 * (dU / 8 * m ^ 2) * (A.card : ℝ) < (R.card : ℝ) := by
    have hAn : (A.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Finset.card_le_card hA
    have hpos : 0 < dU * n * m ^ 2 := by positivity
    have hle := mul_le_mul_of_nonneg_left hAn (show 0 ≤ 2 * (dU / 8 * m ^ 2) by positivity)
    nlinarith only [hle, hhalf, hpos]
  obtain ⟨A', hA', R', hR', hA'ne, hend', hsym', hdeg'⟩ :=
    prune I A R _ hAE.1 hAE.2 hprune
  let δ' (a : V) (j : ℕ) := if hj : j ∈ pick then δ ⟨j, hj⟩ a else 1
  have hδ' (a : V) (ham : a ∈ A) (p : ℕ) (hp : p ∈ pick) : X.OnGrid 1 G.lattice (δ' a p) := by
    simpa [δ', hp] using (hroot ⟨p, hp⟩ a ham).choose_spec.2.2.1
  have hchoice (a : V) : ∃ Δ : ℝ → N.G, a ∈ A →
      X.OnGrid 1 G.lattice Δ ∧
        ∀ p ∈ pick, X.OnGrid ((p : ℝ)⁻¹) G.lattice ((δ' a p)⁻¹ * Δ) := by
    by_cases ham : a ∈ A
    · obtain ⟨Δ, hΔ⟩ := corrections pick hpprime (δ' a) (hδ' a ham)
      exact ⟨Δ, fun _ => hΔ⟩
    · exact ⟨1, fun ha => (ham ha).elim⟩
  choose Δ hΔ using hchoice
  let g (a : V) := dilate ((Pn : ℝ)⁻¹) (G.windows.trajectory a * Δ a)
  have hg (a : V) (ham : a ∈ A) : X.IsAdapted (g a) := adapted_scale
    ((Word.adaptedGroup N k X.toFilteredLieGroup).2.1 _ _ (G.windows.adapted a) (hΔ a ham).1.1) _
  have hrescale (a : V) (ham : a ∈ A) (ell : ℕ) (hell : ell ∈ pick) :
      ∃ α : ℝ → N.G, X.OnGrid 1 G.lattice α ∧
        ∀ t, g a ((∏ p ∈ pick.erase ell, (p : ℝ)) * t) = root ⟨ell, hell⟩ a t * α t := by
    let r := ∏ p ∈ pick.erase ell, (p : ℝ)
    have hr : 0 < r := Finset.prod_pos fun p hp => by
      exact_mod_cast (hpprime p (Finset.mem_of_mem_erase hp)).pos
    have hel : 0 < (ell : ℝ) := by exact_mod_cast (hpprime ell hell).pos
    have hpr : (Pn : ℝ) = (ell : ℝ) * r :=
      hPnc.trans (Finset.mul_prod_erase pick (fun p : ℕ => (p : ℝ)) hell).symm
    let α := dilate ((ell : ℝ)⁻¹) ((δ ⟨ell, hell⟩ a)⁻¹ * Δ a)
    have hα := (hΔ a ham).2 ell hell
    have hα' : X.OnGrid 1 G.lattice α := by
      apply (grid_scale (inv_ne_zero hel.ne') 1).2
      simpa [δ', hell] using hα
    refine ⟨α, hα', fun t => ?_⟩
    have htime : (Pn : ℝ)⁻¹ * (r * t) = (ell : ℝ)⁻¹ * t := by
      rw [hpr]
      field_simp
    have hanchor := (hroot ⟨ell, hell⟩ a ham).choose_spec.2.2.2 ((ell : ℝ)⁻¹ * t)
    simp only [dilate, mul_inv_cancel_left₀ hel.ne'] at hanchor
    change (G.windows.trajectory a * Δ a) ((Pn : ℝ)⁻¹ * (r * t)) = _
    rw [htime]
    simp only [Pi.mul_apply, α, dilate, Pi.inv_apply, hanchor]
    exact (show ∀ x y z : N.G, x * z = (x * y) * (y⁻¹ * z) by
      intro x y z
      group) _ _ _
  have hEdgeChoice (e : E) :
      ∃ ρ : ℝ → N.G, e ∈ R → X.OnGrid 1 G.lattice ρ ∧
        ∀ t, dilate (I.q e : ℝ) (g (I.src e)) t =
          G.error e (t / (Pn : ℝ)) * dilate (I.p e : ℝ) (g (I.dst e)) t * ρ t := by
    by_cases hmem : e ∈ R
    · obtain ⟨ha, hb⟩ := hend e hmem
      obtain ⟨ρ, hρ, hcomp⟩ := assemble_edge G pick hpickne hpprime e g (hg _ ha) (hg _ hb)
        (fun ell hell => by
          obtain ⟨α, hα, hga⟩ := hrescale _ ha ell hell
          obtain ⟨β, hβ, hgb⟩ := hrescale _ hb ell hell
          exact ⟨root ⟨ell, hell⟩ (I.src e), root ⟨ell, hell⟩ (I.dst e),
            α, β, right ⟨ell, hell⟩ e, hα, hβ, (hedge ⟨ell, hell⟩ e hmem).2.2.1,
            hga, hgb, (hedge ⟨ell, hell⟩ e hmem).2.2.2⟩)
      exact ⟨ρ, fun _ => ⟨hρ, by simpa only [hPnc] using hcomp⟩⟩
    · exact ⟨1, fun he => (hmem he).elim⟩
  choose ρ hρ using hEdgeChoice
  refine ⟨pick, Pn, A, A', R, R', Δ, g, ρ, hpickne, hpband, rfl, hPn, hpickcard,
    by simpa only [hPnc] using hlo, by simpa only [hPnc] using hhi,
    hA, hAE, hAloss, hRloss, hhalf, hA'ne, hA', hR', ⟨hend', hsym'⟩, hdeg',
    fun a ham => ⟨(hΔ a ham).1, hg a ham, rfl, fun t => ?_⟩, fun e hem => ?_⟩
  · simp only [g, dilate, inv_mul_cancel_left₀ hPnp.ne', Pi.mul_apply]
  · obtain ⟨hρ, hc⟩ := hρ e hem
    refine ⟨hρ, hc, ?_, ?_⟩
    · convert dilate_diameter hPnp (G.comparison e).2.2.2.2.2.1 using 1
      simp [ShortInterval.divide, window, mul_div_assoc]
    · convert dilate_diameter hPnp (G.comparison e).2.2.2.2.2.2 using 1
      simp [ShortInterval.divide, window, mul_div_assoc]


open private compareScales from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Budget
open private envelope_mono envelope_one_le inv_bound cut_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpReach

private theorem band_eq (T : ℝ) (hT : 0 < T) : bandPrimes T = GramSpec.primeBand T true false := by
  ext p
  simp only [bandPrimes, GramSpec.primeBand, primesUpTo, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Icc, Nat.lt_ceil, GridDSpec.PrimeInBand, ↓reduceIte, Bool.false_eq_true]
  constructor
  · rintro ⟨_, hp, hl, hu⟩
    exact ⟨⟨⟨hp.pos, (Nat.le_floor_iff (by positivity)).2 hu.le⟩, hp⟩, hl, hu⟩
  · rintro ⟨⟨_, hp⟩, hl, hu⟩
    exact ⟨hu, hp, hl, hu⟩

private theorem envelope_power {q x K : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K)
    (j : ℕ) (ht : 2 + Real.log K + j ≤ tStar x) :
    K * spectralEnvelope q x ^ j ≤ spectralEnvelope (q + 1) x := by
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
  have ht' : 1 ≤ tStar x := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hp := Real.one_le_rpow ht' hq
  have hmul := mul_le_mul_of_nonneg_right ht (show 0 ≤ tStar x ^ q by positivity)
  have hml := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 + Real.log K by linarith)
  unfold spectralEnvelope
  rw [← Real.exp_nat_mul, ← Real.exp_log (zero_lt_one.trans_le hK), ← Real.exp_add,
    Real.rpow_add (zero_lt_one.trans_le ht'), Real.rpow_one]
  exact Real.exp_le_exp.mpr (by nlinarith only [hmul, hml])

private theorem scale_lower {x s : ℝ} (hL : 4 ≤ L x) (hscale : L x ≤ 2 * s) :
    Real.exp (Real.exp (tStar x) / 2) ≤ s := by
  have hlog : 0 < Real.log (L x) := Real.log_pos (by linarith)
  unfold tStar
  rw [Real.exp_log hlog]
  have hpos : 0 < L x := by linarith
  have hr : Real.exp (Real.log (L x) / 2) = L x ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring
  rw [hr, ← Real.sqrt_eq_rpow]
  have hsqrt := Real.sq_sqrt hpos.le
  have hroot : 2 ≤ Real.sqrt (L x) := by
    by_contra! hh
    nlinarith [Real.sqrt_nonneg (L x)]
  nlinarith [mul_nonneg (show 0 ≤ Real.sqrt (L x) - 2 by linarith) (Real.sqrt_nonneg (L x))]

private theorem closure_budget {s T m P b h scale dU Ch : ℝ}
    (hs : 2 ≤ s) (hc : 0 < Ch) (hc' : Ch + 2 ≤ s) (hT : 1 ≤ Real.log T)
    (hTp : 0 < T) (hscale : 0 < scale) (hsdef : s = Real.log scale) (hh : 1 ≤ h)
    (hm : s ^ (1000 : ℕ) ≤ m) (hP : 0 < P) (hPs : P ≤ s) (hb : 0 ≤ b) (hbs : b ≤ s)
    (hd : s⁻¹ ≤ dU) :
    scale ^ Ch ≤ h * T ^ (m / P) ∧
      (1 + Ch * s / Real.log T) * b * s ^ (-(10 : ℝ)) ≤ s⁻¹ * dU := by
  have hs' : 0 < s := by linarith
  have hT' : 0 < Real.log T := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hmul : Ch * s * P ≤ m := calc
    _ ≤ s ^ (3 : ℕ) := by
      calc
        _ ≤ s * s * s := mul_le_mul (mul_le_mul (by linarith : Ch ≤ s) le_rfl hs'.le hs'.le)
          hPs hP.le (by positivity)
        _ = _ := by ring
    _ ≤ _ := (pow_le_pow_right₀ hs1 (by omega : 3 ≤ 1000)).trans hm
  have hdv := (le_div_iff₀ hP).2 hmul
  have hlog : Ch * s ≤ (m / P) * Real.log T :=
    hdv.trans (le_mul_of_one_le_right (div_nonneg ((pow_nonneg hs'.le _).trans hm) hP.le) hT)
  constructor
  · have he : scale ^ Ch ≤ T ^ (m / P) := by
      rw [Real.rpow_def_of_pos hscale, Real.rpow_def_of_pos hTp]
      exact Real.exp_le_exp.mpr (by rw [← hsdef]; simpa only [mul_comm] using hlog)
    exact he.trans (le_mul_of_one_le_left (Real.rpow_nonneg hTp.le _) hh)
  · have hnum : 0 ≤ Ch * s := mul_nonneg hc.le hs'.le
    have hdiv : Ch * s / Real.log T ≤ Ch * s := div_le_self hnum hT
    have hfront : 1 + Ch * s / Real.log T ≤ s ^ (2 : ℕ) := by
      nlinarith only [hdiv, hs, mul_le_mul_of_nonneg_right hc' hs'.le]
    have hfront0 : 0 ≤ 1 + Ch * s / Real.log T := by positivity
    rw [Real.rpow_neg hs'.le, show s ^ (10 : ℝ) = s ^ (10 : ℕ) from Real.rpow_natCast s 10]
    calc
      _ ≤ s ^ (2 : ℕ) * s * (s ^ (10 : ℕ))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hfront hbs hb (by positivity)) (by positivity)
      _ = s ^ (3 : ℕ) / s ^ (10 : ℕ) := by ring
      _ ≤ s⁻¹ * s⁻¹ := by
        have hpow := pow_le_pow_right₀ hs1 (by omega : 5 ≤ 10)
        apply (div_le_iff₀ (pow_pos hs' _)).2
        calc
          s ^ (3 : ℕ) = (s⁻¹ * s⁻¹) * s ^ (5 : ℕ) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)


private theorem obstruction_mono {b : Module.Basis (Fin d) ℝ N.Algebra}
    {g : ℝ → N.G} {I : ShortInterval} {A B : ℝ} (hAB : A ≤ B)
    (h : GridDSpec.UnitGridObstruction X b g I A) :
    GridDSpec.UnitGridObstruction X b g I B := by
  obtain ⟨χ, hm, hI, hA, hg, hχ, hhor, hint, hheight, E, P, hE, hP,
    ⟨coeff, hcoeff, hbound⟩, hgrid, heq⟩ := h
  refine ⟨χ, hm, hI, hA.trans hAB, hg, hχ, hhor, hint, ?_, E, P, hE, hP,
    ⟨coeff, hcoeff, fun j hj => (hbound j hj).trans hAB⟩, hgrid, heq⟩
  intro i
  obtain ⟨a, ha, hM⟩ := hheight i
  exact ⟨a, ha, hM.trans hAB⟩

open Asymptotics

set_option maxHeartbeats 2000000 in
private theorem liftingFixedOfRoots.{f,a,b,c,e}
    (roots : rootsSpectralStatement.{f,a,b,c,e}) : liftingStatement.{f,a,b,c,e} := by
  intro D k d Δ hstruct hd hwidth
  obtain ⟨bgB, cB, CB, hbgB, _, hcB, hCB, hterminal⟩ := Budget.terminalBudget D k Δ hstruct hwidth
  obtain ⟨Cabs, _, hreach⟩ := SpReach.reach_conditional
    (SpExpand.expansion : expansionStatement.{f,a,b,c,e})
  obtain ⟨bgR, hbgR, hgraphs⟩ := hreach D k Δ hstruct hwidth
  refine ⟨max bgB bgR, hbgB.trans_le (le_max_left ..), ?_⟩
  intro ι l x bStar B hx hbg hB N X V E instV instE C G H hY hh hT Q₀ K d₀ hQ₀ hinit
  let Y := fun j => (G j).Y
  let h := fun j => (G j).windows.length
  let T := fun j => (G j).T
  let s := fun j => S (Y j) (h j)
  let m := fun j => (primeCount (T j) : ℝ)
  let n := fun j => graphScale (G j)
  have hn (j : ι) : 0 < n j := div_pos (G j).Y_pos (G j).windows.length_pos
  have hLb : Tendsto (fun j => L (x j)) l atTop := Real.tendsto_log_atTop.comp hx
  have ht : Tendsto (fun j => tStar (x j)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hLb)
  have hge := ht.eventually_ge_atTop 1
  obtain ⟨_, hequiv, hsubpower, _⟩ := Budget.logarithmicBudget l x Y h hx hY hh
  have hs := hequiv.symm.tendsto_atTop hLb
  have hcmp := compareScales hx hequiv
  obtain ⟨cₕ, hcₕ, hband⟩ := hT
  obtain ⟨hterm, hgram⟩ := hterminal l x Y h T bStar B cₕ hx hY hh
    (by linarith [le_max_left bgB bgR]) hB hcₕ hband
  have hterminal' : ∀ᶠ j in l, 2 ≤ s j ∧ s j ≤ T j ∧ T j ^ (10 : ℕ) ≤ h j ∧
      s j ^ (1000 : ℕ) ≤ m j ∧ Real.exp 1 ≤ T j := by
    filter_upwards [hterm, hs.eventually_ge_atTop (max 2 (Real.exp 1))] with j hj hsj
    have hs2 := (le_max_left _ _).trans hsj
    have hb1 : 1 ≤ bgB := by
      have := (le_max_left _ _).trans_lt hbgB
      linarith
    have hst := (show s j ≤ s j ^ bgB by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ s j by linarith) hb1).trans hj.1
    have hcount := (hj.2.2 true false).2.2
    rw [← band_eq _ (G j).T_pos] at hcount
    change (s j) ^ ((1000 : ℕ) : ℝ) ≤ m j at hcount
    rw [Real.rpow_natCast] at hcount
    exact ⟨hs2, hst, hj.2.1, hcount, ((le_max_right _ _).trans hsj).trans hst⟩
  have hvol := hinit.mono fun _ hj => hj.2.2.2.2
  obtain ⟨Cmix, hCmix, hmix, hsets⟩ :=
    hgraphs l x bStar B hx (by linarith [le_max_right bgB bgR]) hB (fun _ => hd) C G
      hY hh ⟨cₕ, hcₕ, hband⟩ Q₀ hQ₀ (hinit.mono fun _ hj => hj.2.2.2.1)
  obtain ⟨cStar, dStar, hcStar, hdStar, hcutoff⟩ := hsets K d₀ hvol
  obtain ⟨Qd, hQd, hdBound⟩ := hdStar
  obtain ⟨Qc, hQc, hcBound⟩ := hcStar
  obtain ⟨Qmix, hQmix, hmixBound⟩ := hCmix
  -- The seed budget uses the lower density bound, before choosing the cutoff.
  let Qseed := max Q₀ Qd
  have hQseed : 0 < Qseed := hQ₀.trans_le (le_max_left ..)
  let Rseed := fun j => spectralEnvelope Qseed (x j)
  have hRseed : IsSpectralBound l x Rseed :=
    ⟨Qseed, hQseed, Eventually.of_forall fun j => by
      simp [Rseed, abs_of_pos (Real.exp_pos _), spectralEnvelope]⟩
  obtain ⟨Kseed, hKseed, hseeds⟩ :=
    (SpSeeds.producingSeeds : SpSeedsSpec.producingSeedsStatement.{a,b,c,e,f}) k d
  let c₀ := fun j => (2 * Rseed j ^ Kseed)⁻¹
  let c₂ := fun j => (Rseed j ^ Kseed)⁻¹
  let Qc₀ := Qseed + 1
  have hQc₀ : 0 < Qc₀ := by dsimp [Qc₀]; linarith
  have hc₀Bound : ∀ᶠ j in l, (spectralEnvelope Qc₀ (x j))⁻¹ ≤ c₀ j := by
    filter_upwards [ht.eventually_ge_atTop (2 + Real.log 2 + Kseed)] with j hj
    exact inv_anti₀ (mul_pos (by norm_num) (pow_pos (Real.exp_pos _) _))
      (envelope_power hQseed.le (by norm_num) Kseed hj)
  obtain ⟨t₀, c₁, Qt, Q₁, p, hQt, hQ₁, hp, hreachData⟩ := hcutoff c₀ Qc₀ hQc₀ hc₀Bound
  let q := max (max Qc₀ Qmix) (max (max Qc Qd) (max Qt Q₁))
  have hq0 : Qc₀ ≤ q := by dsimp [q]; exact (le_max_left ..).trans (le_max_left ..)
  have hqmix : Qmix ≤ q := by dsimp [q]; exact (le_max_right ..).trans (le_max_left ..)
  have hqc : Qc ≤ q := by dsimp [q]; exact (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))
  have hqd : Qd ≤ q := by dsimp [q]; exact (le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..))
  have hq1 : Q₁ ≤ q := by dsimp [q]; exact (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hq : 0 < q := hQc₀.trans_le hq0
  let r := fun j => spectralEnvelope q (x j)
  let R := fun j => spectralEnvelope (q + 1) (x j)
  let K' := max 1 K
  let Kbig := max 8 (max K' (4 * K' / cutConstant))
  have hKb : 1 ≤ Kbig := (by norm_num : (1 : ℝ) ≤ 8).trans (le_max_left ..)
  have hKK : K ≤ Kbig := (le_max_right 1 K).trans ((le_max_left ..).trans (le_max_right ..))
  let β := fun j => (4 * K' / cutConstant * r j ^ (2 : ℕ))⁻¹
  have hlarge : ∀ᶠ j in l, Kbig * r j ^ (2 : ℕ) ≤ R j := by
    filter_upwards [ht.eventually_ge_atTop (2 + Real.log Kbig + (2 : ℕ))] with j hj
    exact envelope_power hq.le hKb 2 hj
  have hR : IsSpectralBound l x R :=
    ⟨q + 1, by linarith, Eventually.of_forall fun j => by
      simp [R, abs_of_pos (Real.exp_pos _), spectralEnvelope]⟩
  have hR2 : ∀ᶠ j in l, 2 ≤ R j := by
    filter_upwards [hlarge, hge] with j hj htj
    have hr : 1 ≤ r j := envelope_one_le htj
    exact (show (2 : ℝ) ≤ Kbig * r j ^ (2 : ℕ) by
      have he : 8 ≤ Kbig := le_max_left ..; nlinarith [sq_nonneg (r j - 1)]).trans hj
  have hseedScale : ∀ᶠ j in l, 2 ≤ Rseed j ∧ 0 < T j ∧ T j ^ (10 : ℕ) ≤ h j ∧
      s j ^ (1000 : ℕ) ≤ m j := by
    filter_upwards [ht.eventually_ge_atTop 2, hterminal'] with j htj hdata
    have hz : tStar (x j) ^ Qseed ≥ 1 := Real.one_le_rpow (by linarith) hQseed.le
    refine ⟨?_, (G j).T_pos, hdata.2.2.1, hdata.2.2.2.1⟩
    exact (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]).trans (Real.exp_le_exp.mpr hz)
  have hseedData := hseeds l x Y h T Rseed hx hY hh hRseed hseedScale
  obtain ⟨Aexp, b, hAexp, hb, hroot⟩ := roots k d
  have hrootScale : ∀ᶠ j in l,
      2 ≤ R j ∧ Real.exp (Real.exp (tStar (x j)) / 2) ≤ s j ∧
      s j ≤ T j ∧ T j ^ (10 : ℕ) ≤ h j ∧ s j ^ (1000 : ℕ) ≤ m j := by
    filter_upwards [hR2, hcmp, hLb.eventually_ge_atTop 4, hge, hterminal'] with j hRj hc hj htj hdata
    exact ⟨hRj, scale_lower hj hc.2.2.1, hdata.2.1, hdata.2.2.1, hdata.2.2.2.1⟩
  obtain ⟨Qr, hQr, hrootData⟩ := hroot l x R p hx hR hp
  let Q := max Qr (q + 1)
  have hQ : 0 < Q := hQr.trans_le (le_max_left ..)
  refine ⟨Cmix, cStar, dStar, ⟨Qmix, hQmix, hmixBound⟩, ⟨Qc, hQc, hcBound⟩, ⟨Qd, hQd, hdBound⟩, hmix, c₁, Q, ?_, hQ, hgram, ?_, ?_⟩
  · refine ⟨Q₁, hQ₁, ?_⟩
    filter_upwards [hreachData] with j hj
    have hc1 := (inv_pos.mpr (Real.exp_pos _)).trans_le hj.2.2.2.1
    rw [abs_of_pos (inv_pos.mpr hc1)]
    exact (inv_le_comm₀ hc1 (show 0 < spectralEnvelope Q₁ (x j) from Real.exp_pos _)).mpr hj.2.2.2.1
  · filter_upwards [hreachData] with j hj
    exact ⟨(inv_pos.mpr (Real.exp_pos _)).trans_le hj.2.2.2.1, hj.2.2.2.2.2.2.1⟩
  · intro Ch hCh
    have hsmallR := hsubpower (fun j => spectralEnvelope Qr (x j))
      ⟨Qr, hQr, Eventually.of_forall fun j => abs_of_pos (Real.exp_pos _) |>.le⟩ 1 one_pos
    have hsmallBig := hsubpower R hR 1 one_pos
    obtain ⟨Bh, hBh, hhh⟩ := hh
    have hshort : ∀ᶠ j in l, h j < n j ^ Ch := by
      have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto hs).bound
        (show 0 < Ch / (4 * (Bh + 1)) by positivity)
      filter_upwards [hcmp, hhh, hlog] with j hj hhj hl
      have hs' : 0 < s j := by dsimp [s]; linarith [hj.1]
      have hL' : 0 < L (x j) := by linarith [hj.2.1]
      have hLlog : Real.log (L (x j)) ≤ 2 * Real.log (s j) := by
        have h₁ := Real.log_le_log hL' hj.2.2.1
        rw [Real.log_mul (by norm_num) hs'.ne'] at h₁
        have h₂ := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) (show 2 ≤ s j from hj.1)
        linarith
      have hl' : Real.log (s j) ≤ Ch / (4 * (Bh + 1)) * s j :=
        (le_abs_self _).trans (by
          change ‖Real.log (s j)‖ ≤ _ * ‖s j‖ at hl
          simpa only [Real.norm_eq_abs, abs_of_pos hs'] using hl)
      have hmul := mul_le_mul_of_nonneg_left hLlog hBh
      have hmul₂ := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2 * Bh by positivity)
      have hbound : 2 * Bh * (Ch / (4 * (Bh + 1)) * s j) ≤ Ch * s j / 2 := by
        have he : Bh / (Bh + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        calc
          _ = (Ch * s j / 2) * (Bh / (Bh + 1)) := by
            have hBh' : Bh + 1 ≠ 0 := by positivity
            field_simp
            ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) he
      refine hhj.2.trans_lt ?_
      rw [Real.rpow_def_of_pos hL', Real.rpow_def_of_pos (hn j)]
      apply Real.exp_lt_exp.mpr
      change Real.log (L (x j)) * Bh < s j * Ch
      nlinarith only [hmul, hmul₂, hbound, mul_pos hCh hs']
    filter_upwards [hinit, hreachData, hrootData, hrootScale, hseedData, hterminal', hge, hlarge, hc₀Bound,
      hdBound, hcBound, hmixBound, hmix, hR2, hsmallR, hsmallBig,
      hshort, hs.eventually_ge_atTop (Ch + 2)] with j hi hreachj hrootj hrootScalej hseedj htj htj'
      hlargej hc₀j hdst hcst hcm hmixj hRj hRs hRbig hshortj hChs
    intro hobs
    obtain ⟨hcSpos, hdSpos, ht₀j, hc₁j, _, hcut, ⟨U, hU⟩, hlayers⟩ := hreachj
    obtain ⟨hmodel, hH, hD, hJ, _, hsize, _, _⟩ := hi
    obtain ⟨hbal, L₀, _, hL₀, hLayer⟩ := hlayers U hU
    have he : 0 < r j := Real.exp_pos _
    have he1 : 1 ≤ r j := envelope_one_le htj'
    have hRpos : 0 < R j := Real.exp_pos _
    have hRseedj : 0 < Rseed j := Real.exp_pos _
    have hrR : r j ≤ R j := envelope_mono htj' (by linarith)
    have hseedR : Rseed j ≤ r j := envelope_mono htj' (by dsimp [Qc₀] at hq0; linarith)
    have hseed₀ : spectralEnvelope Q₀ (x j) ≤ Rseed j := envelope_mono htj' (le_max_left ..)
    have hdSeed : (Rseed j)⁻¹ ≤ dStar j :=
      inv_bound hRseedj hdSpos (hdst.trans (envelope_mono htj' (le_max_right ..)))
    have hdm : (r j)⁻¹ ≤ density (G j) U :=
      ((inv_anti₀ hRseedj hseedR).trans hdSeed).trans hU.2.2.2.1
    have hcS : (r j)⁻¹ ≤ cStar j := inv_bound he hcSpos (hcst.trans (envelope_mono htj' hqc))
    have hc1 : (r j)⁻¹ ≤ c₁ j :=
      (inv_anti₀ (Real.exp_pos _) (envelope_mono htj' hq1)).trans hc₁j
    have hcut' : c₁ j * n j ≤ c₀ j * (U.card : ℝ) := by
      have hc0pos : 0 < c₀ j := (inv_pos.mpr (Real.exp_pos _)).trans_le hc₀j
      have hleft := (lt_min_iff.mp hcut).1.le
      have hmin : min (c₀ j) (t₀ j) ≤ c₀ j := min_le_left ..
      have h1 : c₁ j ≤ cStar j * c₀ j := by
        have hu := mul_le_mul_of_nonneg_left hmin hcSpos.le
        linarith only [hleft, hu, mul_nonneg hcSpos.le hc0pos.le]
      calc
        _ ≤ (cStar j * c₀ j) * n j := mul_le_mul_of_nonneg_right h1 (hn j).le
        _ = c₀ j * (cStar j * n j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hU.2.2.1 hc0pos.le
    have hUpos : 0 < (U.card : ℝ) :=
      (mul_pos hcSpos (hn j)).trans_le hU.2.2.1
    have hUne : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast hUpos)
    have hnU : n j ≤ r j * (U.card : ℝ) := by
      rw [mul_comm]
      apply (div_le_iff₀ he).mp
      rw [div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_right hcS (hn j).le).trans hU.2.2.1
    have hKn : 0 ≤ K := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ (Fintype.card (V j) : ℝ)).trans hsize) (hn j)
    have hcardR : (Fintype.card (V j) : ℝ) ≤ R j * (U.card : ℝ) := calc
      _ ≤ K * n j := hsize
      _ ≤ K * (r j * (U.card : ℝ)) := mul_le_mul_of_nonneg_left hnU hKn
      _ = (K * r j) * (U.card : ℝ) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hUpos.le
        exact (mul_le_mul hKK (by simpa using le_self_pow₀ he1 (by omega : 2 ≠ 0))
          he.le (by positivity)).trans hlargej
    have hRsPow : 2 * Rseed j ^ Kseed ≤ R j := by
      have hle : (R j)⁻¹ ≤ (2 * Rseed j ^ Kseed)⁻¹ :=
        (inv_anti₀ (Real.exp_pos _) (envelope_mono htj' (hq0.trans (by linarith)))).trans hc₀j
      exact (inv_le_inv₀ hRpos (by positivity : 0 < 2 * Rseed j ^ Kseed)).mp hle
    have hSeedPow : Rseed j ^ Kseed ≤ R j :=
      (le_mul_of_one_le_left (pow_nonneg hRseedj.le _) (by norm_num)).trans hRsPow
    have hK' : 0 < K' := zero_lt_one.trans_le (le_max_left ..)
    have hβden : 0 < 4 * K' / cutConstant * r j ^ (2 : ℕ) :=
      mul_pos (div_pos (mul_pos (by norm_num) hK') cut_pos) (pow_pos he _)
    have hβ : (R j)⁻¹ ≤ β j := by
      apply inv_anti₀ hβden
      exact (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right K' _) (le_max_right (8 : ℝ) _)) (sq_nonneg (r j))).trans hlargej
    have hβcut : β j * (U.card : ℝ) * m j ^ 2 ≤
        cutConstant * density (G j) U * c₁ j * n j * m j ^ 2 / 4 := by
      have hnk : (U.card : ℝ) ≤ K' * n j :=
        ((by exact_mod_cast Finset.card_le_univ U : (U.card : ℝ) ≤ Fintype.card (V j)).trans hsize).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 K) (hn j).le)
      have hrewrite : β j * K' = cutConstant * (r j)⁻¹ * (r j)⁻¹ / 4 := by
        dsimp only [β]
        field_simp
      have heβ : 0 ≤ β j := (inv_pos.mpr hβden).le
      have hiβ : β j * (U.card : ℝ) ≤ cutConstant * density (G j) U * c₁ j * n j / 4 := calc
        _ ≤ β j * (K' * n j) := mul_le_mul_of_nonneg_left hnk heβ
        _ = (β j * K') * n j := by ring
        _ = (cutConstant * ((r j)⁻¹ * (r j)⁻¹)) * n j / 4 := by rw [hrewrite]; ring
        _ ≤ _ := by
          have hp := mul_le_mul hdm hc1 (by positivity : 0 ≤ (r j)⁻¹) ((inv_pos.mpr he).trans_le hdm).le
          linarith only [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp cut_pos.le) (hn j).le]
      linarith only [mul_le_mul_of_nonneg_right hiβ (sq_nonneg (m j))]
    obtain ⟨D₀, hD₀, hd₀, good, hgood, hgcard, hgoodSeeds⟩ :=
      hseedj (G j) U (H j) (dStar j) rfl rfl rfl hmodel (hH.trans hseed₀) (hD.trans hseed₀)
        (hJ.trans hseed₀) (by simpa only [one_div] using hdSeed) hU.2.2.2.1
    have hseeds' : ∀ ell ∈ good, ∃ U₀ : Finset (V j), U₀ ⊆ U ∧
        2 * c₀ j * (U.card : ℝ) ≤ (U₀.card : ℝ) ∧
          ∀ v ∈ U₀, ∃ F : Finset (V j × ℕ),
            F ⊆ SpSupportSpec.members (G j) U ∧ (v, ell) ∈ F ∧
              c₂ j * m j ≤ (F.card : ℝ) ∧
              IsCluster (G j).windows (G j).basis (G j).lattice (T j) D₀ F := by
      intro ell hell
      obtain ⟨U₀, hU₀, hU₀card, hcluster⟩ := hgoodSeeds ell hell
      refine ⟨U₀, hU₀, ?_, fun v hv => ?_⟩
      · have heq : 2 * c₀ j * (U.card : ℝ) = (U.card : ℝ) / Rseed j ^ Kseed := by
          dsimp only [c₀]
          field_simp
        exact heq.trans_le hU₀card
      · obtain ⟨F, hmem, hsub, hcsize, hclus⟩ := hcluster v hv
        refine ⟨F, fun a ha => ?_, hmem, ?_, hclus⟩
        · apply Finset.mem_product.mpr
          refine ⟨hsub a ha, ?_⟩
          obtain ⟨Ee, γ, hcomp⟩ := hclus.2 a ha a ha
          have he := hcomp.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr he.2.2), he⟩
        · simpa [c₂, div_eq_inv_mul] using hcsize
    let seeds (ell : ℕ) := if hell : ell ∈ good then (hseeds' ell hell).choose else ∅
    have hseeds (ell : ℕ) (hell : ell ∈ good) := (hseeds' ell hell).choose_spec
    have hseeds'' : ∀ ell ∈ good, seeds ell ⊆ U ∧
        2 * c₀ j * (U.card : ℝ) ≤ ((seeds ell).card : ℝ) ∧
        ∀ v ∈ seeds ell, ∃ F : Finset (V j × ℕ),
          F ⊆ SpSupportSpec.members (G j) U ∧ (v, ell) ∈ F ∧ c₂ j * m j ≤ (F.card : ℝ) ∧
            IsCluster (G j).windows (G j).basis (G j).lattice (T j) D₀ F := by
      intro ell hell
      simpa only [seeds, dite_eq_left hell] using hseeds ell hell
    have hobs' (a : V j) (_ : a ∈ U) : ¬ GridDSpec.UnitGridObstruction (X j) (G j).basis
        ((G j).windows.trajectory a) (window (G j).windows a) (spectralEnvelope Qr (x j)) := by
      intro ha
      exact hobs a (obstruction_mono (envelope_mono htj' (le_max_left Qr (q + 1))) ha)
    let P := R j ^ (Aexp * (L₀ + 3)^2)
    have hRp : H j ≤ R j := ((hH.trans hseed₀).trans hseedR).trans hrR
    have hJp : ((G j).J₀ : ℝ) ≤ R j := ((hJ.trans hseed₀).trans hseedR).trans hrR
    have hCmixp : Cmix j ≤ R j :=
      (le_abs_self _).trans ((hcm.trans (envelope_mono htj' hqmix)).trans hrR)
    have hgoodP : m j / R j ≤ (good.card : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hRseedj _) hSeedPow).trans hgcard
    obtain ⟨hRtwo, hsLower, hsBand, hbandLength, hprimeSupply⟩ := hrootScalej
    obtain ⟨hboundP, hroots⟩ := hrootj (G j) hRtwo hsLower hsBand hbandLength hprimeSupply
      U (H j) D₀ (c₀ j) (c₂ j) (β j) (c₁ j) (cStar j) (dStar j)
      (Cmix j) (t₀ j) L₀ good seeds hL₀ hmodel hUne hRp hD₀ (hd₀.trans hSeedPow) hJp hcardR
      (by exact inv_anti₀ (by dsimp [Rseed]; positivity) hRsPow)
      (inv_anti₀ (pow_pos hRseedj _) hSeedPow) hβ
      hgood hgoodP hseeds'' hU hmixj.2 ((inv_anti₀ he hrR).trans hdm) hmixj.1.le hCmixp
      hLayer hcut' hbal hβcut hobs'
    have hms : 0 < m j := (pow_pos (by linarith [htj.1] : 0 < s j) _).trans_le htj.2.2.2.1
    -- The fixed obstruction envelope also bounds the matching budget.
    have hPb : P ^ b ≤ s j := by
      refine hboundP.trans ?_
      simpa [abs_of_pos (Real.exp_pos _), spectralEnvelope] using hRs
    have hP1 : 1 ≤ P := one_le_pow₀ (by linarith : 1 ≤ R j)
    have hPs : P ≤ s j :=
      (le_self_pow₀ hP1 hb.ne').trans hPb
    have hsjd : (s j)⁻¹ ≤ density (G j) U :=
      (inv_anti₀ hRpos (by simpa [Real.rpow_one, abs_of_pos (Real.exp_pos _), R, spectralEnvelope] using hRbig)).trans
        ((inv_anti₀ he hrR).trans hdm)
    have hTlog : 1 ≤ Real.log (T j) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) htj.2.2.2.2
    have hT1 : 1 < T j := (by linarith [Real.add_one_le_exp (1 : ℝ)] : 1 < Real.exp 1).trans_le htj.2.2.2.2
    have hh1 : 1 ≤ h j := (one_le_pow₀ hT1.le).trans htj.2.2.1
    obtain ⟨henough, hbudget⟩ := closure_budget htj.1 hCh hChs hTlog (G j).T_pos (hn j) rfl hh1
      htj.2.2.2.1 (zero_lt_one.trans_le hP1) hPs (pow_nonneg (by positivity) _) hPb hsjd
    refine ⟨U, hU, ?_, assemble (G j) U good P (P ^ b) Ch (s j)⁻¹
      hT1 hh1 hCh (zero_lt_one.trans_le hP1) (pow_nonneg (by positivity) _)
      ((inv_pos.mpr he).trans_le hdm) hUne hms (inv_nonneg.mpr (by linarith [htj.1])) ?_ hshortj henough hbudget hroots⟩
    · have hbig : 8 * r j ≤ R j :=
        (mul_le_mul (le_max_left ..) (by simpa using le_self_pow₀ he1 (by omega : 2 ≠ 0))
          he.le (by exact zero_le_one.trans hKb)).trans hlargej
      have h₁ := inv_anti₀ (by positivity : 0 < 8 * r j)
        (hbig.trans (envelope_mono htj' (le_max_right Qr (q + 1))))
      have heq : (8 * r j)⁻¹ = (r j)⁻¹ / 8 := by ring
      exact h₁.trans (heq.trans_le (div_le_div_of_nonneg_right hdm (by norm_num)))
    · simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) htj.1

private theorem eventually_on_fibers {ι A : Type*} [Finite A]
    (l : Filter ι) (shape : ι → A) {p : ι → Prop}
    (hp : ∀ a, ∀ᶠ j : {j // shape j = a} in l.comap Subtype.val, p j.val) :
    ∀ᶠ j in l, p j := by
  have hall := Filter.eventually_all.mpr (fun a => Filter.eventually_comap.mp (hp a))
  exact hall.mono fun j hj => hj (shape j) ⟨j, rfl⟩ rfl

private theorem restrict_eventually {ι A : Type*} (l : Filter ι) (shape : ι → A)
    {p : ι → Prop} (hp : ∀ᶠ j in l, p j) (a : A) :
    ∀ᶠ j : {j // shape j = a} in l.comap Subtype.val, p j.val :=
  (Filter.tendsto_comap (f := Subtype.val)).eventually hp

private def paste {ι A : Type*} (shape : ι → A) (f : ∀ a, {j // shape j = a} → ℝ) :
    ι → ℝ :=
  fun j => f (shape j) ⟨j, rfl⟩

private theorem paste_fiber {ι A : Type*} (shape : ι → A) (f : ∀ a, {j // shape j = a} → ℝ)
    (a : A) (j : {j // shape j = a}) : paste shape f j.val = f a j := by
  obtain ⟨j, hj⟩ := j
  subst a
  rfl

private theorem sum_abs_dominates {A : Type*} [Fintype A] (f : A → ℝ) (a : A) :
    f a ≤ ∑ i, |f i| :=
  (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_univ a))

private theorem spectral_paste {ι A : Type*} [Fintype A]
    (l : Filter ι) (x : ι → ℝ) (shape : ι → A) (f : ∀ a, {j // shape j = a} → ℝ)
    (ht : ∀ᶠ j in l, 1 ≤ tStar (x j))
    (hf : ∀ a, IsSpectralBound (l.comap Subtype.val) (fun j : {j // shape j = a} => x j.val) (f a)) :
    IsSpectralBound l x (paste shape f) := by
  choose q hq hqf using hf
  let Q := 1 + ∑ a, |q a|
  have hQ : 0 < Q := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => abs_nonneg (q i))
  refine ⟨Q, hQ, eventually_on_fibers l shape fun a => ?_⟩
  have hle : q a ≤ Q := (sum_abs_dominates q a).trans (by dsimp [Q]; linarith)
  filter_upwards [hqf a, restrict_eventually l shape ht a] with j hj htj
  rw [paste_fiber shape f a j]
  exact hj.trans (envelope_mono htj hle)

private theorem paste_indexed_lift {ι A : Type*} [Fintype A]
    (l : Filter ι) (x : ι → ℝ) (D : ℕ) (Δ : ℝ) (shape : ι → A)
    {N : ι → NilpotentLieGroup.{u,v}} {k d : ι → ℕ}
    {X : ∀ j, FilteredNilmanifold (N j) (k j)} {V : ι → Type w} {E : ι → Type z}
    [∀ j, Fintype (V j)] [∀ j, Fintype (E j)] {C : PositionBounds}
    (G : ∀ j, ComparisonGraph (X j) (d j) (V j) (E j) C)
    (ht : ∀ᶠ j in l, 1 ≤ tStar (x j))
    (hlocal : ∀ a, IndexedLift (l.comap Subtype.val) (fun j : {j // shape j = a} => x j.val)
      D Δ (fun j : {j // shape j = a} => G j.val)) :
    IndexedLift l x D Δ G := by
  choose Cmix cStar dStar hdata using hlocal
  have hcut (a : A) := (hdata a).2.2.2.2
  choose c₁ Q hcut using hcut
  let Qbig := 1 + ∑ a, |Q a|
  have hQbig : 0 < Qbig := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun a _ => abs_nonneg (Q a))
  refine ⟨paste shape Cmix, paste shape cStar, paste shape dStar,
    spectral_paste l x shape Cmix ht (fun a => (hdata a).1), ?_, ?_, ?_,
    paste shape c₁, Qbig, ?_, hQbig, ?_, ?_, ?_⟩
  · exact spectral_paste l x shape (fun a j => (cStar a j)⁻¹) ht (fun a => (hdata a).2.1)
  · exact spectral_paste l x shape (fun a j => (dStar a j)⁻¹) ht (fun a => (hdata a).2.2.1)
  · refine eventually_on_fibers l shape fun a => ?_
    exact (hdata a).2.2.2.1.mono fun j hj => by simpa only [paste_fiber] using hj
  · exact spectral_paste l x shape (fun a j => (c₁ a j)⁻¹) ht (fun a => (hcut a).1)
  · unfold GramRequirement
    refine IsLittleO.of_bound fun ε hε => eventually_on_fibers l shape fun a => ?_
    exact ((hcut a).2.2.1.bound hε)
  · refine eventually_on_fibers l shape fun a => ?_
    exact (hcut a).2.2.2.1.mono fun j hj => by simpa only [paste_fiber] using hj
  · intro Ch hCh
    refine eventually_on_fibers l shape fun a => ?_
    have hQa : Q a ≤ Qbig := (sum_abs_dominates Q a).trans (by dsimp [Qbig]; linarith)
    filter_upwards [(hcut a).2.2.2.2 Ch hCh, restrict_eventually l shape ht a] with j hj htj
    intro h
    have hmono := envelope_mono htj hQa
    obtain ⟨U, hU, hdU, hLift⟩ := hj fun v hobs => h v (obstruction_mono hmono hobs)
    exact ⟨U, by simpa only [paste_fiber] using hU,
      (inv_anti₀ (Real.exp_pos _) hmono).trans hdU, hLift⟩

set_option maxHeartbeats 900000 in
private theorem liftingOfRoots.{f,a,b,c,e} (roots : rootsSpectralStatement.{f,a,b,c,e}) :
    liftingUniformStatement.{f,a,b,c,e} := by
  intro D kMax Δ hstruct hwidth
  let Shape := Fin kMax × Fin (D + 1)
  let origin : Shape := (⟨0, hstruct.2.1⟩, 0)
  -- Restrict to each numerical degree and dimension. The original graph
  -- and all of its factors are pulled back along the subtype inclusion.
  have hfixed (a : Shape) :=
    liftingFixedOfRoots roots D (a.1.val + 1) a.2.val Δ
      ⟨hstruct.1, Nat.succ_pos _, hstruct.2.2⟩ (Nat.le_of_lt_succ a.2.isLt) hwidth
  choose bg hbg hfamily using hfixed
  let bgBig := ∑ a, |bg a|
  have hbgBig (a : Shape) : bg a ≤ bgBig := sum_abs_dominates bg a
  refine ⟨bgBig, (hbg origin).trans_le (hbgBig origin), ?_⟩
  intro ι l x bStar B hx hbgB hB shape N X V E instV instE C G H hY hh hT Q₀ K d₀ hQ₀ hinit
  have ht : ∀ᶠ j in l, 1 ≤ tStar (x j) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp hx))).eventually_ge_atTop 1
  refine paste_indexed_lift l x D Δ shape G ht fun a => ?_
  let J := {j // shape j = a}
  let l' := l.comap (Subtype.val : J → ι)
  let x' := fun j : J => x j.val
  let H' := fun j : J => H j.val
  let d₀' := fun j : J => d₀ j.val
  have hx' : Tendsto x' l' atTop := hx.comp tendsto_comap
  have hconst : (fun j : J => shape j.val) = fun _ => a := funext Subtype.property
  have htransfer (sh : J → Shape) (hsh : sh = fun _ => a)
      (X' : ∀ j : J, FilteredNilmanifold (N j.val) ((sh j).1.val + 1))
      (G' : ∀ j : J, ComparisonGraph (X' j) (sh j).2.val (V j.val) (E j.val) C)
      (hY' : IsLogarithmicScale l' x' (fun j => (G' j).Y))
      (hh' : HasFixedLogPowerSize l' x' (fun j => (G' j).windows.length))
      (hT' : ∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in l', L (x' j) ^ bStar / 2 ≤ (G' j).T ∧
        (G' j).T ≤ L (x' j) ^ B ∧ cₕ * L (x' j) ^ (10 * B + 2) ≤ (G' j).windows.length)
      (hin' : ∀ᶠ j in l',
        let R := spectralEnvelope Q₀ (x' j)
        GridDSpec.ControlledModel (X' j) (G' j).lattice (G' j).basis (H' j) ∧
        H' j ≤ R ∧ (G' j).diameter ≤ R ∧ ((G' j).J₀ : ℝ) ≤ R ∧
        graphScale (G' j) / R ≤ (Fintype.card (V j.val) : ℝ) ∧
        (Fintype.card (V j.val) : ℝ) ≤ K * graphScale (G' j) ∧
        R⁻¹ ≤ d₀' j ∧ d₀' j ≤ density (G' j) Finset.univ) :
      IndexedLift l' x' D Δ G' := by
    subst sh
    exact hfamily a l' x' bStar B hx' (by linarith [hbgBig a]) hB G' H' hY' hh' hT'
      Q₀ K d₀' hQ₀ hin'
  apply htransfer _ hconst (fun (j : J) => X j.val) (fun (j : J) => G j.val)
  · obtain ⟨b, hb, hY⟩ := hY
    exact ⟨b, hb, restrict_eventually l shape hY a⟩
  · obtain ⟨b, hb, hh⟩ := hh
    exact ⟨b, hb, restrict_eventually l shape hh a⟩
  · obtain ⟨cₕ, hcₕ, hT⟩ := hT
    exact ⟨cₕ, hcₕ, restrict_eventually l shape hT a⟩
  · exact restrict_eventually l shape hinit a

theorem lifting.{f,a,b,c,e} : liftingUniformStatement.{f,a,b,c,e} :=
  liftingOfRoots (SpRoots.rootsSpectral : rootsSpectralStatement.{f,a,b,c,e})

end

end LocalUniformity.Lift
