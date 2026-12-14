import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CommonDenominator
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpTorsion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CongruenceExpansion
import Batteries.Tactic.OpenPrivate

open Filter
open scoped Topology BigOperators

namespace LocalUniformity.CommonDenominator

open SpRecordsSpec SpTorsionSpec CongruenceExpansionSpec
open private band_card_lower from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gram

universe u v w z s

noncomputable section

private theorem band_eq (T : ℝ) : bandPrimes T = GramSpec.primeBand T true false := by
  classical
  ext p
  simp only [bandPrimes, GridDSpec.PrimeInBand, Finset.mem_filter, Finset.mem_range,
    Nat.lt_ceil, GramSpec.primeBand, ite_true, Bool.false_eq_true, ite_false, mem_primesUpTo (2 * T) p]
  constructor
  · rintro ⟨_, hp, hL, hU⟩
    exact ⟨⟨hp, hU.le⟩, hL, hU⟩
  · rintro ⟨⟨hp, _⟩, hL, hU⟩
    exact ⟨hU, hp, hL, hU⟩

private theorem eventually_prime_count {ι : Type*} {l : Filter ι} {S T : ι → ℝ} {bg : ℝ}
    (hS : Tendsto S l atTop) (hbg : 1100 ≤ bg)
    (hT : ∀ᶠ j in l, S j ^ bg ≤ T j) :
    ∀ᶠ j in l, 2 ≤ T j ∧ S j ^ (1000 : ℕ) ≤ (primeCount (T j) : ℝ) := by
  obtain ⟨c, T₀, hc, hT₀, hcard⟩ := band_card_lower PrimeEstimates.dyadicPrimes
  have hTtop : Tendsto T l atTop :=
    tendsto_atTop_mono' l hT ((tendsto_rpow_atTop (by linarith)).comp hS)
  filter_upwards [hT, hTtop.eventually_ge_atTop T₀,
    hS.eventually_ge_atTop (max 1 (20 / c))] with j hj hTj hSj
  have hS1 : 1 ≤ S j := (le_max_left _ _).trans hSj
  have hT2 := hT₀.trans hTj
  refine ⟨hT2, ?_⟩
  have hlog : 0 < Real.log (T j) := Real.log_pos (by linarith)
  have hlogupper : Real.log (T j) ≤ 20 * (T j) ^ (1 / 20 : ℝ) := by
    convert Real.log_le_rpow_div (x := T j) (ε := 1 / 20) (by linarith) (by norm_num) using 1
    ring
  have hpower : S j ^ (1001 : ℕ) ≤ (T j) ^ (19 / 20 : ℝ) := by
    rw [← Real.rpow_natCast]
    calc
      _ ≤ S j ^ (bg * (19 / 20)) :=
        Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num; linarith)
      _ = (S j ^ bg) ^ (19 / 20 : ℝ) := Real.rpow_mul (by linarith) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hj (by norm_num)
  have hlogmul : (T j) ^ (19 / 20 : ℝ) * Real.log (T j) ≤ 20 * T j := calc
    _ ≤ (T j) ^ (19 / 20 : ℝ) * (20 * (T j) ^ (1 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogupper (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add (by linarith : 0 < T j)]
      norm_num
  change _ ≤ ((bandPrimes (T j)).card : ℝ)
  rw [band_eq]
  apply le_trans _ (hcard (T j) hTj true false)
  rw [← mul_div_assoc, le_div_iff₀ hlog]
  have hcS : 20 ≤ c * S j := by
    have := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hSj)
    linarith
  have hsprod : 20 * S j ^ (1000 : ℕ) ≤ c * (T j) ^ (19 / 20 : ℝ) := calc
    _ ≤ (c * S j) * S j ^ (1000 : ℕ) :=
      mul_le_mul_of_nonneg_right hcS (by positivity)
    _ = c * S j ^ (1001 : ℕ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpower hc.le
  nlinarith [mul_le_mul_of_nonneg_right hsprod hlog.le,
    mul_le_mul_of_nonneg_left hlogmul hc.le]

private theorem list_card_bound {r : ℕ} {x : Fin r → ℝ} {b M : ℝ}
    (hM : 1 ≤ M) (hb : 0 ≤ b) (hpos : ∀ j, 0 ≤ x j ∧ x j ≤ b * M)
    (hsep : ∀ i j, i ≠ j → 1 ≤ |x i - x j|) :
    (r : ℝ) ≤ (b + 1) * M := by
  let f (j : Fin r) : Fin (⌊b * M⌋₊ + 1) :=
    ⟨⌊x j⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hpos j).2)⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hne
    have eq : ⌊x i⌋₊ = ⌊x j⌋₊ := congrArg Fin.val he
    have hi := Nat.floor_le (hpos i).1
    have hj := Nat.floor_le (hpos j).1
    have hi' := Nat.lt_floor_add_one (x i)
    have hj' := Nat.lt_floor_add_one (x j)
    rw [eq] at hi hi'
    have := hsep i j hne
    rw [le_abs] at this
    rcases this with h | h <;> linarith
  have hcard : r ≤ ⌊b * M⌋₊ + 1 := by
    simpa using Fintype.card_le_of_injective f hf
  calc
    _ ≤ (⌊b * M⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ _ := by linarith [Nat.floor_le (mul_nonneg hb (by linarith : 0 ≤ M))]

/-- Each fiber of the map from retained records to congruent tuples has
size at most the original multiplicity for its initial vertex and labels. -/
private theorem tuple_count {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {V : Type w} {E : Type z} [Fintype V] [Fintype E]
    {C : PositionBounds} (G : ComparisonGraph X d V E C)
    (M : ℕ) (root : V) (δ : ℝ) (i n : ℕ)
    (hi : 0 < i) (hn : n ∣ M ^ i)
    (hdeg : ∀ v : Component G.incidence M root,
      δ * (primeCount G.T : ℝ) ^ 2 / 2 ≤ (retainedDegree G.incidence M v.val : ℝ))
    {r : ℕ} (b : Component G.incidence M root ≃ Fin r)
    (a : Component G.incidence M root → (ZMod n)ˣ)
    (hcong : ∀ (e : E) (_ : Retained G.incidence M e)
      (hs : Relation.ReflTransGen (RetainedStep G.incidence M) root (G.incidence.src e))
      (ht : Relation.ReflTransGen (RetainedStep G.incidence M) root (G.incidence.dst e)),
      (G.incidence.q e : ZMod n) ^ i * (a ⟨_, hs⟩ : ZMod n) =
        (G.incidence.p e : ZMod n) ^ i * (a ⟨_, ht⟩ : ZMod n))
    (hδ : 0 < δ) :
    (r : ℝ) * (primeCount G.T : ℝ) ^ 2 / max 1 (2 * (G.J₀ : ℝ) / δ) ≤
      (recordCount i n r (fun j => SpRelationSpec.position G.windows (b.symm j).val)
        (a ∘ b.symm) G.T C.discrepancy true false : ℝ) := by
  classical
  let I := G.incidence
  let U := Component I M root
  let R := Finset.univ.filter (fun e => Retained I M e ∧
    Relation.ReflTransGen (RetainedStep I M) root (I.src e))
  have hsrc (e : ↥R) : Relation.ReflTransGen (RetainedStep I M) root (I.src e) :=
    (Finset.mem_filter.mp e.property).2.2
  have hret (e : ↥R) : Retained I M e := (Finset.mem_filter.mp e.property).2.1
  have hdst (e : ↥R) : Relation.ReflTransGen (RetainedStep I M) root (I.dst e) :=
    (hsrc e).tail ⟨e, hret e, rfl, rfl⟩
  let f (e : ↥R) : (Fin r × Fin r) × (ℕ × ℕ) :=
    ((b ⟨I.src e, hsrc e⟩, b ⟨I.dst e, hdst e⟩), (I.p e, I.q e))
  let P := GramSpec.primeBand G.T true false
  let tuples := (((Finset.univ : Finset (Fin r)).product Finset.univ).product (P.product P)).filter
    fun ((j, l), (p, q)) =>
      |(p : ℝ) * SpRelationSpec.position G.windows (b.symm j).val -
        (q : ℝ) * SpRelationSpec.position G.windows (b.symm l).val| ≤ C.discrepancy * G.T ∧
      Nat.Coprime (p * q) n ∧
      (q : ZMod n) ^ i * (a (b.symm j) : ZMod n) =
        (p : ZMod n) ^ i * (a (b.symm l) : ZMod n)
  have hf : ∀ e ∈ (Finset.univ : Finset ↥R), f e ∈ tuples := by
    intro e _
    have hp := (G.comparison e.val).1
    have hq := (G.comparison e.val).2.1
    have memP (p : ℕ) (h : GridDSpec.PrimeInBand G.T p) : p ∈ P := by
      simp only [P, GramSpec.primeBand, Finset.mem_filter, ite_true, Bool.false_eq_true,
        ite_false, mem_primesUpTo (2 * G.T) p]
      exact ⟨⟨h.1, h.2.2.le⟩, h.2⟩
    have cp : Nat.Coprime (I.p e) n := ((Nat.coprime_pow_right_iff hi _ _).2
      (hp.1.coprime_iff_not_dvd.2 (hret e).1)).coprime_dvd_right hn
    have cq : Nat.Coprime (I.q e) n := ((Nat.coprime_pow_right_iff hi _ _).2
      (hq.1.coprime_iff_not_dvd.2 (hret e).2)).coprime_dvd_right hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Finset.mem_product.mpr
      ⟨memP _ hp, memP _ hq⟩⟩, ?_⟩
    simpa only [f, Equiv.symm_apply_apply] using And.intro (G.position_comparison e)
      (And.intro (Nat.coprime_mul_iff_left.2 ⟨cp, cq⟩) (hcong e (hret e) (hsrc e) (hdst e)))
  have hfiber (t : (Fin r × Fin r) × (ℕ × ℕ)) :
      ((Finset.univ : Finset ↥R).filter (fun e => f e = t)).card ≤ G.J₀ := by
    apply le_trans _ (G.multiplicity_le (b.symm t.1.1).val t.2.1 t.2.2)
    apply Finset.card_le_card_of_injOn (fun e : ↥R => e.val)
    · intro e he
      have eq := (Finset.mem_filter.mp he).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, congrArg (fun t => t.2.1) eq, congrArg (fun t => t.2.2) eq⟩
      have h := congrArg (fun t => (b.symm t.1.1).val) eq
      simpa [f] using h
    · intro e _ e' _ heq
      exact Subtype.ext heq
  have hupper : R.card ≤ tuples.card * G.J₀ := by
    rw [← Fintype.card_coe R, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hf]
    simpa using Finset.sum_le_sum (fun t (_ : t ∈ tuples) => hfiber t)
  let src (e : ↥R) : Fin r := b ⟨I.src e, hsrc e⟩
  have hlocal (j : Fin r) :
      ((Finset.univ : Finset ↥R).filter (fun e => src e = j)).card =
        retainedDegree I M (b.symm j).val := by
    let W := Finset.univ.filter (fun e => I.src e = (b.symm j).val ∧ Retained I M e)
    change ((Finset.univ : Finset ↥R).filter (fun e => src e = j)).card = W.card
    apply Finset.card_bij (fun e _ => e.val)
    · intro e he
      have h := congrArg (fun t => (b.symm t).val) (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [src] using h, hret e⟩
    · intro e _ e' _ he
      exact Subtype.ext he
    · intro e he
      obtain ⟨_, hh, hr⟩ := Finset.mem_filter.mp he
      have hr' : Relation.ReflTransGen (RetainedStep I M) root (I.src e) :=
        hh.symm ▸ (b.symm j).property
      refine ⟨⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hr'⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (congrArg b (Subtype.ext hh)).trans (b.apply_symm_apply j)
  have hlower : (r : ℝ) * (δ * (primeCount G.T : ℝ) ^ 2 / 2) ≤ (R.card : ℝ) := by
    have hrSum : R.card =
        ∑ j : Fin r, ((Finset.univ : Finset ↥R).filter (fun e => src e = j)).card := by
      rw [← Fintype.card_coe R, ← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (src e))
    rw [hrSum, Nat.cast_sum]
    calc
      _ = ∑ _j : Fin r, δ * (primeCount G.T : ℝ) ^ 2 / 2 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        rw [hlocal]
        exact hdeg (b.symm j)
  have hu : (R.card : ℝ) ≤ (tuples.card : ℝ) * (G.J₀ : ℝ) := by exact_mod_cast hupper
  change _ ≤ (tuples.card : ℝ)
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).2
  have hJ : (G.J₀ : ℝ) ≤ max 1 (2 * (G.J₀ : ℝ) / δ) * δ / 2 := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 (2 * (G.J₀ : ℝ) / δ)) hδ.le
    rw [div_mul_cancel₀ _ hδ.ne'] at h
    linarith
  have h := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ (tuples.card : ℝ))
  nlinarith [hlower.trans (hu.trans h)]

private structure LabeledPositions where
  modulus : ℕ
  count : ℕ
  position : Fin count → ℝ
  label : Fin count → (ZMod modulus)ˣ

private def LabeledPositions.Valid (B L U M : ℝ) (P : LabeledPositions) : Prop :=
  0 < P.modulus ∧ (P.modulus : ℝ) ≤ M ^ B ∧ 0 < P.count ∧
    (∀ j, L * M ≤ P.position j ∧ P.position j ≤ U * M) ∧
    ∀ i j, i ≠ j → 1 ≤ |P.position i - P.position j|

/-- Pass the real-scale version of C.7 to families on a general filter.
A sequence of counterexamples can be filled at intervening scales with a
one-point list and the band from the next scale in the sequence. -/
private theorem expansion_on_filter (Δ A B L U C₀ : ℝ)
    (hΔ : 0 < Δ) (hΔ' : Δ ≤ WidthSpec.delta) (hA : 100 ≤ A)
    (hB : 0 ≤ B) (hL : 0 < L) (hLU : L ≤ U) (hC₀ : 0 ≤ C₀)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type s} {l : Filter ι}
      (M T D : ι → ℝ) (P : ι → LabeledPositions),
      Tendsto M l atTop →
      (∀ᶠ j in l, 0 < T j ∧ 1 ≤ D j ∧ (P j).Valid B L U (M j)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, D j ≤ Real.log (M j) ^ ε) →
      Tendsto (fun j => GramSpec.kappa Δ (M j) (T j) * Real.log (M j) ^ (2 * A)) l (𝓝 0) →
      ∀ᶠ j in l,
        ((P j).count : ℝ) * ((GramSpec.primeBand (T j) true false).card : ℝ) ^ 2 / D j ≤
            (recordCount m (P j).modulus (P j).count (P j).position (P j).label (T j) C₀
              true false : ℝ) →
        Real.sqrt ((P j).modulus : ℝ) * M j / ((P j).count : ℝ) ≤
          C * D j * Real.log (M j) ^ (200 : ℕ) := by
  classical
  obtain ⟨C, hC, hexpand⟩ := CongruenceExpansion.congruenceExpansion
    Δ hΔ hΔ' A B L U C₀ hA hB hL hLU hC₀ m hm
  refine ⟨C, hC, ?_⟩
  intro ι l M T D P hM hdata hD hGram
  by_contra hf
  have bad := Filter.not_eventually.mp hf
  let err (x : ι) := GramSpec.kappa Δ (M x) (T x) * Real.log (M x) ^ (2 * A)
  let eps (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have heps (j : ℕ) : 0 < eps j := by dsimp [eps]; positivity
  have epsZero : Tendsto eps atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have existsPoint (j : ℕ) (R : ℝ) : ∃ x : ι,
      (R ≤ M x ∧ Real.exp 1 ≤ M x) ∧
      (0 < T x ∧ 1 ≤ D x ∧ (P x).Valid B L U (M x)) ∧
      D x ≤ Real.log (M x) ^ (eps j) ∧ |err x| < eps j ∧
      (((P x).count : ℝ) * ((GramSpec.primeBand (T x) true false).card : ℝ) ^ 2 / D x ≤
        (recordCount m (P x).modulus (P x).count (P x).position (P x).label (T x) C₀
          true false : ℝ)) ∧
      ¬ Real.sqrt ((P x).modulus : ℝ) * M x / ((P x).count : ℝ) ≤
        C * D x * Real.log (M x) ^ (200 : ℕ) := by
    have he := (Metric.tendsto_nhds.mp hGram) (eps j) (heps j)
    have h := (bad.and_eventually
      (((hM.eventually_ge_atTop R).and (hM.eventually_ge_atTop (Real.exp 1))).and
      (hdata.and ((hD _ (heps j)).and he)))).exists
    obtain ⟨x, hb, hr, hd, hD', herr⟩ := h
    push Not at hb
    refine ⟨x, hr, hd, hD', ?_, hb.1, not_le.mpr hb.2⟩
    simpa [err, Real.dist_eq] using herr
  let pick (j : ℕ) (R : ℝ) := (existsPoint j R).choose
  let seq : ℕ → ι := Nat.rec (pick 0 0)
    (fun j prev => pick (j + 1) (max (M prev + 1) ((j + 1 : ℕ) : ℝ)))
  have hseq (j : ℕ) : ∃ R ≥ (j : ℝ), seq j = pick j R := by
    cases j with
    | zero => exact ⟨0, by simp, rfl⟩
    | succ j => exact ⟨_, le_max_right _ _, rfl⟩
  have bound (j : ℕ) : (j : ℝ) ≤ M (seq j) := by
    obtain ⟨R, hR, e⟩ := hseq j
    rw [e]
    exact hR.trans (existsPoint j R).choose_spec.1.1
  have mono : StrictMono (M ∘ seq) := by
    apply strictMono_nat_of_lt_succ
    intro j
    change M (seq j) < M (pick (j + 1) (max (M (seq j) + 1) ((j + 1 : ℕ) : ℝ)))
    have h := (existsPoint (j + 1) (max (M (seq j) + 1) ((j + 1 : ℕ) : ℝ))).choose_spec.1.1
    exact (lt_add_one _).trans_le ((le_max_left _ _).trans h)
  have atScale (R : ℝ) : ∃ j, R ≤ M (seq j) :=
    ⟨⌈R⌉₊, (Nat.le_ceil _).trans (bound _)⟩
  let next (R : ℝ) := Nat.find (atScale R)
  have next_le (R : ℝ) : R ≤ M (seq (next R)) := Nat.find_spec (atScale R)
  have next_exact (j : ℕ) : next (M (seq j)) = j := by
    apply le_antisymm (Nat.find_min' (atScale _) le_rfl)
    by_contra! h
    exact (not_le_of_gt (mono h)) (next_le _)
  have nextTop : Tendsto next atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_gt_atTop (M (seq j))] with R hR
    apply le_of_not_gt
    intro hj
    exact (not_lt_of_ge ((next_le R).trans (mono.monotone hj.le))) hR
  let selected (R : ℝ) := seq (next R)
  let D' (R : ℝ) := if M (selected R) = R then D (selected R) else 1
  let P' (R : ℝ) : LabeledPositions :=
    if M (selected R) = R then P (selected R) else ⟨1, 1, fun _ => L * R, fun _ => 1⟩
  have hchosen (j : ℕ) :
      (0 < T (seq j) ∧ 1 ≤ D (seq j) ∧ (P (seq j)).Valid B L U (M (seq j))) ∧
      D (seq j) ≤ Real.log (M (seq j)) ^ (eps j) ∧ |err (seq j)| < eps j ∧
      (((P (seq j)).count : ℝ) *
          ((GramSpec.primeBand (T (seq j)) true false).card : ℝ) ^ 2 / D (seq j) ≤
        (recordCount m (P (seq j)).modulus (P (seq j)).count (P (seq j)).position
          (P (seq j)).label (T (seq j)) C₀ true false : ℝ)) ∧
      ¬ Real.sqrt ((P (seq j)).modulus : ℝ) * M (seq j) / ((P (seq j)).count : ℝ) ≤
        C * D (seq j) * Real.log (M (seq j)) ^ (200 : ℕ) := by
    obtain ⟨r, _, hr⟩ := hseq j
    rw [hr]
    exact (existsPoint j r).choose_spec.2
  have eData : ∀ᶠ R : ℝ in atTop,
      0 < T (selected R) ∧ 1 ≤ D' R ∧ (P' R).Valid B L U R := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have h := (hchosen (next R)).1
    refine ⟨h.1, ?_⟩
    by_cases hr : M (selected R) = R
    · simp only [D', P', ite_eq_left hr]
      refine ⟨h.2.1, ?_⟩
      have hv : (P (selected R)).Valid B L U (M (selected R)) := h.2.2
      rwa [hr] at hv
    · simp only [D', P', ite_eq_right hr]
      refine ⟨le_rfl, ?_⟩
      have hR₀ : 0 ≤ R := by linarith
      exact ⟨Nat.one_pos, by simpa using Real.one_le_rpow hR hB, Nat.one_pos,
        fun _ => ⟨le_rfl, mul_le_mul_of_nonneg_right hLU hR₀⟩,
        fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hEps := epsZero.comp nextTop
  have eD (ε : ℝ) (hε : 0 < ε) : ∀ᶠ R in atTop, D' R ≤ Real.log R ^ ε := by
    have he := (Metric.tendsto_nhds.mp hEps) ε hε
    filter_upwards [eventually_ge_atTop (Real.exp 1), he] with R hR he
    have hl : 1 ≤ Real.log R := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hR
    by_cases hr : M (selected R) = R
    · have := (hchosen (next R)).2.1
      change D (selected R) ≤ Real.log (M (selected R)) ^ eps (next R) at this
      rw [hr] at this
      simp only [D', ite_eq_left hr]
      exact this.trans (Real.rpow_le_rpow_of_exponent_le hl (by
        simpa [Real.dist_eq, abs_of_pos (heps _)] using he.le))
    · simpa only [D', ite_eq_right hr] using Real.one_le_rpow hl hε.le
  have eGram : Tendsto (fun R => GramSpec.kappa Δ R (T (selected R)) *
      Real.log R ^ (2 * A)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := (Metric.tendsto_nhds.mp hEps) ε hε
    filter_upwards [eventually_ge_atTop (Real.exp 1), he] with R hR he
    have hpos : 0 < R := (Real.exp_pos _).trans_le hR
    have hl : 0 ≤ Real.log R := Real.log_nonneg (by
      exact (Real.one_le_exp (by norm_num)).trans hR)
    have hr : R ≤ M (selected R) := next_le _
    have hlog := Real.log_le_log hpos hr
    have hTp : 0 < T (selected R) := (hchosen (next R)).1.1
    have hnonneg (x : ℝ) (hx : 0 ≤ Real.log x) :
        0 ≤ GramSpec.kappa Δ x (T (selected R)) := by
      unfold GramSpec.kappa
      positivity
    have hmono : GramSpec.kappa Δ R (T (selected R)) ≤
        GramSpec.kappa Δ (M (selected R)) (T (selected R)) := by
      unfold GramSpec.kappa
      gcongr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (hnonneg _ hl) (by positivity))]
    calc
      _ ≤ err (selected R) :=
        mul_le_mul hmono (Real.rpow_le_rpow hl hlog (by linarith))
          (by positivity) (hnonneg _ (hl.trans hlog))
      _ ≤ |err (selected R)| := le_abs_self _
      _ < eps (next R) := (hchosen (next R)).2.2.1
      _ < ε := by simpa [Real.dist_eq, abs_of_pos (heps _)] using he
  have done := hexpand (fun R => T (selected R)) D' (fun R => (P' R).modulus)
    (fun R => (P' R).count) (fun R => (P' R).position) (fun R => (P' R).label)
    eData eD eGram
  have htop : Tendsto (M ∘ seq) atTop atTop :=
    tendsto_atTop_mono bound tendsto_natCast_atTop_atTop
  obtain ⟨j, hj⟩ := (htop.eventually done).exists
  have hs : selected (M (seq j)) = seq j := by simp only [selected, next_exact]
  have hPs : P' (M (seq j)) = P (seq j) := by simp [P', hs]
  have hDs : D' (M (seq j)) = D (seq j) := by simp [D', hs]
  have h := hj true false
  simp only [Function.comp_apply] at h
  rw [hPs, hDs, hs] at h
  exact (hchosen j).2.2.2.2 (h (hchosen j).2.2.2.1)


/-- Combine the expansion bound with the polynomial lower bound on the
torsion order. The coefficient is absorbed in one power of the log scale. -/
private theorem denominator_bound {k μ n r : ℕ} {S M D C₁ b : ℝ}
    (hS : 1 ≤ S) (hM : 0 < M) (hr : 0 < r) (hD : D ≤ 2 * S ^ (2 : ℕ))
    (_hb : 0 ≤ b) (hC : 0 < C₁) (hcard : (r : ℝ) ≤ b * M)
    (hconst : 2 * C₁ * b * (k.factorial : ℝ) ≤ S)
    (hexpand : Real.sqrt (n : ℝ) * M / (r : ℝ) ≤ C₁ * D * S ^ (200 : ℕ))
    (hμ : μ ≤ (k.factorial * n) ^ (k * k)) :
    (μ : ℝ) ≤ S ^ (406 * (k * k)) := by
  have hh := (div_le_iff₀ (by exact_mod_cast hr : 0 < (r : ℝ))).1 hexpand
  have hf : 1 ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hs : 0 ≤ S := by linarith
  have hh' : Real.sqrt (n : ℝ) ≤ 2 * C₁ * b * S ^ (202 : ℕ) := by
    apply (le_of_mul_le_mul_right ?_ hM)
    calc
      _ ≤ C₁ * D * S ^ (200 : ℕ) * (r : ℝ) := hh
      _ ≤ C₁ * (2 * S ^ (2 : ℕ)) * S ^ (200 : ℕ) * (b * M) := by
        gcongr
      _ = _ := by ring
  have hsqrt : (k.factorial : ℝ) * Real.sqrt (n : ℝ) ≤ S ^ (203 : ℕ) := calc
    _ ≤ (k.factorial : ℝ) * (2 * C₁ * b * S ^ (202 : ℕ)) := by gcongr
    _ = (2 * C₁ * b * (k.factorial : ℝ)) * S ^ (202 : ℕ) := by ring
    _ ≤ S * S ^ (202 : ℕ) := by gcongr
    _ = _ := by ring
  have hn : (k.factorial : ℝ) * n ≤ S ^ (406 : ℕ) := calc
    _ ≤ ((k.factorial : ℝ) * Real.sqrt (n : ℝ)) ^ (2 : ℕ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      gcongr
      nlinarith
    _ ≤ (S ^ (203 : ℕ)) ^ (2 : ℕ) := by gcongr
    _ = _ := by rw [← pow_mul]
  rw [pow_mul]
  exact (by exact_mod_cast hμ : (μ : ℝ) ≤ ((k.factorial : ℝ) * (n : ℝ)) ^ (k * k)).trans
    (pow_le_pow_left₀ (by positivity) hn _)

set_option maxHeartbeats 900000 in
theorem commonDenominator : CommonDenominatorSpec.commonDenominatorStatement.{u,v,w,z,s} := by
  classical
  intro k
  refine ⟨406 * (k * k), ?_⟩
  intro D C Δ bg BT Bsplit hΔ hΔ' hbg ι l N k' d X V E _ _ _ G A ρ m δ M S hk hM hdata hsub hGram
  have STop : Tendsto S l atTop := Real.tendsto_log_atTop.comp hM
  have hS1 := STop.eventually_ge_atTop 1
  have hM1 := hM.eventually_ge_atTop 1
  have hP := eventually_prime_count STop
    ((le_max_left _ _).trans (le_of_lt hbg)) (hdata.mono fun _ h => h.1)
  have roots (j : ι) : ∃ a : V j, ∀ b, m j b ≤ m j a := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (m j) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  let root (j : ι) := (roots j).choose
  have hroot (j : ι) := (roots j).choose_spec
  let μ (j : ι) := m j (root j)
  let U (j : ι) := Component (G j).incidence (μ j) (root j)
  let (j : ι) : Fintype (U j) := Fintype.ofFinite _
  let r (j : ι) := Fintype.card (U j)
  let b (j : ι) : U j ≃ Fin (r j) := Fintype.equivFin _
  let x (j : ι) (a : Fin (r j)) := SpRelationSpec.position (G j).windows (b j |>.symm a).val
  have hr (j : ι) : 0 < r j :=
    Fintype.card_pos_iff.mpr ⟨⟨root j, .refl⟩⟩
  let loss (j : ι) := max 1 (2 * ((G j).J₀ : ℝ) / δ j)
  have hloss (j : ι) : 1 ≤ loss j := le_max_left _ _
  have hsub1 : ∀ᶠ j in l, ((G j).J₀ : ℝ) ≤ S j ∧ (δ j)⁻¹ ≤ S j := by
    simpa only [Real.rpow_one] using hsub 1 zero_lt_one
  have hLossBound : ∀ᶠ j in l, loss j ≤ 2 * S j ^ (2 : ℕ) := by
    filter_upwards [hsub1, hdata, hS1] with j hs hd h1
    apply max_le
    · nlinarith
    · rw [div_eq_mul_inv]
      calc
        _ = 2 * ((G j).J₀ * (δ j)⁻¹) := by ring
        _ ≤ _ := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hs.1 hs.2 (inv_nonneg.mpr hd.2.2.1.le) (by linarith)) (by norm_num)
  have hLossSub (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in l, loss j ≤ Real.log (M j) ^ ε := by
    have he : 0 < ε / 4 := by positivity
    have ht := ((tendsto_rpow_atTop (by linarith : 0 < ε / 2)).comp STop).eventually_ge_atTop 2
    filter_upwards [hsub (ε / 4) he, ht, hdata, hS1] with j hs ht hd h1
    change loss j ≤ S j ^ ε
    apply max_le (Real.one_le_rpow h1 hε.le)
    rw [div_eq_mul_inv]
    calc
      _ = 2 * ((G j).J₀ * (δ j)⁻¹) := by ring
      _ ≤ 2 * (S j ^ (ε / 4) * S j ^ (ε / 4)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hs.1 hs.2 (inv_nonneg.mpr hd.2.2.1.le) (by positivity)) (by norm_num)
      _ ≤ S j ^ (ε / 2) * (S j ^ (ε / 4) * S j ^ (ε / 4)) :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by
        have hS : 0 < S j := by linarith
        rw [← Real.rpow_add hS, ← Real.rpow_add hS]
        congr 1
        ring
  obtain ⟨S₀, hdegree⟩ := SpTorsion.componentDegree.{u,v,w,z} (Bsplit : ℝ) (1 / 2)
    (by positivity) (by norm_num)
  have graphFacts : ∀ᶠ j in l,
      (∀ e, Retained (G j).incidence (μ j) e →
        Retained (G j).incidence (μ j) ((G j).incidence.reverse e)) ∧
      (∀ a : U j, m j a.val = μ j) ∧
      ∀ a : U j, δ j * (primeCount (G j).T : ℝ) ^ 2 / 2 ≤
        (retainedDegree (G j).incidence (μ j) a.val : ℝ) := by
    filter_upwards [hdata, hP, hsub1, STop.eventually_ge_atTop S₀] with j hd hp hs hS
    obtain ⟨_, _, hδ, hsamp, hpow, hmin⟩ := hd
    have hμ := (hsamp.1 (root j)).1
    have logBound : Real.log (μ j : ℝ) ≤ (Bsplit : ℝ) * S j := by
      simpa only [Real.log_pow] using Real.log_le_log (by exact_mod_cast hμ) (hpow (root j))
    obtain ⟨hreverse, _, hdeg⟩ :=
      hdegree (N j) (k' j) (d j) (X j) (V j) (E j) C (G j) (μ j)
      (root j) (δ j) hS hp.1 hδ hs.1 hs.2 hp.2 hμ logBound hmin
    exact ⟨hreverse, (SpTorsion.chain (N j) (k' j) (d j) (X j) (V j) (E j) C
      (G j) (A j) (ρ j) (m j) (root j) hsamp (hroot j)).1,
      fun a => by convert hdeg a using 1; ring⟩
  let Good (j : ι) := ∃ (i n : ℕ) (a : U j → (ZMod n)ˣ),
    1 ≤ i ∧ i ≤ k ∧ 0 < n ∧ n ∣ (μ j) ^ i ∧ μ j ≤ (k.factorial * n) ^ (k * k) ∧
    (r j : ℝ) * (primeCount (G j).T : ℝ) ^ 2 / loss j ≤
      (recordCount i n (r j) (x j) (a ∘ (b j).symm) (G j).T C.discrepancy true false : ℝ)
  have hgood : ∀ᶠ j in l, 1 < μ j → Good j := by
    filter_upwards [hdata, graphFacts] with j hd hf hμ
    obtain ⟨q, i, jj, n, _, _, _, _, hi, hij, hjk, _, hn, _, hdvd, hpower,
      L, hL', Λj, hΛj, c, s, rest, φ, a, hφ, ha, hcong⟩ :=
      SpTorsion.torsion (N j) (k' j) (d j) (X j) (V j) (E j) C (G j) (A j)
        (ρ j) (m j) (root j) hd.2.2.2.1 (hroot j) hμ
    have hk' := hk j
    have hpower' : μ j ≤ (k.factorial * n) ^ (k * k) := calc
      _ ≤ ((k' j).factorial * n) ^ (k' j * k' j) := hpower
      _ ≤ (k.factorial * n) ^ (k' j * k' j) :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right n (Nat.factorial_le hk')) _
      _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos (Nat.factorial_pos k) hn)
        (Nat.mul_le_mul hk' hk')
    exact ⟨i, n, a, hi, hij.trans (hjk.trans hk'), hn, hdvd, hpower',
      tuple_count (G j) (μ j) (root j) (δ j) i n hi hdvd hf.2.2 (b j) a hcong hd.2.2.1⟩
  have chooseData (j : ι) : ∃ (i : ℕ) (P : LabeledPositions),
      ∃ hc : P.count = r j, (∀ a, P.position a =
        SpRelationSpec.position (G j).windows
          ((b j).symm (Fin.cast hc a)).val) ∧
      0 < P.modulus ∧
      (Good j →
        1 ≤ i ∧ i ≤ k ∧ P.modulus ∣ (μ j) ^ i ∧
        μ j ≤ (k.factorial * P.modulus) ^ (k * k) ∧
        (P.count : ℝ) * ((GramSpec.primeBand (G j).T true false).card : ℝ) ^ 2 / loss j ≤
          (recordCount i P.modulus P.count P.position P.label (G j).T C.discrepancy
            true false : ℝ)) ∧
      (¬ Good j → P.modulus = 1) := by
    by_cases h : Good j
    · obtain ⟨i, n, a, hi, hik, hn, hdvd, hpower, hcount⟩ := h
      refine ⟨i, ⟨n, r j, x j, a ∘ (b j).symm⟩, rfl, fun _ => rfl, hn,
        fun _ => ⟨hi, hik, hdvd, hpower, ?_⟩, fun no => (no ⟨i, n, a, hi, hik, hn,
          hdvd, hpower, hcount⟩).elim⟩
      simpa only [primeCount, band_eq] using hcount
    · exact ⟨1, ⟨1, r j, x j, fun _ => 1⟩, rfl, fun _ => rfl, Nat.one_pos,
        fun no => (h no).elim, fun _ => rfl⟩
  choose i P hcount hpos hn hchosen hdefault using chooseData
  have hpositions (j : ι) (a : Fin (P j).count) :
      C.lower * M j ≤ (P j).position a ∧ (P j).position a ≤ C.upper * M j :=
    by rw [hpos j a]; exact (G j).positions _
  have hsep (j : ι) (a b' : Fin (P j).count) (hab : a ≠ b') :
      1 ≤ |(P j).position a - (P j).position b'| := by
    rw [hpos j a, hpos j b']
    apply (G j).windows.separated
    intro eq
    apply hab
    exact Fin.cast_injective _ ((b j).symm.injective (Subtype.ext eq))
  have hB : 0 ≤ ((Bsplit * k : ℕ) : ℝ) := by positivity
  have valid : ∀ᶠ j in l, 0 < (G j).T ∧ 1 ≤ loss j ∧
      (P j).Valid (Bsplit * k : ℕ) C.lower C.upper (M j) := by
    filter_upwards [hdata, hM1] with j hd hm
    refine ⟨(G j).T_pos, hloss j, hn j, ?_, by rw [hcount]; exact hr j,
      hpositions j, hsep j⟩
    by_cases hg : Good j
    · obtain ⟨hi, hik, hdvd, _, _⟩ := hchosen j hg
      have hμpos := (hd.2.2.2.1.1 (root j)).1
      have hdvd' : ((P j).modulus : ℝ) ≤ (μ j : ℝ) ^ i j := by
        exact_mod_cast Nat.le_of_dvd (pow_pos hμpos _) hdvd
      rw [Real.rpow_natCast, pow_mul]
      calc
        _ ≤ _ := hdvd'
        _ ≤ (M j ^ Bsplit) ^ i j := by
          gcongr
          exact hd.2.2.2.2.1 (root j)
        _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ hm) hik
    · rw [hdefault j hg]
      simpa using Real.one_le_rpow hm hB
  have hA : 100 ≤ (SpScaleSpec.A1 D : ℝ) := by
    exact_mod_cast (show 100 ≤ SpScaleSpec.A1 D by unfold SpScaleSpec.A1; omega)
  have exps (f : Fin (k + 1)) : ∀ᶠ j in l, Good j → i j = f.val →
      (μ j : ℝ) ≤ S j ^ (406 * (k * k)) := by
    by_cases hf : 1 ≤ f.val
    · obtain ⟨C₁, hC₁, he⟩ := expansion_on_filter Δ (SpScaleSpec.A1 D) (Bsplit * k : ℕ)
        C.lower C.upper C.discrepancy hΔ hΔ' hA hB C.lower_pos C.lower_le_upper
        C.discrepancy_pos.le f.val hf
      have H := he M (fun j => (G j).T) loss P hM valid hLossSub hGram
      filter_upwards [H, hS1, hM1, hLossBound,
        STop.eventually_ge_atTop (2 * C₁ * (C.upper + 1) * (k.factorial : ℝ))]
        with j hh hS hM' hl hc hg hij
      obtain ⟨_, _, _, hpower, hlow⟩ := hchosen j hg
      rw [hij] at hlow
      have hU : 0 ≤ C.upper := C.lower_pos.le.trans C.lower_le_upper
      have hcard' := list_card_bound hM' hU (fun a =>
        ⟨(mul_nonneg C.lower_pos.le (by linarith)).trans (hpositions j a).1,
          (hpositions j a).2⟩) (hsep j)
      exact denominator_bound hS (by linarith) (by rw [hcount]; exact hr j) hl (by linarith)
        hC₁ hcard' hc (hh hlow) hpower
    · exact Filter.Eventually.of_forall fun j hg hij =>
        (hf (hij ▸ (hchosen j hg).1)).elim
  have expAll : ∀ᶠ j in l, ∀ f : Fin (k + 1), Good j → i j = f.val →
      (μ j : ℝ) ≤ S j ^ (406 * (k * k)) := Filter.eventually_all.mpr exps
  filter_upwards [expAll, hgood, graphFacts, hS1] with j he hg hf hs
  refine ⟨root j, hroot j, ?_, hf.1, fun a => ⟨hf.2.1 a, hf.2.2 a⟩⟩
  by_cases hj : 1 < μ j
  · have g := hg hj
    exact he ⟨i j, Nat.lt_succ_of_le (hchosen j g).2.1⟩ g rfl
  · have hle : (μ j : ℝ) ≤ 1 := by exact_mod_cast (show μ j ≤ 1 by omega)
    exact hle.trans (one_le_pow₀ hs)


end

end LocalUniformity.CommonDenominator
