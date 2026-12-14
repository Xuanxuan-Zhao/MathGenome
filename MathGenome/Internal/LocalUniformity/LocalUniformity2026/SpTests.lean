import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpTests
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteModels
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
import Batteries.Tactic.OpenPrivate
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LocalUniformity.SpTests

open SpecdefSpec FiniteModelsSpec SpTestsSpec
open scoped BigOperators
open Filter

universe u v

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

private theorem stretch_mul_factorial {D k r : ℕ} (hr : r ≤ D) :
    filtrationStretch D k r * r.factorial = k * D.factorial :=
  Nat.div_mul_cancel (dvd_mul_of_dvd_right (Nat.factorial_dvd_factorial hr) k)

private theorem initial_le_stretch {D k r : ℕ} (hr : r ≤ D) :
    k ≤ filtrationStretch D k r := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos r)
  rw [stretch_mul_factorial hr]
  exact Nat.mul_le_mul_left k (Nat.factorial_le hr)

theorem fullLayers : fullLayersStatement := by
  intro D k r _ _ hr
  refine ⟨initial_le_stretch hr, ?_⟩
  intro r' hr' hlt hrD
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos r)
  rw [stretch_mul_factorial hr, mul_assoc]
  calc
    r' * (filtrationStretch D k r' * r.factorial) =
        filtrationStretch D k r' * (r' * r.factorial) := by ac_rfl
    _ ≤ filtrationStretch D k r' * r'.factorial := by
      apply Nat.mul_le_mul_left
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr'.ne'
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
    _ = k * D.factorial := stretch_mul_factorial hrD

private theorem layer_eq_top {D k r i : ℕ} (he : 0 < filtrationStretch D k r)
    (hi : i ≤ filtrationStretch D k r) (N : NilpotentLieGroup.{u,v}) :
    characteristicLayer N D k r i = ⊤ := by
  have h : i ⌈/⌉ filtrationStretch D k r ≤ 1 :=
    (ceilDiv_le_iff_le_mul he).mpr (by simpa using hi)
  simp [characteristicLayer, show i ⌈/⌉ filtrationStretch D k r - 1 = 0 by omega]

theorem accommodation : accommodationStatement.{u,v} := by
  intro D k r hk hr hrD N M hM l hl c
  have he : 0 < filtrationStretch D k r := hk.trans_le (initial_le_stretch hrD)
  have hle : l ≤ r * filtrationStretch D k r :=
    hl.trans (Nat.le_mul_of_pos_left _ hr)
  let emb : Fin (l + 1) ↪ Fin (r * filtrationStretch D k r + 1) :=
    Fin.castLEEmb (Nat.succ_le_succ hle)
  let coeff (i : Fin (r * filtrationStretch D k r + 1)) : N.Algebra :=
    if h : i.val < l + 1 then c ⟨i.val, h⟩ else 0
  have hzero : N.exp 0 = 1 := by
    have h := Bch.integerPower N (1 : N.G) 0
    simpa [NilpotentLieGroup.realPower] using h
  let p : M.AdaptedPolynomial :=
    ⟨coeff, fun i => by
      change N.exp (coeff i) ∈ M.layer i
      by_cases h : i.val < l + 1
      · rw [hM, layer_eq_top he (by omega)]
        exact Subgroup.mem_top _
      · simp only [coeff, dite_eq_right h, hzero, Subgroup.one_mem]⟩
  refine ⟨p, funext fun t => congrArg N.exp ?_⟩
  change (∑ i : Fin (r * filtrationStretch D k r + 1), t ^ (i : ℕ) • coeff i) = ∑ i : Fin (l + 1), t ^ (i : ℕ) • c i
  symm
  calc
    (∑ i : Fin (l + 1), t ^ (i : ℕ) • c i) =
        ∑ i ∈ Finset.univ.map emb, t ^ (i : ℕ) • coeff i := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change t ^ i.val • c i =
        t ^ i.val • (if h : i.val < l + 1 then c ⟨i.val, h⟩ else 0)
      rw [dite_eq_left i.isLt]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ i.val < l + 1 := fun h => hi (Finset.mem_map.mpr
        ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp only [coeff, dite_eq_right hn, smul_zero]

theorem zeroDimension : zeroDimensionStatement.{u,v} := by
  intro N l M ⟨B⟩ g F n
  have hd : Module.finrank ℝ N.Algebra = 0 := by
    rw [Module.finrank_eq_card_basis B.basis, Fintype.card_fin]
  have : Subsingleton N.Algebra := Module.finrank_zero_iff.mp hd
  rw [← (Bch.diffeomorphism N).2.1 (g n), ← (Bch.diffeomorphism N).2.1 1,
    Subsingleton.elim (N.log (g n)) (N.log 1)]

private abbrev series (N : NilpotentLieGroup.{u,v}) (n : ℕ) : LieIdeal ℝ N.Algebra :=
  LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra n

@[simp] private theorem series_zero (N : NilpotentLieGroup.{u,v}) : series N 0 = ⊤ := rfl

private theorem series_succ (N : NilpotentLieGroup.{u,v}) (n : ℕ) :
    series N (n + 1) = ⁅(⊤ : LieIdeal ℝ N.Algebra), series N n⁆ :=
  LieModule.lowerCentralSeries_succ ℝ N.Algebra N.Algebra n

private theorem series_eq_bot_of_finrank (N : NilpotentLieGroup.{u,v}) (r : ℕ)
    (hd : Module.finrank ℝ N.Algebra = r) : series N r = ⊥ := by
  have := ExpDerivative.nilpotentAlgebra N
  obtain ⟨cutoff, hcutoff⟩ := LieModule.IsNilpotent.nilpotent ℝ N.Algebra N.Algebra
  change series N cutoff = ⊥ at hcutoff
  have stable {n : ℕ} (h : series N (n + 1) = series N n) : series N n = ⊥ := by
    have ht (m : ℕ) : series N (n + m) = series N n := by
      induction m with
      | zero => simp
      | succ m ih =>
        change series N (n + m + 1) = series N n
        rw [series_succ, ih, ← series_succ, h]
    have hm := LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra
      (show cutoff ≤ n + cutoff by omega)
    change series N (n + cutoff) ≤ series N cutoff at hm
    rw [ht] at hm
    rw [hcutoff] at hm
    exact eq_bot_iff.mpr hm
  have hdim (n : ℕ) : Module.finrank ℝ (series N n).toSubmodule ≤ r - n := by
    induction n with
    | zero =>
      rw [series_zero, Nat.sub_zero]
      change Module.finrank ℝ (⊤ : Submodule ℝ N.Algebra) ≤ r
      rw [finrank_top, hd]
    | succ n ih =>
      by_cases hz : series N (n + 1) = ⊥
      · rw [hz, LieSubmodule.bot_toSubmodule, finrank_bot]
        omega
      have hle := LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra
        (Nat.le_succ n)
      have hlt : series N (n + 1) < series N n := lt_of_le_of_ne hle
        (fun he => hz (he.trans (stable he)))
      have hs : (series N (n + 1)).toSubmodule < (series N n).toSubmodule :=
        lt_of_le_of_ne hle (fun he => hlt.ne (LieSubmodule.toSubmodule_injective he))
      have := Submodule.finrank_lt_finrank_of_lt hs
      omega
  apply LieSubmodule.toSubmodule_injective
  rw [LieSubmodule.bot_toSubmodule]
  exact Submodule.finrank_eq_zero.mp (by have := hdim r; omega)

private theorem exp_series (N : NilpotentLieGroup.{u,v}) (n : ℕ) :
    ((⊤ : Subgroup N.G).lowerCentralSeries n : Set N.G) =
      N.exp '' (series N n : Set N.Algebra) := by
  induction n with
  | zero =>
    have hsurj := (Bch.diffeomorphism N).2.1.surjective
    simpa [Set.image_univ] using (Set.range_eq_univ.mpr hsurj).symm
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm,
      Bch.idealCommutator N (series N n) _ ih, series_succ]

private def stretchedLieFiltration (N : NilpotentLieGroup.{u,v}) (r e : ℕ) (he : 0 < e)
    (hr : series N r = ⊥) : BchSpec.LieFiltration N (r * e) where
  layer i := (series N ((i ⌈/⌉ e) - 1)).toLieSubalgebra
  layer_zero := by simp
  layer_one := by
    have hh : 1 ⌈/⌉ e ≤ 1 := (ceilDiv_le_iff_le_mul he).2 (by simpa using Nat.succ_le_of_lt he)
    simp [show 1 ⌈/⌉ e - 1 = 0 by omega]
  decreasing := by
    intro i j hij
    exact LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra
      (Nat.sub_le_sub_right ((gc_mul_ceilDiv he).monotone_l hij) 1)
  trivial i hi := by
    have hx : r < i ⌈/⌉ e := by
      by_contra! hn
      have := (ceilDiv_le_iff_le_mul he).1 hn
      rw [mul_comm e r] at this
      omega
    have hh := LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra
      (show r ≤ i ⌈/⌉ e - 1 by omega)
    change (series N (i ⌈/⌉ e - 1)).toLieSubalgebra = ⊥
    rw [show series N (i ⌈/⌉ e - 1) = ⊥ by exact eq_bot_iff.mpr (hr ▸ hh)]
    rfl
  bracket_mem i j x y hx hy := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [Nat.zero_add]
      exact lie_mem_right ℝ N.Algebra _ x y hy
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [Nat.add_zero]
      exact lie_mem_left ℝ N.Algebra _ x y hx
    let a := i ⌈/⌉ e
    let b := j ⌈/⌉ e
    have ha : i ≤ e * a := (ceilDiv_le_iff_le_mul he).1 le_rfl
    have hb : j ≤ e * b := (ceilDiv_le_iff_le_mul he).1 le_rfl
    have ha₀ : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h, hi.ne'] at ha
    have hb₀ : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h, hj.ne'] at hb
    have hab : (i + j) ⌈/⌉ e ≤ a + b :=
      (ceilDiv_le_iff_le_mul he).2 (by rw [mul_add]; exact Nat.add_le_add ha hb)
    have hbr := LieAlgebrasAndRepresentations.lowerCentralSeries_bracket
      (k := ℝ) (L := N.Algebra) a b ha₀ hb₀
    have hm : ⁅x, y⁆ ∈ series N (a + b - 1) :=
      hbr (LieSubmodule.lie_mem_lie hx hy)
    exact LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra
      (Nat.sub_le_sub_right hab 1) hm

private theorem bounded_heights {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (h : ∀ i, ∃ q : ℚ, (q : ℝ) = x i) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ i, RationalEntryHeightAtMost (x i) M := by
  classical
  choose q hq using h
  let H := Finset.univ.sup fun i => rationalHeight (q i)
  refine ⟨max 1 H, le_max_left _ _, fun i => ⟨q i, hq i, ?_⟩⟩
  exact_mod_cast (Finset.le_sup (f := fun i => rationalHeight (q i)) (Finset.mem_univ i)).trans
    (le_max_right 1 H)

open private entryHeight_mono entryHeight_sum_mul basis_entry_height budget_mono_depth
  basis_equivFun_symm_single from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private abbrev heightBudget := RationalOpsSpec.iteratedBudget

private theorem bracket_span (N : NilpotentLieGroup.{u,v}) (n : ℕ) :
    (series N (n + 1)).toSubmodule =
      Submodule.map₂ (LieAlgebra.ad ℝ N.Algebra).toLinearMap ⊤ (series N n).toSubmodule := by
  rw [series_succ, LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.map₂_eq_span_image2]
  congr 1
  ext x
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, Submodule.mem_top, b, b.property, rfl⟩
  · rintro ⟨a, _, b, hb, rfl⟩
    exact ⟨⟨a, LieSubmodule.mem_top _⟩, ⟨b, hb⟩, rfl⟩

/-- Fixed-length nested brackets span the corresponding Lie lower-central term. -/
private theorem series_generators {N : NilpotentLieGroup.{u,v}} {l r H : ℕ}
    {X : FilteredNilmanifold N l} (B : AdaptedIntegralBasis X r)
    (hH : 1 ≤ H) (hB : ChartSpec.RationalBasis B.basis H) (n : ℕ) :
    ∃ m : ℕ, ∃ v : Fin m → N.Algebra,
      Submodule.span ℝ (Set.range v) = (series N n).toSubmodule ∧
      ∀ i j, RationalEntryHeightAtMost (B.basis.repr (v i) j) (heightBudget r H n) := by
  induction n with
  | zero =>
    exact ⟨r, B.basis, by simp, fun i j => entryHeight_mono
      (hH.trans (GridsInducedCoordinates.inputHeight_le_budget hH))
      (basis_entry_height B.basis i j)⟩
  | succ n ih =>
    obtain ⟨m, v, hv, hvc⟩ := ih
    let w : Fin r × Fin m → N.Algebra := fun p => ⁅B.basis p.1, v p.2⁆
    let e := Fintype.equivFin (Fin r × Fin m)
    have hrange : Set.range (w ∘ e.symm) = Set.image2 (fun x y : N.Algebra => ⁅x,y⁆)
        (Set.range B.basis) (Set.range v) := by
      rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
      ext z
      constructor
      · rintro ⟨⟨i,j⟩, rfl⟩
        exact ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
        exact ⟨(i,j), rfl⟩
    refine ⟨_, w ∘ e.symm, ?_, ?_⟩
    · rw [hrange, bracket_span, ← hv, ← B.basis.span_eq, Submodule.map₂_span_span]
      rfl
    · intro i j
      change RationalEntryHeightAtMost (B.basis.repr (w (e.symm i)) j) _
      cases h : e.symm i with
      | mk a b =>
        change RationalEntryHeightAtMost (B.basis.repr ⁅B.basis a, v b⁆ j) _
        have hsum : B.basis.repr ⁅B.basis a, v b⁆ j =
            ∑ p, B.basis.repr (v b) p * B.basis.repr ⁅B.basis a, B.basis p⁆ j := by
          conv_lhs => rw [← B.basis.sum_repr (v b)]
          simp only [lie_sum, lie_smul, map_sum, map_smul, Finsupp.finsetSum_apply,
            Finsupp.smul_apply, smul_eq_mul]
        rw [hsum]
        exact entryHeight_mono (RationalOps.iteratedGrowth r H n r hH le_rfl).1.2.2.1
          (entryHeight_sum_mul (hH.trans (GridsInducedCoordinates.inputHeight_le_budget hH))
            _ _ (hvc b) (fun p => entryHeight_mono
              (GridsInducedCoordinates.inputHeight_le_budget hH) (hB a p j)))

private theorem append_tail {N : NilpotentLieGroup.{u,v}} {a b : ℕ}
    (v : Fin a → N.Algebra) (w : Fin b → N.Algebra) (j : ℕ) :
    basisTail (Fin.append v w) (a + j) = basisTail w j := by
  unfold basisTail
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine Fin.addCases (fun p hp => ?_) (fun p hp => ?_) i hi
    · change a + j ≤ p.val at hp
      omega
    · change a + j ≤ a + p.val at hp
      exact ⟨p, Nat.le_of_add_le_add_left hp, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.natAdd a, Nat.add_le_add_left hi a, by simp⟩

private theorem append_span {N : NilpotentLieGroup.{u,v}} {a b : ℕ}
    (v : Fin a → N.Algebra) (w : Fin b → N.Algebra) :
    basisTail (Fin.append v w) 0 =
      Submodule.span ℝ (Set.range v) ⊔ Submodule.span ℝ (Set.range w) := by
  rw [basisTail, show {i : Fin (a + b) | 0 ≤ i.val} = Set.univ by ext; simp,
    Set.image_univ, ← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun p => ?_) (fun p => ?_) i
    · exact Or.inl ⟨p, by simp⟩
    · exact Or.inr ⟨p, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i.castAdd b, by simp⟩
    · exact ⟨i.natAdd a, by simp⟩

/-- Concatenate the bracket generators in order of increasing depth. -/
private theorem series_ordered_generators {N : NilpotentLieGroup.{u,v}} {l r H : ℕ}
    {X : FilteredNilmanifold N l} (B : AdaptedIntegralBasis X r) (hH : 1 ≤ H)
    (hB : ChartSpec.RationalBasis B.basis H) (a m : ℕ) :
    ∃ d : ℕ, ∃ v : Fin d → N.Algebra,
      basisTail v 0 = (series N a).toSubmodule ∧
      (∀ n, a ≤ n → n ≤ a + m → ∃ j, basisTail v j = (series N n).toSubmodule) ∧
      ∀ i j, RationalEntryHeightAtMost (B.basis.repr (v i) j) (heightBudget r H (a + m)) := by
  induction m generalizing a with
  | zero =>
    obtain ⟨d, v, hv, hh⟩ := series_generators B hH hB a
    have hv' : basisTail v 0 = (series N a).toSubmodule := by
      simpa [basisTail, show {i : Fin d | 0 ≤ i.val} = Set.univ by ext; simp] using hv
    refine ⟨d, v, hv', fun n hn hna => ⟨0, ?_⟩, hh⟩
    simpa [show n = a by omega] using hv'
  | succ m ih =>
    obtain ⟨d, v, hv, hvt, hh⟩ := ih (a + 1)
    obtain ⟨e, w, hw, hwc⟩ := series_generators B hH hB a
    have h : basisTail (Fin.append w v) 0 = (series N a).toSubmodule := by
      rw [append_span, hw]
      have hv' : Submodule.span ℝ (Set.range v) = (series N (a+1)).toSubmodule := by
        simpa [basisTail, show {i : Fin d | 0 ≤ i.val} = Set.univ by ext; simp] using hv
      rw [hv']
      exact sup_eq_left.mpr (LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra
        (Nat.le_succ a))
    refine ⟨e+d, Fin.append w v, h, ?_, ?_⟩
    · intro n han hn
      by_cases ha : n = a
      · exact ⟨0, ha ▸ h⟩
      · obtain ⟨j, hj⟩ := hvt n (by omega) (by omega)
        exact ⟨e+j, (append_tail w v j).trans hj⟩
    · intro i j
      refine Fin.addCases (fun p => ?_) (fun p => ?_) i
      · rw [Fin.append_left]
        exact entryHeight_mono (budget_mono_depth hH (by omega)) (hwc p j)
      · rw [Fin.append_right]
        simpa only [show a + (m + 1) = (a + 1) + m by omega] using hh p j

private theorem ordered_cut {r d : ℕ} (p : Fin r ↪o Fin d) (j : ℕ) :
    ∃ l ≤ r, {i : Fin r | j ≤ (p i).val} = {i : Fin r | l ≤ i.val} := by
  classical
  let S : Set ℕ := {n | ∃ i : Fin r, i.val = n ∧ j ≤ (p i).val}
  by_cases hs : S.Nonempty
  · obtain ⟨i, hi, hj⟩ := Nat.find_spec hs
    refine ⟨Nat.find hs, by omega, ?_⟩
    ext k
    exact ⟨fun hk => Nat.find_min' hs ⟨k,rfl,hk⟩, fun hk =>
      hj.trans (p.monotone (show i ≤ k from by exact hi.le.trans hk))⟩
  · refine ⟨r, le_rfl, ?_⟩
    ext i
    exact ⟨fun hi => (hs ⟨i.val,i,rfl,hi⟩).elim, fun hi => (i.isLt.not_ge hi).elim⟩

/-- Select generators deepest first so every series term is a tail and bracketing
moves each tail into the next one. -/
private theorem series_reference_basis {N : NilpotentLieGroup.{u,v}} {l r H : ℕ}
    {X : FilteredNilmanifold N l} (B : AdaptedIntegralBasis X r) (hH : 1 ≤ H)
    (hB : ChartSpec.RationalBasis B.basis H) (hbot : series N r = ⊥) :
    ∃ b : Module.Basis (Fin r) ℝ N.Algebra,
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (b i) j) (heightBudget r H r)) ∧
      (∀ n, ∃ j ≤ r, (series N n).toSubmodule = basisTail (fun i => b i) j) ∧
      (∀ j (x y : N.Algebra), y ∈ basisTail (fun i => b i) j →
        ⁅x,y⁆ ∈ basisTail (fun i => b i) (j+1)) := by
  classical
  obtain ⟨d,v,hv,hvt,hh⟩ := series_ordered_generators B hH hB 0 r
  have hv' : Submodule.span ℝ (Set.range v) = ⊤ := by
    simpa [basisTail, show {i : Fin d | 0 ≤ i.val} = Set.univ by ext; simp] using hv
  obtain ⟨s,p,b,_,hb,ht⟩ := GridsInducedCoordinates.orderedBasisOfSurjective v hv'
  have heq : s = r := by
    rw [← Fintype.card_fin s, ← Module.finrank_eq_card_basis b,
      Module.finrank_eq_card_basis B.basis, Fintype.card_fin]
  subst s
  have hseries (n : ℕ) : ∃ j ≤ r, (series N n).toSubmodule = basisTail (fun i => b i) j := by
    by_cases hn : n ≤ r
    · obtain ⟨j,hj⟩ := hvt n (Nat.zero_le n) (by simpa using hn)
      obtain ⟨a,ha,he⟩ := ordered_cut p j
      refine ⟨a,ha,?_⟩
      rw [← hj]
      unfold basisTail
      rw [← ht j, he]
    · have hz : series N n = ⊥ := eq_bot_iff.mpr
        (hbot ▸ LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra
          (by omega : r ≤ n))
      refine ⟨r, le_rfl, ?_⟩
      rw [hz, LieSubmodule.bot_toSubmodule, basisTail]
      rw [show {i : Fin r | r ≤ i.val} = ∅ by ext i; simp [i.isLt.not_ge]]
      simp
  refine ⟨b, fun i j => hb i ▸ ?_, hseries, ?_⟩
  · simpa only [Nat.zero_add] using hh (p i) j
  · intro j x y hy
    change y ∈ basisTail (fun i => b i) j at hy
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
      rw [lie_add]; exact Submodule.add_mem _ ha hb) (fun c a _ ha => by
      rw [lie_smul]; exact Submodule.smul_mem _ c ha) hy
    rintro _ ⟨i, hi, rfl⟩
    have he : ∃ n, b i ∉ series N n := ⟨r, by simpa [hbot] using b.ne_zero i⟩
    let n := Nat.find he
    have hn : 0 < n := by
      have := Nat.find_spec he
      by_contra! hn
      have heq : Nat.find he = 0 := by omega
      simp [heq] at this
    have hin : b i ∈ series N (n-1) := by
      by_contra hh
      exact (Nat.find_min he (show n-1 < n by omega)) hh
    have hbr : ⁅x,b i⁆ ∈ series N n := by
      have heq : n = n-1+1 := by omega
      have hbr : ⁅x,b i⁆ ∈ series N (n-1+1) := by
        rw [series_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hin
      rwa [← heq] at hbr
    obtain ⟨a,_,ha⟩ := hseries n
    have hnot : b i ∉ basisTail (fun i => b i) a := by
      rw [← ha]
      exact Nat.find_spec he
    have hia : i.val < a := Nat.lt_of_not_ge fun h =>
      hnot (Submodule.subset_span ⟨i,h,rfl⟩)
    have hja : j+1 ≤ a := by change j ≤ i.val at hi; omega
    apply Submodule.span_mono (Set.image_mono (fun p hp => hja.trans hp))
    change ⁅x,b i⁆ ∈ basisTail (fun i => b i) a
    rwa [← ha]

private theorem basis_height {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) :
    ∃ H : ℕ, 1 ≤ H ∧ ChartSpec.RationalBasis B.basis H := by
  obtain ⟨H, hH, h⟩ := bounded_heights
    (fun p : Fin d × Fin d × Fin d => B.basis.repr ⁅B.basis p.1, B.basis p.2.1⁆ p.2.2)
    (fun ⟨i, j, l⟩ => Basis.rationalBrackets B i j l)
  exact ⟨H, hH, fun i j l => h (i, j, l)⟩

private def cosetEquiv {G : Type*} [Group G] (H K : Subgroup G) (h : H = K) :
    (G ⧸ H) ≃ (G ⧸ K) := by
  subst K
  exact Equiv.refl _

@[simp] private theorem cosetEquiv_mk {G : Type*} [Group G] (H K : Subgroup G)
    (h : H = K) (x : G) :
    cosetEquiv H K h (QuotientGroup.mk x) = QuotientGroup.mk x := by
  subst K
  rfl

open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem budget_dim_mono {d e H c : ℕ} (h : d ≤ e) (hH : 1 ≤ H) :
    heightBudget d H c ≤ heightBudget e H c := by
  unfold heightBudget RationalOpsSpec.iteratedBudget
  have hd : d + 2 ≤ e + 2 := by omega
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right H hd) _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left hd _))

private theorem mul_le_budget_zero {r d H : ℕ} (hr : r ≤ d) :
    r * H ≤ heightBudget d H 0 := by
  change r * H ≤ ((d + 2) * H) ^ 1
  rw [pow_one]
  exact Nat.mul_le_mul_right H (hr.trans (by omega))

private def coordinatesBetween {N : NilpotentLieGroup.{u,v}} {r : ℕ}
    (b a : Module.Basis (Fin r) ℝ N.Algebra) :
    (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
  b.equivFun.symm.trans a.equivFun

private theorem coordinatesBetween_norm {N : NilpotentLieGroup.{u,v}} {r H : ℕ}
    (b a : Module.Basis (Fin r) ℝ N.Algebra)
    (h : ∀ i j, RationalEntryHeightAtMost (a.repr (b i) j) H) :
    ‖(coordinatesBetween b a).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
      (r : ℝ) * H := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have he : coordinatesBetween b a x j = ∑ i, x i * a.repr (b i) j := by
    change a.repr (b.equivFun.symm x) j = _
    conv_lhs => rw [← b.sum_repr (b.equivFun.symm x)]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    congr 1
    funext i
    rw [show b.repr (b.equivFun.symm x) i = x i from
      congrFun (b.equivFun.apply_symm_apply x) i]
  change ‖coordinatesBetween b a x j‖ ≤ _
  rw [he]
  calc
    _ ≤ ∑ i : Fin r, ‖x i * a.repr (b i) j‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin r, ‖x‖ * (H : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨q, hq, hh⟩ := h i j
      rw [norm_mul, ← hq]
      exact mul_le_mul (norm_le_pi_norm x i) ((rational_norm_le_height q).trans hh)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_comm, mul_assoc]

private theorem coordinatesBetween_entry {N : NilpotentLieGroup.{u,v}} {r : ℕ}
    (b a : Module.Basis (Fin r) ℝ N.Algebra) (i j : Fin r) :
    coordinatesBetween b a (Pi.single i 1) j = a.repr (b i) j := by
  change a.repr (b.equivFun.symm (Pi.single i 1)) j = _
  rw [basis_equivFun_symm_single]

private theorem change_height_comp {N : NilpotentLieGroup.{u,v}} {r d H : ℕ}
    (b a c : Module.Basis (Fin r) ℝ N.Algebra) (hr : r ≤ d) (hH : 1 ≤ H)
    (h₁ : ∀ i j, RationalEntryHeightAtMost (a.repr (b i) j) H)
    (h₂ : ∀ i j, RationalEntryHeightAtMost (c.repr (a i) j) H) :
    ∀ i j, RationalEntryHeightAtMost (c.repr (b i) j) (heightBudget d H 1) := by
  intro i j
  have he : c.repr (b i) j = ∑ p, a.repr (b i) p * c.repr (a p) j := by
    conv_lhs => rw [← a.sum_repr (b i)]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [he]
  have hm := GridsInducedCoordinates.inputHeight_le_budget (d := d) (C := 0) hH
  exact entryHeight_mono (RationalOps.iteratedGrowth d H 0 r hH hr).1.2.2.1
    (entryHeight_sum_mul (hH.trans hm) _ _
      (fun p => entryHeight_mono hm (h₁ i p)) (fun p => entryHeight_mono hm (h₂ p j)))

/-- Compare the quotient metrics by the identity homomorphism on the common group. -/
private theorem same_lattice_distance_comparison (r k l : ℕ) :
    ∃ c : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) {X : FilteredNilmanifold N k}
      {Y : FilteredNilmanifold N l} (B : AdaptedIntegralBasis X r) (E : AdaptedIntegralBasis Y r)
      (H Z : ℕ), Y.lattice = X.lattice → N.lowerCentral (r+1) = ⊥ → 1 ≤ H →
      ChartSpec.RationalBasis B.basis H → ChartSpec.RationalBasis E.basis H →
      (∀ i j, RationalEntryHeightAtMost (E.basis.repr (B.basis i) j) Z) →
      (r : ℝ) * Z ≤ H →
      ∀ x y : N.G, E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) ≤
        (heightBudget (r+r) H c : ℝ) * B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  obtain ⟨c, hc⟩ := ChainMetric.lieMapComparison.{u,v} r r k l
  refine ⟨c, ?_⟩
  intro N X Y B E H Z hY hs hH hB hE hA hmetric
  let A := coordinatesBetween B.basis E.basis
  have hlog (g : N.G) : ChartSpec.logCoords E.basis ((MonoidHom.id N.G) g) =
      A.toContinuousLinearEquiv.toContinuousLinearMap (ChartSpec.logCoords B.basis g) := by
    change E.basis.equivFun (N.log g) =
      E.basis.equivFun (B.basis.equivFun.symm (B.basis.equivFun (N.log g)))
    rw [LinearEquiv.symm_apply_apply]
  exact (hc N N r r H X Y B E hs hs hH hB hE (MonoidHom.id N.G) _
    ((coordinatesBetween_norm B.basis E.basis hA).trans hmetric) hlog (by simp [hY])).2

set_option maxHeartbeats 800000 in
private theorem stretchedModelBound (D k l r : ℕ) :
    ∃ c : ℕ, ∀ H : ℕ, 0 < k → 0 < r → r ≤ D → 1 ≤ H →
    ∀ (N : NilpotentLieGroup.{u,v}) (X : FilteredNilmanifold N l)
      (B : AdaptedIntegralBasis X r), ChartSpec.RationalBasis B.basis H →
    ∃ (M : FilteredNilmanifold N (r * filtrationStretch D k r)) (E : AdaptedIntegralBasis M r),
      M.lattice = X.lattice ∧
      (∀ i, M.layer i = characteristicLayer N D k r i) ∧
      (∀ i, (M.layer i).Characteristic) ∧
      ChartSpec.RationalBasis E.basis (heightBudget (r+r) H c) ∧
      GridsSpec.BoundedChange B.basis E.basis (heightBudget (r+r) H c) ∧
      ∀ x y : N.G,
        let dX := B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y)
        let dM := E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y)
        dX ≤ (heightBudget (r+r) H c : ℝ) * dM ∧
        dM ≤ (heightBudget (r+r) H c : ℝ) * dX := by
  let e := filtrationStretch D k r
  let d := r+r
  obtain ⟨ca, hca⟩ := Grids.ambientGrids.{u,v} r l
  obtain ⟨cb, hcb⟩ := Grids.adaptedBasisFromGrids.{u,v} r (r*e)
  obtain ⟨cf, hcf⟩ := same_lattice_distance_comparison.{u,v} r l (r*e)
  obtain ⟨cg, hcg⟩ := same_lattice_distance_comparison.{u,v} r (r*e) l
  -- Allow for the ambient grids, inverse change, transport, reduction, and metric comparison.
  let c₀ := max r ca
  let c₁ := c₀ + 2
  let c₂ := c₁ + 12
  let c₃ := c₂ + cb + 1
  let c₄ := c₃ + 2
  let c₅ := c₄ + 1
  let c₆ := c₅ + max cf cg + 1
  refine ⟨c₆, ?_⟩
  intro H hk hr hrD hH N X B hB
  have hbud {i : ℕ} : H ≤ heightBudget d H i :=
    GridsInducedCoordinates.inputHeight_le_budget hH
  have hp {i : ℕ} : 1 ≤ heightBudget d H i := hH.trans hbud
  have hcmono {i j : ℕ} (h : i ≤ j) : heightBudget d H i ≤ heightBudget d H j :=
    budget_mono_depth hH h
  have hstep (i j : ℕ) :
      heightBudget d (heightBudget d H i) j ≤ heightBudget d H (i+j+1) :=
    GridsInducedCoordinates.iteratedBudget_comp hH
  have hrd : r ≤ d := by dsimp [d]; omega
  have hd : Module.finrank ℝ N.Algebra = r := by
    rw [Module.finrank_eq_card_basis B.basis, Fintype.card_fin]
  have hbot := series_eq_bot_of_finrank N r hd
  have hs : N.lowerCentral (r+1) = ⊥ := by simpa [NilpotentLieGroup.lowerCentral] using hbot
  have he : 0 < e := hk.trans_le (initial_le_stretch hrD)
  obtain ⟨F, hF⟩ := Bch.exponentiateFiltration N (r*e) (stretchedLieFiltration N r e he hbot)
  obtain ⟨a, ha, hat, hac⟩ := series_reference_basis B hH hB hbot
  have hflag : GridsSpec.IsAdaptedFlag F a := by
    refine ⟨hac, fun n => ?_⟩
    obtain ⟨j,hj,h⟩ := hat ((n ⌈/⌉ e)-1)
    exact ⟨j,hj,(hF n).2.trans (congrArg (fun S : Submodule ℝ N.Algebra => (S : Set N.Algebra)) h)⟩
  obtain ⟨inner, outer, hi, ho, hgrid, _⟩ := hca N r H X B hs hH hB
  let T := heightBudget d H c₀
  let U := heightBudget d H c₁
  let V := heightBudget d H c₂
  let W := heightBudget d H c₃
  let Z := heightBudget d H c₄
  let L := heightBudget d H c₅
  have haT (i j : Fin r) : RationalEntryHeightAtMost (B.basis.repr (a i) j) T :=
    entryHeight_mono ((budget_dim_mono hrd hH).trans (hcmono (le_max_left _ _))) (ha i j)
  have hTU : T ≤ U := hcmono (by dsimp [c₁]; omega)
  have hUV : U ≤ V := hcmono (by dsimp [c₂]; omega)
  have hVW : V ≤ W := hcmono (by dsimp [c₃]; omega)
  have hWZ : W ≤ Z := hcmono (by dsimp [c₄]; omega)
  have hZL : Z ≤ L := hcmono (by dsimp [c₅]; omega)
  have hLF : L ≤ heightBudget d H c₆ := hcmono (by dsimp [c₆]; omega)
  have haU (i j : Fin r) : RationalEntryHeightAtMost (B.basis.repr (a i) j) U :=
    entryHeight_mono hTU (haT i j)
  have hbU (i j : Fin r) : RationalEntryHeightAtMost (a.repr (B.basis i) j) U := by
    have hb := GridsInducedCoordinates.boundedInverseBasis B.basis a (M := heightBudget d T 0)
      (hp.trans (GridsInducedCoordinates.inputHeight_le_budget (hM := hp)))
      (fun i j => entryHeight_mono (GridsInducedCoordinates.inputHeight_le_budget (hM := hp)) (haT i j)) i j
    exact entryHeight_mono ((RationalOps.iteratedGrowth d T 0 r hp hrd).1.2.2.2.2.1.trans
      (hstep c₀ 1)) hb
  let P := coordinatesBetween a B.basis
  let J := coordinatesBetween B.basis a
  have hJP : Function.LeftInverse J P := by
    intro x
    change a.equivFun (B.basis.equivFun.symm (B.basis.equivFun (a.equivFun.symm x))) = x
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  have hg (x : Fin r → ℝ) : (MonoidHom.id N.G) (GridsInducedCoordinatesSpec.expCoords a x) =
      GridsInducedCoordinatesSpec.expCoords B.basis (P x) := by
    change N.exp (a.equivFun.symm x) = N.exp (B.basis.equivFun.symm (P x))
    change N.exp (a.equivFun.symm x) =
      N.exp (B.basis.equivFun.symm (B.basis.equivFun (a.equivFun.symm x)))
    rw [LinearEquiv.symm_apply_apply]
  have hgridU : heightBudget r H ca ≤ U :=
    (budget_dim_mono hrd hH).trans ((hcmono (le_max_right _ _)).trans hTU)
  obtain ⟨q,o,hq,ho',hgo⟩ := GridsInducedCoordinates.logarithmicGrids_comap
    B.basis a X.lattice (MonoidHom.id N.G) P.toLinearMap J.toLinearMap hJP
    hp le_rfl (hi.trans hgridU) (ho.trans hgridU) (fun i j => by
      simpa only [P, LinearEquiv.coe_coe, coordinatesBetween_entry] using haU j i)
    (fun i j => by simpa only [J, LinearEquiv.coe_coe, coordinatesBetween_entry] using hbU j i) hg hgrid
  have hgridV : heightBudget r U 1 ≤ V :=
    (budget_dim_mono hrd hp).trans ((hstep c₁ 1).trans (hcmono (by dsimp [c₂]; omega)))
  have hratV : ChartSpec.RationalBasis a V := by
    have ht := Chart.transport N N r r U B.basis a LinearMap.id LinearMap.id hp
      (fun i j p => entryHeight_mono hbud (hB i j p)) haU hbU (fun _ _ => rfl)
    exact fun i j p => entryHeight_mono ((budget_dim_mono hrd hp).trans (hstep c₁ 11)) (ht i j p)
  obtain ⟨M,E,hM,hMF,_,hchange,hE⟩ := hcb N r V F X.lattice a hs hp hratV hflag
    q o (hq.trans hgridV) (ho'.trans hgridV) (by simpa using hgo)
  have hW : heightBudget r V cb ≤ W := (budget_dim_mono hrd hp).trans (hstep c₂ cb)
  have hchange' : GridsSpec.BoundedChange B.basis E.basis Z :=
    ⟨fun i j => entryHeight_mono (hstep c₃ 1)
      (change_height_comp E.basis a B.basis hrd hp
        (fun i j => entryHeight_mono hW (hchange.1 i j))
        (fun i j => entryHeight_mono (hUV.trans hVW) (haU i j)) i j),
    fun i j => entryHeight_mono (hstep c₃ 1)
      (change_height_comp B.basis a E.basis hrd hp
        (fun i j => entryHeight_mono (hUV.trans hVW) (hbU i j))
        (fun i j => entryHeight_mono hW (hchange.2 i j)) i j)⟩
  have hchar (i : ℕ) : M.layer i = characteristicLayer N D k r i := by
    rw [hMF]
    apply SetLike.coe_injective
    exact (hF i).1.trans (exp_series N ((i ⌈/⌉ e)-1)).symm
  have hmetric : (r : ℝ) * Z ≤ L := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr ((mul_le_budget_zero hrd).trans (hstep c₄ 0))
  have hfinal {c : ℕ} (hc : c ≤ max cf cg) :
      (heightBudget d L c : ℝ) ≤ heightBudget d H c₆ :=
    Nat.cast_le.mpr ((hstep c₅ c).trans (hcmono (by dsimp [c₆]; omega)))
  have hBL : ChartSpec.RationalBasis B.basis L := fun i j p => entryHeight_mono hbud (hB i j p)
  have hEL : ChartSpec.RationalBasis E.basis L := fun i j p =>
    entryHeight_mono (hW.trans (hWZ.trans hZL)) (hE i j p)
  refine ⟨M, E, hM, hchar, ?_,
    fun i j p => entryHeight_mono hLF (hEL i j p),
    ⟨fun i j => entryHeight_mono (hZL.trans hLF) (hchange'.1 i j),
     fun i j => entryHeight_mono (hZL.trans hLF) (hchange'.2 i j)⟩,
    ?_⟩
  · intro i
    rw [hchar]
    unfold characteristicLayer
    infer_instance
  · intro x y
    have hdf := hcf N B E L Z hM hs hp hBL hEL hchange'.2 hmetric x y
    have hdg := hcg N E B L Z hM.symm hs hp hEL hBL hchange'.1 hmetric x y
    exact ⟨hdg.trans (mul_le_mul_of_nonneg_right (hfinal (le_max_right _ _))
      (quotientDistance_nonneg E _ _)),
      hdf.trans (mul_le_mul_of_nonneg_right (hfinal (le_max_left _ _))
      (quotientDistance_nonneg B _ _))⟩

theorem quantitativeFiltration : quantitativeFiltrationStatement.{u,v} := by
  classical
  intro D k l
  choose c hc using stretchedModelBound.{u,v} D k l
  choose A hA using fun r => Grids.budget.2.1 (r+r) (c r)
  let C := (Finset.range (D+1)).sup fun r => 2 * A r
  refine ⟨C, ?_⟩
  intro r hk hr hrD Q hQ N X B hB
  let H := ⌈Q⌉₊
  have hH : 1 ≤ H := Nat.one_le_ceil_iff.mpr (by linarith)
  have hBH : ChartSpec.RationalBasis B.basis H := fun i j a => by
    obtain ⟨q, hq, h⟩ := hB i j a
    exact ⟨q,hq,h.trans (Nat.le_ceil _)⟩
  obtain ⟨M,E,hM,hchar,hch,hE,hchange,hdist⟩ := hc r H hk hr hrD hH N X B hBH
  have hh : (2 : ℝ) * H ≤ (2 * Q)^2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ Q by linarith)
    change ((H : ℝ)) < Q + 1 at h
    nlinarith [mul_nonneg (show 0 ≤ Q - 1 by linarith) (show 0 ≤ Q by linarith)]
  have hAC : 2 * A r ≤ C := Finset.le_sup (f := fun r => 2 * A r)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hrD))
  have hb : (heightBudget (r+r) H (c r) : ℝ) ≤ (2 * Q)^C := by
    calc
      _ ≤ (2 * (H : ℝ)) ^ A r := by exact_mod_cast hA r H hH
      _ ≤ ((2 * Q)^2) ^ A r := pow_le_pow_left₀ (by positivity) hh _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) hAC
  have weaken {x : ℝ} (h : RationalEntryHeightAtMost x (heightBudget (r+r) H (c r))) :
      RationalEntryHeightAtMost x ((2 * Q)^C) := by
    obtain ⟨q,hq,h⟩ := h
    exact ⟨q,hq,h.trans hb⟩
  refine ⟨M,E,hM,hchar,hch,fun i j p => weaken (hE i j p),
    fun i j => ⟨weaken (hchange.1 i j), weaken (hchange.2 i j)⟩, fun x y => ?_⟩
  exact ⟨(hdist x y).1.trans (mul_le_mul_of_nonneg_right hb (quotientDistance_nonneg E _ _)),
    (hdist x y).2.trans (mul_le_mul_of_nonneg_right hb (quotientDistance_nonneg B _ _))⟩

theorem filtration : filtrationStatement.{u,v} := by
  intro D k r hk hr hrD N l X ⟨B⟩
  obtain ⟨H, hH, hB⟩ := basis_height B
  obtain ⟨C, hC⟩ := quantitativeFiltration.{u,v} D k l
  obtain ⟨M, E, hlat, hchar, hch, _, _, _⟩ :=
    hC r hk hr hrD H (by exact_mod_cast hH) N X B hB
  exact ⟨M, hlat, hchar, hch, ⟨E⟩⟩

theorem initialTests : initialTestsStatement.{u,v} := by
  intro D k r hk hr hrD N X B F hF hunit
  obtain ⟨H, hH, hB⟩ := basis_height B
  obtain ⟨C, hC⟩ := quantitativeFiltration.{u,v} D k k
  let P : ℝ := (2 * (H : ℝ)) ^ C
  obtain ⟨M, E, hlat, hchar, _, hE, _, hdist⟩ :=
    hC r hk hr hrD H (by exact_mod_cast hH) N X B hB
  let F' := F ∘ cosetEquiv M.lattice X.lattice hlat
  have hvalues (x : N.G) : F' (QuotientGroup.mk x) = F (QuotientGroup.mk x) :=
    congrArg F (cosetEquiv_mk M.lattice X.lattice hlat x)
  have hLip : E.LipschitzObservable F' := by
    obtain ⟨L, hL, h⟩ := hF
    refine ⟨L * P, mul_nonneg hL (by dsimp [P]; positivity), ?_⟩
    intro x y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hvalues, hvalues, mul_assoc]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left (hdist x y).1 hL)
  let Q := max 2 (max P (E.lipschitzNorm F'))
  refine ⟨Q, le_max_left _ _, fun g => ?_⟩
  rw [IsTerminalNilsequence, ite_eq_right hr.ne']
  refine ⟨hrD, N, M, E, g.eval, F', hchar, ?_, ?_, hLip, ?_, fun x => hunit _, ?_⟩
  · intro i j a
    obtain ⟨q, hq, hh⟩ := hE i j a
    exact ⟨q, hq, hh.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · exact accommodation.{u,v} D k r hk hr hrD N M hchar k (initial_le_stretch hrD)
      g.coefficient
  · exact (le_max_right P _).trans (le_max_right 2 _)
  · intro n
    exact (hvalues _).symm

private theorem observable_lipschitz_bound {N : NilpotentLieGroup.{u,v}} {l r : ℕ}
    {X : FilteredNilmanifold N l} (B : AdaptedIntegralBasis X r)
    (F : X.Quotient → ℂ) {Q : ℝ} (hLip : B.LipschitzObservable F)
    (hnorm : B.lipschitzNorm F ≤ Q) (hunit : ∀ x, ‖F x‖ ≤ 1) :
    ∀ x y, ‖F x - F y‖ ≤ Q * B.quotientDistance x y := by
  intro x y
  obtain ⟨c, hc, h⟩ := hLip
  let S := {C : ℝ | 0 ≤ C ∧ ∀ z w, ‖F z - F w‖ ≤ C * B.quotientDistance z w}
  have hSne : S.Nonempty := ⟨c, hc, h⟩
  have hsup : 0 ≤ ⨆ z, ‖F z‖ :=
    (norm_nonneg (F x)).trans (le_ciSup (f := fun z => ‖F z‖)
      ⟨1, fun _ ⟨z, hz⟩ => hz ▸ hunit z⟩ x)
  have hinf : sInf S ≤ Q := by
    change (⨆ z, ‖F z‖) + sInf S ≤ Q at hnorm
    linarith
  rcases (quotientDistance_nonneg B x y).eq_or_lt with heq | hd
  · simpa [← heq] using h x y
  · apply (div_le_iff₀ hd).mp
    exact (le_csInf hSne (fun C hC => (div_le_iff₀ hd).mpr (hC.2 x y))).trans hinf

theorem reducedTests : reducedTestsStatement.{u,v} := by
  classical
  intro D k
  choose exponent hexponent using quantitativeFiltration.{u,v} D k
  let C := (Finset.range (D + 1)).sup (fun r => exponent (r * filtrationStretch D k r))
  refine ⟨C + 1, ?_⟩
  intro r r' hk hr' hlt hr Q hQ N X B F hheight hLip hnorm hunit
  let l := r * filtrationStretch D k r
  have hr'D : r' ≤ D := hlt.le.trans hr
  obtain ⟨M, E, hlat, hchar, _, hE, _, hdist⟩ :=
    hexponent l r' hk hr' hr'D Q hQ N X B hheight
  have hC : exponent l ≤ C := Finset.le_sup (f := fun r => exponent (r * filtrationStretch D k r)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  have hbase : 1 ≤ 2 * Q := by linarith
  have hpow : (2 * Q) ^ exponent l ≤ (2 * Q) ^ C := pow_le_pow_right₀ hbase hC
  have hpow' : (2 * Q) ^ C ≤ (2 * Q) ^ (C + 1) := pow_le_pow_right₀ hbase (by omega)
  have hheight' : E.structureConstantsHeightAtMost ((2 * Q) ^ (C + 1)) := by
    intro i j a
    obtain ⟨q, hq, hb⟩ := hE i j a
    exact ⟨q, hq, hb.trans (hpow.trans hpow')⟩
  let F' := F ∘ cosetEquiv M.lattice X.lattice hlat
  have hvalues (x : N.G) : F' (QuotientGroup.mk x) = F (QuotientGroup.mk x) :=
    congrArg F (cosetEquiv_mk M.lattice X.lattice hlat x)
  have hu (x : M.Quotient) : ‖F' x‖ ≤ 1 := hunit _
  let K := Q * (2 * Q) ^ C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbound (x y : M.Quotient) : ‖F' x - F' y‖ ≤ K * E.quotientDistance x y := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hvalues, hvalues]
    calc
      _ ≤ Q * B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) :=
        observable_lipschitz_bound B F hLip hnorm hunit _ _
      _ ≤ _ := by
        change _ ≤ (Q * (2 * Q) ^ C) * _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact (hdist x y).1.trans
          (mul_le_mul_of_nonneg_right hpow (quotientDistance_nonneg E _ _))
  have hF' : E.LipschitzObservable F' := ⟨K, hK, hbound⟩
  have hnorm' : E.lipschitzNorm F' ≤ (2 * Q) ^ (C + 1) := by
    let S := {c : ℝ | 0 ≤ c ∧ ∀ x y, ‖F' x - F' y‖ ≤ c * E.quotientDistance x y}
    have hb : BddBelow S := ⟨0, fun x hx => hx.1⟩
    have hS : sInf S ≤ K := csInf_le hb ⟨hK, hbound⟩
    exact (add_le_add (ciSup_le hu) hS).trans (show 1 + K ≤ _ from by
      rw [pow_succ]
      have hp : 1 ≤ (2 * Q) ^ C := one_le_pow₀ hbase
      dsimp [K]
      nlinarith [mul_le_mul hp hQ (by norm_num) (by positivity : 0 ≤ (2 * Q) ^ C)])
  refine ⟨M, E, F', hlat, hchar, hheight', hF', hnorm', hu, hvalues, ?_⟩
  intro c g
  have hle := (fullLayers D k r' hk hr' hr'D).2 r (hr'.trans hlt) hlt hr
  have hp : M.IsAdapted g := accommodation.{u,v} D k r' hk hr' hr'D N M hchar l hle c
  refine ⟨hp, ?_⟩
  rw [IsTerminalNilsequence, ite_eq_right hr'.ne']
  exact ⟨hr'D, N, M, E, g, F', hchar, hheight', hp, hF', hnorm', hu, fun n => (hvalues _).symm⟩

private theorem observable_comp {k r : ℕ} {A B : Model.{u,v} k r}
    (E : Identification A B) {Q : ℝ} {F : B.space.Quotient → ℂ}
    (hF : Observable B Q F) : Observable A Q (F ∘ E.quotient) := by
  refine ⟨fun x => hF.1 _, ?_, ?_⟩
  · obtain ⟨C, hC, h⟩ := hF.2.1
    exact ⟨C, hC, fun x y => by
      simpa only [Function.comp_apply, E.quotient_dist] using h (E.quotient x) (E.quotient y)⟩
  · have sets :
        {C : ℝ | 0 ≤ C ∧ ∀ x y,
          ‖(F ∘ E.quotient) x - (F ∘ E.quotient) y‖ ≤ C * A.basis.quotientDistance x y} =
        {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * B.basis.quotientDistance x y} := by
      ext C
      constructor
      · rintro ⟨hC, h⟩
        refine ⟨hC, ?_⟩
        intro x y
        obtain ⟨x, rfl⟩ := E.quotient.surjective x
        obtain ⟨y, rfl⟩ := E.quotient.surjective y
        simpa only [Function.comp_apply, E.quotient_dist] using h x y
      · rintro ⟨hC, h⟩
        exact ⟨hC, fun x y => by
          simpa only [Function.comp_apply, E.quotient_dist] using h (E.quotient x) (E.quotient y)⟩
    have hs : (⨆ x, ‖(F ∘ E.quotient) x‖) = ⨆ y, ‖F y‖ :=
      E.quotient.iSup_comp (g := fun y => ‖F y‖)
    unfold AdaptedIntegralBasis.lipschitzNorm
    rw [hs, sets]
    exact hF.2.2

private theorem realizes_of_identification {D k r : ℕ}
    {A B : Model.{u,v} (r * filtrationStretch D k r) r}
    (E : Identification A B) {Q : ℝ} {f : IntegerSequence}
    (hA : A.basis.structureConstantsHeightAtMost Q)
    (hB : Realizes Q (.positive r B) f) : Realizes Q (.positive r A) f := by
  obtain ⟨hr, hrD, hchar, _, p, F, hF, hseq⟩ := hB
  refine ⟨hr, hrD, ?_, hA, E.polynomial.symm p, F ∘ E.quotient, observable_comp E hF, ?_⟩
  · intro i
    have hmap : (characteristicLayer A.group D k r i).map E.group.toMonoidHom =
        characteristicLayer B.group D k r i := by
      unfold characteristicLayer
      rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top,
        MonoidHom.range_eq_top.mpr E.group.surjective]
    have hl := E.layers i
    rw [hchar, ← hmap] at hl
    exact Subgroup.map_injective E.group.injective hl
  · rw [hseq, ← E.nilsequence, E.polynomial.apply_symm_apply]

private def modelOfEntry {D k : ℕ} (r : ℕ)
    (P : Σ e, Model.{u,v} (r * filtrationStretch D k r) e) :
    TestModel.{u,v} D k :=
  if he : P.1 = r then
    let A : Model.{u,v} (r * filtrationStretch D k r) r := Eq.rec (motive := fun e _ => Model (r * filtrationStretch D k r) e) P.2 he
    .positive r A
  else .point

private theorem complexity_transport {l r H : ℕ} (P : Σ d, Model.{u,v} l d)
    (h : P.1 = r) (hP : P.2.HasComplexity H) :
    let A : Model.{u,v} l r := h ▸ P.2
    A.HasComplexity H := by
  rcases P with ⟨d, P⟩
  change d = r at h
  subst r
  exact hP

private theorem modelChoices (D k : ℕ) : ∃ C : ℕ, ∀ Q : ℝ, 2 ≤ Q →
    ∃ (n : ℕ) (L : Fin n → TestModel.{u,v} D k),
      (n : ℝ) ≤ (2 * Q) ^ C ∧
      ∀ (r : ℕ) (f : IntegerSequence), IsTerminalNilsequence.{u,v} D k r Q f →
        ∃ i, Realizes Q (L i) f := by
  classical
  choose C hC using fun r : Fin (D + 1) =>
    FiniteModels.modelCountFixedDimension.{u,v} (r.val * filtrationStretch D k r) r
  refine ⟨Finset.univ.sup C + (D + 1) + 1, ?_⟩
  intro Q hQ
  choose n L hrep hn using fun r => hC r Q hQ
  let Code := Option (Σ r : Fin (D + 1), Fin (n r))
  let e : Code ≃ Fin (Fintype.card Code) := Fintype.equivFin Code
  let decode : Code → TestModel.{u,v} D k
    | none => .point
    | some ⟨r, j⟩ => modelOfEntry r.val (L r j)
  refine ⟨Fintype.card Code, decode ∘ e.symm, ?_, ?_⟩
  · have hbase : 1 ≤ 2 * Q := by linarith
    have hterm : ∀ r, (n r : ℝ) ≤ (2 * Q) ^ (Finset.univ.sup C) :=
      fun r => (hn r).trans (pow_le_pow_right₀ hbase (Finset.le_sup (Finset.mem_univ r)))
    have hprod : (D + 1 : ℝ) * (2 * Q) ^ (Finset.univ.sup C) ≤
        (2 * Q) ^ (Finset.univ.sup C + (D + 1)) := by
      rw [pow_add, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hnat : (D + 1 : ℝ) ≤ (2 : ℝ) ^ (D + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := D + 1)).le
      exact hnat.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    have hs : (∑ r, (n r : ℝ)) ≤ (2 * Q) ^ (Finset.univ.sup C + (D + 1)) := by
      calc
        _ ≤ ∑ _r : Fin (D + 1), (2 * Q) ^ (Finset.univ.sup C) :=
          Finset.sum_le_sum fun r _ => hterm r
        _ = _ := by simp
        _ ≤ _ := hprod
    have hb : 1 ≤ (2 * Q) ^ (Finset.univ.sup C + (D + 1)) := one_le_pow₀ hbase
    change ((Fintype.card (Option (Σ r : Fin (D + 1), Fin (n r))) : ℕ) : ℝ) ≤ _
    rw [Fintype.card_option, Fintype.card_sigma, Nat.cast_add, Nat.cast_sum, pow_succ]
    simp only [Fintype.card_fin, Nat.cast_one]
    nlinarith
  · intro r f hf
    by_cases hr : r = 0
    · refine ⟨e none, ?_⟩
      simpa [Function.comp_apply, decode, Realizes, IsTerminalNilsequence, hr] using hf
    · simp only [IsTerminalNilsequence, ite_eq_right hr] at hf
      obtain ⟨hrD, N, M, B, g, F, hchar, hheight, ⟨p, hp⟩, hLip, hnorm, hunit, hf⟩ := hf
      let r₀ : Fin (D + 1) := ⟨r, by omega⟩
      let A : Model.{u,v} (r * filtrationStretch D k r) r := ⟨N, M, B⟩
      have hQ₀ : 0 ≤ Q := by linarith
      have hAc : A.HasComplexity ⌊Q⌋₊ := (FiniteModels.complexityFloor A hQ₀).2 hheight
      obtain ⟨j, hj, hsame⟩ := (hrep r₀).2 r (by rfl) A hAc
      let A' : Model.{u,v} (r₀.val * filtrationStretch D k r₀) r := hj ▸ (L r₀ j).2
      have hAc' : A'.HasComplexity ⌊Q⌋₊ :=
        complexity_transport (L r₀ j) hj ((hrep r₀).1 j).2
      have hsame' : SameData A' A := by
        exact hsame
      obtain ⟨E⟩ := FiniteModels.identification A' A hsame'
      refine ⟨e (some ⟨r₀, j⟩), ?_⟩
      change Realizes Q (decode (e.symm (e _))) f
      rw [e.symm_apply_apply]
      change Realizes Q (modelOfEntry r (L r₀ j)) f
      rw [modelOfEntry, dite_eq_left hj]
      refine realizes_of_identification E ((FiniteModels.complexityFloor A' hQ₀).1 hAc')
        ⟨Nat.pos_of_ne_zero hr, hrD, hchar, hheight, p, F, ⟨hunit, hLip, hnorm⟩, ?_⟩
      funext z
      exact (hf z).trans (congrArg (fun x : N.G => F (QuotientGroup.mk x))
        (congrFun hp (z : ℝ)).symm)

theorem commonChoices : commonChoicesStatement.{u,v} := by
  intro D k
  obtain ⟨C, hC⟩ := modelChoices.{u,v} D k
  refine ⟨C + 1, ?_⟩
  intro Q hQ
  obtain ⟨n, L, hcount, hL⟩ := hC Q hQ
  let e := finProdFinEquiv (m := n) (n := ⌊Q⌋₊)
  let choices := fun j =>
    (L (e.symm j).1, (e.symm j).2.val + 1)
  refine ⟨n * ⌊Q⌋₊, choices, ?_, ?_⟩
  · rw [Nat.cast_mul, pow_succ]
    apply mul_le_mul hcount _ (Nat.cast_nonneg _) (by positivity)
    have hfloor : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le (by linarith)
    linarith
  · intro I A r hA
    obtain ⟨_, b, v, f, hb, ⟨hv, q, hq, hqQ, hperiod⟩, hf, heval⟩ := hA
    obtain ⟨i, hi⟩ := hL r f hf
    have hn : q ≤ ⌊Q⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ Q)).2 hqQ
    let q' : Fin ⌊Q⌋₊ := ⟨q - 1, by omega⟩
    have he : q'.val + 1 = q := by dsimp [q']; omega
    refine ⟨e (i, q'), b, v, f, hb, hv, ?_⟩
    dsimp only [choices]
    rw [e.symm_apply_apply]
    exact ⟨by simpa [he] using hq, by simpa [he] using hqQ,
      by simpa [he] using hperiod, hi, heval⟩

theorem commonBiasedSublist : commonBiasedSublistStatement.{u,v} := by
  classical
  intro D k
  obtain ⟨C, hC⟩ := commonChoices.{u,v} D k
  refine ⟨C, ?_⟩
  intro Y h Q lo hi lengthLo lengthHi h' W ρ m I A hQ hlist
  obtain ⟨hh, hY, hQ₀, _, _, _, _, _, hsize, _, htests⟩ := hlist
  obtain ⟨s, choices, hcount, hcover⟩ := hC Q hQ
  have hex i := hcover (I i) (A i) _ (htests i).2.2.2.1.choose_spec
  choose index b v f hb hv hq hqQ hperiod hf heval using hex
  let target : ℝ := (Y / h) / (Q * (2 * Q) ^ C)
  have hpos : 0 < target := by dsimp [target]; positivity
  have hm : 0 < (m : ℝ) := (div_pos (div_pos hY hh) hQ₀).trans_le hsize
  have : Nonempty (Fin s) := ⟨index ⟨0, by exact_mod_cast hm⟩⟩
  have hsum : Fintype.card (Fin s) • target ≤ ∑ _i : Fin m, (1 : ℝ) := by
    simp only [Fintype.card_fin, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_one]
    calc
      _ ≤ (2 * Q) ^ C * target := mul_le_mul_of_nonneg_right hcount hpos.le
      _ = (Y / h) / Q := by
        have hp : (2 * Q) ^ C ≠ 0 := by positivity
        dsimp [target]
        field_simp
      _ ≤ _ := hsize
  obtain ⟨j, hj⟩ := Fintype.exists_le_sum_fiber_of_nsmul_le_sum
    (f := index) (w := fun _ => (1 : ℝ)) hsum
  let J := Finset.univ.filter fun i => index i = j
  have hj' : target ≤ (J.card : ℝ) := by simpa [J, nsmul_eq_mul] using hj
  have hJ : 0 < J.card := by exact_mod_cast hpos.trans_le hj'
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hJ
  have hi₀' : index i₀ = j := (Finset.mem_filter.mp hi₀).2
  refine ⟨J, (choices j).1, (choices j).2, hj', hi₀' ▸ hq i₀, hi₀' ▸ hqQ i₀, ?_⟩
  intro i hi
  have hi' : index i = j := (Finset.mem_filter.mp hi).2
  exact ⟨(htests i).2.2.2.2, b i, v i, f i, hb i, hv i, hi' ▸ hperiod i,
    hi' ▸ hf i, heval i⟩

theorem spectralLoss : spectralLossStatement := by
  intro C c hc
  have ht : Tendsto SpScaleSpec.tStar atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [ht.eventually_ge_atTop ((2 * C + 1 : ℕ) : ℝ)] with X hX
  let t := SpScaleSpec.tStar X
  let Q := Real.exp (t ^ c)
  change 2 ≤ Q ∧ Q * (2 * Q) ^ C ≤ Real.exp (t ^ (c + 1))
  have ht1 : 1 ≤ t := le_trans (by exact_mod_cast (show 1 ≤ 2 * C + 1 by omega)) hX
  have hq : 2 ≤ Q := Real.exp_one_gt_two.le.trans
    (Real.exp_le_exp.mpr (Real.one_le_rpow ht1 hc.le))
  refine ⟨hq, ?_⟩
  calc
    Q * (2 * Q) ^ C ≤ Q * (Q ^ 2) ^ C := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    _ = Q ^ (2 * C + 1) := by rw [← pow_mul Q 2 C, pow_succ Q (2 * C), mul_comm]
    _ = Real.exp ((2 * C + 1 : ℕ) * t ^ c) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (t ^ (c + 1)) := by
      rw [Real.exp_le_exp, Real.rpow_add (by linarith), Real.rpow_one, mul_comm (t ^ c)]
      exact mul_le_mul_of_nonneg_right hX (by positivity)

end

end LocalUniformity.SpTests
