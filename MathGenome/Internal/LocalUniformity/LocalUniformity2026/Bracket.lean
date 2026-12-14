import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bracket
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.Bracket

open InvPolySpec BracketSpec

universe u v

noncomputable section

private abbrev centralSeries (N : NilpotentLieGroup.{u,v}) :=
  LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra

private theorem bracket_series {N : NilpotentLieGroup.{u,v}} {n : ℕ}
    {x y : N.Algebra} (hy : y ∈ centralSeries N n) :
    ⁅x, y⁆ ∈ centralSeries N (n + 1) := by
  rw [centralSeries, LieModule.lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy

private theorem series_span_brackets (N : NilpotentLieGroup.{u,v}) (n : ℕ)
    {S T : Set N.Algebra} (hS : Submodule.span ℝ S = ⊤)
    (hT : Submodule.span ℝ T = (centralSeries N n).toSubmodule) :
    (centralSeries N (n + 1)).toSubmodule =
      Submodule.span ℝ {z | ∃ x ∈ S, ∃ y ∈ T, z = ⁅y, x⁆} := by
  let W : Submodule ℝ N.Algebra := Submodule.span ℝ {z | ∃ x ∈ S, ∃ y ∈ T, z = ⁅y, x⁆}
  apply le_antisymm
  · change (LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra (n + 1)).toSubmodule ≤ W
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro z ⟨x, -, y, hy, rfl⟩
    change ⁅x, y⁆ ∈ W
    have hx : x ∈ Submodule.span ℝ S := hS.symm ▸ Submodule.mem_top
    have hy' : y ∈ Submodule.span ℝ T := hT.symm ▸ hy
    clear hy
    revert y
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro y hy'
      induction hy' using Submodule.span_induction with
      | mem y hy => rw [← lie_skew x y]
                    exact W.neg_mem (Submodule.subset_span ⟨x, hx, y, hy, rfl⟩)
      | zero => rw [lie_zero]; exact W.zero_mem
      | add _ _ _ _ ih₁ ih₂ => simpa only [lie_add] using W.add_mem ih₁ ih₂
      | smul a _ _ ih => simpa only [lie_smul] using W.smul_mem a ih
    | zero => intro y _; rw [zero_lie]; exact W.zero_mem
    | add _ _ _ _ ih₁ ih₂ =>
      intro y hy'
      simpa only [add_lie] using W.add_mem (ih₁ y hy') (ih₂ y hy')
    | smul a _ _ ih =>
      intro y hy'
      simpa only [smul_lie] using W.smul_mem a (ih y hy')
  · apply Submodule.span_le.mpr
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [← lie_skew y x]
    exact neg_mem (bracket_series (N := N) (show y ∈ (centralSeries N n).toSubmodule from
      hT ▸ Submodule.subset_span hy))

private theorem nested_succ (N : NilpotentLieGroup.{u,v}) (n : ℕ)
    (X : Fin (n + 2) → N.Algebra) :
    (leftNestedBracket N (n + 2) X : N.Algebra) =
      ⁅(leftNestedBracket N (n + 1) (fun i => X i.castSucc) : N.Algebra), X (Fin.last _)⁆ := rfl

theorem oneEntry : oneEntryStatement.{u,v} := by
  intro N X
  rfl

theorem span : spanStatement.{u,v} := by
  intro N s hs
  cases s with
  | zero => omega
  | succ n =>
    change Submodule.span ℝ _ = (centralSeries N n).toSubmodule
    clear hs
    induction n with
    | zero =>
      rw [centralSeries, LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule]
      suffices Set.range (fun X : Fin 1 → N.Algebra => (leftNestedBracket N 1 X : N.Algebra)) =
          Set.univ by rw [this, Submodule.span_univ]
      exact Set.eq_univ_of_forall fun x => ⟨fun _ => x, rfl⟩
    | succ n ih =>
      rw [series_span_brackets N n (S := Set.univ) Submodule.span_univ ih]
      congr 1
      ext z
      constructor
      · rintro ⟨X, rfl⟩
        exact ⟨X (Fin.last _), Set.mem_univ _, _, ⟨_, rfl⟩, nested_succ N n X⟩
      · rintro ⟨x, -, y, ⟨Y, rfl⟩, rfl⟩
        exact ⟨Fin.snoc Y x, by simp only [nested_succ, Fin.snoc_castSucc, Fin.snoc_last]⟩

private theorem bracket_series_one {N : NilpotentLieGroup.{u,v}} {n : ℕ}
    {x y : N.Algebra} (hx : x ∈ centralSeries N 1) (hy : y ∈ centralSeries N n) :
    ⁅x, y⁆ ∈ centralSeries N (n + 2) := by
  have hspan := series_span_brackets N 0 (S := Set.univ) (T := Set.univ)
    Submodule.span_univ (by simp [centralSeries])
  have hx' : x ∈ Submodule.span ℝ {z | ∃ a ∈ (Set.univ : Set N.Algebra),
      ∃ b ∈ (Set.univ : Set N.Algebra), z = ⁅b, a⁆} := hspan ▸ hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, -, b, -, rfl⟩ := hz
    rw [lie_lie]
    exact sub_mem (bracket_series (bracket_series hy)) (bracket_series (bracket_series hy))
  | zero => simp
  | add x z _ _ h₁ h₂ => rw [add_lie]; exact add_mem h₁ h₂
  | smul a x _ h => rw [smul_lie]; exact (centralSeries N _).smul_mem a h

private theorem nested_sub_mem (N : NilpotentLieGroup.{u,v}) (n : ℕ)
    (X Y : Fin (n + 1) → N.Algebra)
    (h : ∀ i, X i - Y i ∈ centralSeries N 1) :
    (leftNestedBracket N (n + 1) X : N.Algebra) -
      (leftNestedBracket N (n + 1) Y : N.Algebra) ∈ centralSeries N (n + 1) := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    simp only [nested_succ]
    let x := (leftNestedBracket N (n + 1) (fun i => X i.castSucc) : N.Algebra)
    let y := (leftNestedBracket N (n + 1) (fun i => Y i.castSucc) : N.Algebra)
    let a := X (Fin.last (n + 1))
    let b := Y (Fin.last (n + 1))
    have hy : y ∈ centralSeries N n := (leftNestedBracket N (n + 1) _).property
    have heq : ⁅x, a⁆ - ⁅y, b⁆ = ⁅x - y, a⁆ + ⁅y, a - b⁆ := by
      rw [sub_lie, lie_sub]
      abel
    change ⁅x, a⁆ - ⁅y, b⁆ ∈ _
    rw [heq, ← lie_skew (x - y) a, ← lie_skew y (a-b)]
    exact add_mem (neg_mem (bracket_series (ih _ _ (fun i => h i.castSucc))))
      (neg_mem (bracket_series_one (h _) hy))

theorem horizontalBracket : horizontalBracketStatement.{u,v} := by
  intro N s hs hc X Y h
  cases s with
  | zero => omega
  | succ n =>
    have hd := nested_sub_mem N n X Y fun i => Submodule.Quotient.eq _ |>.mp (h i)
    change centralSeries N (n + 1) = ⊥ at hc
    rw [hc, LieSubmodule.mem_bot] at hd
    exact Subtype.ext (sub_eq_zero.mp hd)

private theorem nested_mem_layer {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (L : BchSpec.LieFiltration N k) (n : ℕ) (X : Fin (n + 1) → N.Algebra)
    (a : Fin (n + 1) → ℕ) (h : ∀ i, X i ∈ L.layer (a i)) :
    (leftNestedBracket N (n + 1) X : N.Algebra) ∈ L.layer (∑ i, a i) := by
  induction n with
  | zero => simpa [leftNestedBracket] using h 0
  | succ n ih =>
    rw [nested_succ, Fin.sum_univ_castSucc]
    exact L.bracket_mem _ _ (ih _ _ (fun i => h i.castSucc)) (h _)

theorem weight : weightStatement.{u,v} := by
  classical
  intro N k s M hs _ η hη
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  let S := {w : ℕ | ∃ (i : Fin s → ℕ) (X : Fin s → N.Algebra),
    (∀ j, 0 < i j ∧ X j ∈ M.lieLayer (i j)) ∧ w = ∑ j, i j ∧
      η (leftNestedBracket N s X) ≠ 0}
  change s ≤ sSup S ∧ sSup S ≤ k
  have hupper : ∀ w ∈ S, w ≤ k := by
    rintro w ⟨a, X, ha, rfl, hne⟩
    by_contra! hbig
    have hmem : (leftNestedBracket N s X : N.Algebra) ∈ L.layer (∑ i, a i) := by
      cases s with
      | zero => omega
      | succ n =>
        exact nested_mem_layer L n X a (fun i => by
          change X i ∈ (L.layer (a i) : Set N.Algebra)
          rw [(hL _).1]
          exact (ha i).2)
    rw [L.trivial _ hbig, LieSubalgebra.mem_bot] at hmem
    exact hne (by rw [show leftNestedBracket N s X = 0 from Subtype.ext hmem, map_zero])
  have hhit : ∃ X : Fin s → N.Algebra, η (leftNestedBracket N s X) ≠ 0 := by
    by_contra! hz
    let K := η.ker.map (N.lowerCentral s).toSubmodule.subtype
    have hle : (N.lowerCentral s).toSubmodule ≤ K := by
      rw [← span N s hs]
      apply Submodule.span_le.mpr
      rintro _ ⟨X, rfl⟩
      exact ⟨leftNestedBracket N s X, hz X, rfl⟩
    apply hη
    ext x
    obtain ⟨y, hy, hyx⟩ := hle x.property
    have : y = x := Subtype.ext hyx
    simpa [this] using hy
  obtain ⟨X, hX⟩ := hhit
  have hm : s ∈ S := by
    refine ⟨fun _ => 1, X, fun j => ⟨by simp, ?_⟩, by simp, hX⟩
    change N.exp (X j) ∈ M.layer 1
    rw [M.layer_one]
    exact Subgroup.mem_top _
  exact ⟨le_csSup ⟨k, hupper⟩ hm, csSup_le ⟨s, hm⟩ hupper⟩


private def IsGraded {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    (L : BchSpec.LieFiltration N k) (f : (Fin r → ℝ) → N.Algebra) : Prop :=
  ∃ c : MultiIndex r k → N.Algebra,
    (∀ a, c a ∈ L.layer (totalDegree a.val)) ∧
    ∀ x, (∑ a, monomial a.val x • c a) = f x

section Polynomial

variable {N : NilpotentLieGroup.{u,v}} {k r : ℕ} {L : BchSpec.LieFiltration N k}

private theorem graded_sum {ι : Type*} (S : Finset ι)
    (f : ι → (Fin r → ℝ) → N.Algebra) (h : ∀ i ∈ S, IsGraded L (f i)) :
    IsGraded L (fun x => ∑ i ∈ S, f i x) := by
  classical
  have h' (i : S) := h i i.property
  choose c hc he using h'
  refine ⟨fun a => ∑ i : S, c i a, fun a => Submodule.sum_mem _ (fun i _ => hc i a), ?_⟩
  intro x
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [he]
  exact Finset.sum_coe_sort S (fun i => f i x)

private theorem graded_smul (t : ℝ) {f : (Fin r → ℝ) → N.Algebra} (hf : IsGraded L f) :
    IsGraded L (fun x => t • f x) := by
  obtain ⟨c, hc, he⟩ := hf
  refine ⟨fun a => t • c a, fun a => (L.layer _).smul_mem t (hc a), fun x => ?_⟩
  simp only
  rw [← he x, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun a _ => smul_comm _ _ _)

private theorem graded_add {f g : (Fin r → ℝ) → N.Algebra} (hf : IsGraded L f)
    (hg : IsGraded L g) : IsGraded L (fun x => f x + g x) := by
  obtain ⟨c, hc, he⟩ := hf
  obtain ⟨d, hd, hf⟩ := hg
  exact ⟨fun a => c a + d a, fun a => (L.layer _).add_mem (hc a) (hd a),
    fun x => by simp only [smul_add, Finset.sum_add_distrib, he, hf]⟩

private theorem graded_monomial (a : Fin r → ℕ) (z : N.Algebra)
    (hz : z ∈ L.layer (totalDegree a)) : IsGraded L (fun x => monomial a x • z) := by
  classical
  by_cases h : totalDegree a ≤ k
  · let b : MultiIndex r k := ⟨a, h⟩
    refine ⟨fun c => if c = b then z else 0, fun c => ?_, fun x => ?_⟩
    · change (if c = b then z else 0) ∈ _
      split_ifs with hc
      · subst c
        exact hz
      · exact (L.layer _).zero_mem
    · rw [Finset.sum_eq_single b]
      · change monomial a x • (if b = b then z else 0) = monomial a x • z
        simp only [ite_true]
      · intro c _ hc
        simp [hc]
      · simp
  · rw [L.trivial _ (by omega), LieSubalgebra.mem_bot] at hz
    subst z
    exact ⟨fun _ => 0, fun a => (L.layer _).zero_mem, by simp⟩

private theorem degree_add (a b : Fin r → ℕ) : totalDegree (a + b) =
    totalDegree a + totalDegree b := Finset.sum_add_distrib

private theorem monomial_add (a b : Fin r → ℕ) (x : Fin r → ℝ) :
    monomial (a + b) x = monomial a x * monomial b x := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem graded_lie {f g : (Fin r → ℝ) → N.Algebra} (hf : IsGraded L f)
    (hg : IsGraded L g) : IsGraded L (fun x => ⁅f x, g x⁆) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  have he (x : Fin r → ℝ) : ⁅f x, g x⁆ =
      ∑ i : MultiIndex r k, ∑ j : MultiIndex r k,
        monomial (i.val + j.val) x • ⁅a i, b j⁆ := by
    rw [← ea x, ← eb x, sum_lie]
    simp only [lie_sum, smul_lie, lie_smul, smul_smul, monomial_add, mul_comm (monomial _ _) (monomial _ _)]
  simp_rw [he]
  apply graded_sum
  intro i _
  apply graded_sum
  intro j _
  apply graded_monomial
  rw [degree_add]
  exact L.bracket_mem _ _ (ha i) (hb j)

open LieAlgebrasAndRepresentations
open scoped LocalUniformity.BchPolynomialSpec

private theorem graded_word {ι : Type*} (f : ι → (Fin r → ℝ) → N.Algebra)
    (hf : ∀ i, IsGraded L (f i)) (w : NilpotentBCH.Word ι) :
    IsGraded L (fun x => w.eval (k := ℚ) (fun i => f i x)) := by
  induction w with
  | letter i => exact hf i
  | bracket a b ha hb => exact graded_lie ha hb

private theorem graded_bch (s : ℕ) {f g : (Fin r → ℝ) → N.Algebra}
    (hf : IsGraded L f) (hg : IsGraded L g) :
    IsGraded L (fun x => BchPolynomialSpec.lawValue s (f x) (g x)) := by
  let P := NilpotentBCH.truncatedPolynomial ℚ s
  change IsGraded L (fun x => P.eval (NilpotentBCH.inputMap (f x) (g x)))
  have hw (w : NilpotentBCH.Word (FormalBCH.Two ℚ)) :
      IsGraded L (fun x => w.eval (k := ℚ) (NilpotentBCH.inputMap (f x) (g x))) := by
    apply graded_word (f := fun a x => NilpotentBCH.inputMap (f x) (g x) a)
    intro a
    exact graded_add (graded_smul (a 0 : ℝ) hf) (graded_smul (a 1 : ℝ) hg)
  induction P with
  | nil => exact ⟨fun _ => 0, fun a => (L.layer _).zero_mem, by simp [NilpotentBCH.Polynomial.eval]⟩
  | cons a P ih =>
    exact graded_add (graded_smul (a.1 : ℝ) (hw a.2)) ih

private theorem graded_translate (h : Fin r → ℝ)
    {f : (Fin r → ℝ) → N.Algebra} (hf : IsGraded L f) :
    IsGraded L (fun x => f (fun i => x i + h i)) := by
  classical
  obtain ⟨c, hc, he⟩ := hf
  simp_rw [← he]
  apply graded_sum
  intro a _
  let I := (i : Fin r) → Fin (a.val i + 1)
  let deg (b : I) : Fin r → ℕ := fun i => b i
  let coeff (b : I) : ℝ := ∏ i, h i ^ (a.val i - b i) * (a.val i).choose (b i)
  have hmon (x : Fin r → ℝ) :
      monomial a.val (fun i => x i + h i) = ∑ b : I, monomial (deg b) x * coeff b := by
    simp only [monomial, add_pow, ← Fin.sum_univ_eq_sum_range, Fintype.prod_sum,
      coeff, deg, ← Finset.prod_mul_distrib, mul_assoc]
    rfl
  simp_rw [hmon, Finset.sum_smul, mul_comm (monomial _ _), mul_smul]
  apply graded_sum
  intro b _
  apply graded_smul
  apply graded_monomial
  exact L.decreasing (Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (b i).isLt) (hc a)

private theorem graded_logPolynomial {F : FilteredLieGroup N k}
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (p : AdaptedPolynomial F r) : IsGraded L p.logPolynomial :=
  ⟨p.coefficient, fun a => by
    change p.coefficient a ∈ (L.layer _ : Set N.Algebra)
    rw [hL]
    exact p.mem_layer a, fun _ => rfl⟩

private theorem adapted_exp {F : FilteredLieGroup N k}
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    {f : (Fin r → ℝ) → N.Algebra} (hf : IsGraded L f) : IsAdapted F (fun x => N.exp (f x)) := by
  obtain ⟨c, hc, he⟩ := hf
  exact ⟨⟨c, fun a => by rw [← hL]; exact hc a⟩,
    funext fun x => congrArg N.exp (he x)⟩

theorem product : productStatement.{u,v} := by
  intro N k r F g h hg hh
  obtain ⟨p, rfl⟩ := hg
  obtain ⟨q, rfl⟩ := hh
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  have := ExpDerivative.nilpotentAlgebra N
  obtain ⟨s, hs⟩ := LieModule.IsNilpotent.nilpotent (R := ℝ) (L := N.Algebra) (M := N.Algebra)
  have hcut : N.lowerCentral (s + 1) = ⊥ := by simpa [NilpotentLieGroup.lowerCentral] using hs
  have hp := adapted_exp (fun i => (hL i).1)
    (graded_bch s (graded_logPolynomial (fun i => (hL i).1) p)
      (graded_logPolynomial (fun i => (hL i).1) q))
  simpa only [BchPolynomial.exponential N s hcut, AdaptedPolynomial.eval] using hp

theorem inverse : inverseStatement.{u,v} := by
  intro N k r F g hg
  obtain ⟨p, rfl⟩ := hg
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  have hneg (z : N.Algebra) : N.exp ((-1 : ℝ) • z) = (N.exp z)⁻¹ := by
    have h := (ExpDerivative.oneParameter N z).2 (-1) 1
    rw [neg_add_cancel, zero_smul, one_smul, (ExpDerivative.exponential N).1.1] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  simpa only [hneg, AdaptedPolynomial.eval] using
    adapted_exp (fun i => (hL i).1) (graded_smul (-1) (graded_logPolynomial (fun i => (hL i).1) p))

theorem translation : translationStatement.{u,v} := by
  intro N k r F g hg h
  obtain ⟨p, rfl⟩ := hg
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  exact adapted_exp (fun i => (hL i).1)
    (graded_translate (fun i => (h i : ℝ)) (graded_logPolynomial (fun i => (hL i).1) p))

end Polynomial

section RationalLayers

set_option maxHeartbeats 600000

open InvSizeSpec RatNSpec
open private RatN.q_one_le RatN.q_le RatN.count_le RatN.matrix_height_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private abbrev realVector {d : ℕ} (a : Fin d → ℚ) : Fin d → ℝ := fun i => (a i : ℝ)

private theorem controlled_span {ι : Type} {A : ℝ} {C d : ℕ}
    (hd : ControlledCount A C d) (a : ι → Fin d → ℚ)
    (ha : ∀ i j, (rationalHeight (a i j) : ℝ) ≤ Q A C) :
    ControlledSubspace A C (Submodule.span ℝ (Set.range fun i => realVector (a i))) := by
  classical
  obtain ⟨κ, f, _, hfspan, hf⟩ := exists_linearIndependent' ℝ (fun i => realVector (a i))
  let : Finite κ := hf.finite
  let : Fintype κ := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  let B : Matrix (Fin d) (Fin (Fintype.card κ)) ℚ := fun j i => a (f (e i)) j
  have hm : Fintype.card κ ≤ d := by
    simpa [Module.finrank_pi] using hf.fintype_card_le_finrank
  refine ⟨_, B, hd, (Nat.cast_le.mpr hm).trans hd, fun i j => ha _ _, ?_, ?_⟩
  · exact hf.comp e e.injective
  · convert hfspan using 2
    exact (e.surjective.range_comp (fun i => realVector (a (f i))))

private theorem controlled_mono {A : ℝ} {C D d : ℕ} {W : Submodule ℝ (Fin d → ℝ)}
    (hA : 2 ≤ A) (hCD : C ≤ D) (h : ControlledSubspace A C W) :
    ControlledSubspace A D W := by
  obtain ⟨m, B, hd, hm, hb, hi, hs⟩ := h
  exact ⟨m, B, RatN.count_le hA hCD hd, RatN.count_le hA hCD hm,
    fun i j => (hb i j).trans (RatN.q_le hA hCD), hi, hs⟩

private def coordinateUnit {d : ℕ} (j : Fin d) : Fin d → ℚ :=
  fun i => if j = i then 1 else 0

private theorem unit_height {d : ℕ} (j i : Fin d) :
    rationalHeight (coordinateUnit j i) = 1 := by
  by_cases h : j = i <;> simp [coordinateUnit, h, rationalHeight]

private theorem basis_coordinates {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (j : Fin d) :
    b.equivFun (b j) = realVector (coordinateUnit j) := by
  ext i
  rw [Module.Basis.equivFun_self]
  by_cases h : j = i <;> simp [realVector, coordinateUnit, h]

private theorem controlled_bot {A : ℝ} {C d : ℕ} (hd : ControlledCount A C d) :
    ControlledSubspace A C (⊥ : Submodule ℝ (Fin d → ℝ)) := by
  have h := controlled_span hd (fun i : Fin 0 => i.elim0) (fun i _ => i.elim0)
  simpa using h

private theorem controlled_tail {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    {A : ℝ} {C : ℕ} (hA : 2 ≤ A) (hd : ControlledCount A C d) (l : ℕ) :
    ControlledSubspace A C ((basisTail (fun j => B.basis j) l).map B.basis.equivFun.toLinearMap) := by
  rw [basisTail, Submodule.map_span]
  have he : B.basis.equivFun.toLinearMap '' ((fun j => B.basis j) '' {j | l ≤ j.val}) =
      Set.range (fun j : {j : Fin d // l ≤ j.val} => realVector (coordinateUnit j.val)) := by
    ext x
    rw [Set.image_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, (basis_coordinates B.basis j).symm⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨j, hj, basis_coordinates B.basis j⟩
  rw [he]
  exact controlled_span hd (fun j : {j : Fin d // l ≤ j.val} => coordinateUnit j.val)
    (fun j i => by rw [unit_height]; simpa only [Nat.cast_one] using RatN.q_one_le hA C)

private theorem centralSeries_le_layer {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (L : BchSpec.LieFiltration N k) (n : ℕ) :
    (centralSeries N n).toSubmodule ≤ (L.layer (n + 1)).toSubmodule := by
  have h := span N (n + 1) (by omega)
  change _ = (centralSeries N n).toSubmodule at h
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨X, rfl⟩
  have hm := nested_mem_layer L n X (fun _ => 1) (fun i => by rw [L.layer_one]; trivial)
  simpa using hm

private def layerExponent (C : ℕ) : ℕ → ℕ
  | 0 => C
  | n + 1 => (layerExponent C n + 3) * 4

private theorem layerExponent_mono (C : ℕ) : Monotone (layerExponent C) :=
  monotone_nat_of_le_succ fun n => by simp only [layerExponent]; omega

private theorem controlled_centralSeries {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    {A : ℝ} {C : ℕ} (hA : 2 ≤ A) (hd : ControlledCount A C d)
    (hb : B.structureConstantsHeightAtMost (Q A C)) (n : ℕ) :
    ControlledSubspace A (layerExponent C n)
      ((centralSeries N n).toSubmodule.map B.basis.equivFun.toLinearMap) := by
  classical
  choose coeff hcoeff hbound using hb
  induction n with
  | zero =>
    have htail : basisTail (fun j => B.basis j) 0 = ⊤ := by
      rw [basisTail, show {j : Fin d | 0 ≤ j.val} = Set.univ by simp,
        Set.image_univ, Module.Basis.span_eq]
    simpa only [htail, centralSeries, LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule,
      layerExponent] using controlled_tail B hA hd 0
  | succ n ih =>
    let E := layerExponent C n
    have hCE : C ≤ E := layerExponent_mono C (Nat.zero_le n)
    obtain ⟨m, Y, hdE, _, hY, _, hspan⟩ := ih
    let e := B.basis.equivFun
    let T : Fin d → Matrix (Fin d) (Fin d) ℚ := fun i j p => coeff p i j
    let family : Fin d × Fin m → Fin d → ℚ := fun ij j => (T ij.1 * Y) j ij.2
    let v : Fin m → N.Algebra := fun i => e.symm (realVector (fun j => Y j i))
    have hv : Submodule.span ℝ (Set.range v) = (centralSeries N n).toSubmodule := by
      have hm := congrArg (Submodule.map e.symm.toLinearMap) hspan
      change Submodule.map e.symm.toLinearMap _ =
        Submodule.map e.symm.toLinearMap (Submodule.map e.toLinearMap _) at hm
      rw [Submodule.map_span, ← Set.range_comp, ← Submodule.map_comp, LinearEquiv.symm_comp,
        Submodule.map_id] at hm
      exact hm
    have hmap (i : Fin d) (p : Fin m) :
        e ⁅v p, B.basis i⁆ = realVector (family (i,p)) := by
      have hv' : v p = ∑ t, (Y t p : ℝ) • B.basis t := by
        rw [← B.basis.sum_repr (v p)]
        apply Finset.sum_congr rfl
        intro t _
        congr 1
        change B.basis.repr (v p) t = (Y t p : ℝ)
        rw [← Module.Basis.equivFun_apply]
        exact congrFun (e.apply_symm_apply _) t
      ext j
      rw [hv', sum_lie]
      change e (∑ t, ⁅(Y t p : ℝ) • B.basis t, B.basis i⁆) j =
        (((T i * Y) j p : ℚ) : ℝ)
      simp only [smul_lie, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Matrix.mul_apply, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro t _
      change (Y t p : ℝ) * B.basis.repr ⁅B.basis t, B.basis i⁆ j =
        (((coeff t i j * Y t p : ℚ) : ℝ))
      rw [Rat.cast_mul, hcoeff, mul_comm]
    have hset :
        e.toLinearMap '' {z | ∃ x ∈ Set.range B.basis, ∃ y ∈ Set.range v, z = ⁅y, x⁆} =
        Set.range (fun p => realVector (family p)) := by
      ext z
      constructor
      · rintro ⟨_, ⟨_, ⟨i, rfl⟩, _, ⟨p, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(i,p), (hmap i p).symm⟩
      · rintro ⟨⟨i,p⟩, rfl⟩
        exact ⟨_, ⟨_, ⟨i,rfl⟩, _, ⟨p,rfl⟩, rfl⟩, hmap i p⟩
    change ControlledSubspace A ((E + 3) * 4) ((centralSeries N (n + 1)).toSubmodule.map e.toLinearMap)
    rw [series_span_brackets N n B.basis.span_eq hv, Submodule.map_span, hset]
    have hE : E ≤ (E + 3) * 4 := by omega
    have hdE' : ControlledCount A E (Fintype.card (Fin d)) := by simpa using hdE
    exact controlled_span (RatN.count_le hA hE hdE) family fun ⟨i,p⟩ j =>
      RatN.matrix_height_mul hA hdE' (T i) Y (fun j t => (hbound t i j).trans (RatN.q_le hA hCE)) hY j p

theorem layerBases : layerBasesStatement.{u,v} := by
  classical
  intro k C
  let E := layerExponent C (max k 1)
  obtain ⟨D, hD⟩ := RatN.quotient E
  refine ⟨max E D, ?_⟩
  intro N d M B A hA hd hb
  let e := B.basis.equivFun
  have hCE : C ≤ E := layerExponent_mono C (Nat.zero_le _)
  have hseries (n : ℕ) : ControlledSubspace A E
      ((centralSeries N n).toSubmodule.map e.toLinearMap) := by
    by_cases hn : n ≤ max k 1
    · exact controlled_mono hA (layerExponent_mono C hn) (controlled_centralSeries B hA hd hb n)
    · obtain ⟨L, _⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
      have hle := centralSeries_le_layer L n
      rw [L.trivial _ (by omega), LieSubalgebra.bot_toSubmodule] at hle
      rw [le_bot_iff.mp hle, Submodule.map_bot]
      exact controlled_bot (RatN.count_le hA hCE hd)
  have hfiltration (i : ℕ) : ∃ W : Submodule ℝ (Fin d → ℝ),
      (W : Set (Fin d → ℝ)) = e '' M.lieLayer i ∧ ControlledSubspace A (max E D) W := by
    obtain ⟨l, _, hl⟩ := B.adapted_tail i
    refine ⟨(basisTail (fun j => B.basis j) l).map e.toLinearMap, ?_, ?_⟩
    · rw [hl]; rfl
    · exact controlled_mono hA (hCE.trans (le_max_left E D)) (controlled_tail B hA hd l)
  refine ⟨hfiltration, fun j => controlled_mono hA (le_max_left E D) (hseries (j - 1)), ?_⟩
  obtain ⟨m, T, hd', hm, hT, hs, hker⟩ := (hD A d _ hA (hseries 1)).1
  let J := (N.lowerCentral 2).toSubmodule
  let F := realMap T
  have hK : LinearMap.ker F = J.map e.toLinearMap := hker
  let c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ) :=
    (Submodule.Quotient.equiv J _ e hK.symm).trans (F.quotKerEquivOfSurjective hs)
  have hc (x : N.Algebra) : c (horizontalProjection N x) = F (e x) := rfl
  have hcol (j : Fin d) : c (horizontalProjection N (B.basis j)) =
      realVector (T.col j) := by
    rw [hc, basis_coordinates]
    ext i
    simp [F, realMap, Matrix.mulVec_apply_eq_sum, coordinateUnit, realVector,
      Matrix.col_apply, apply_ite (Rat.cast : ℚ → ℝ), eq_comm (a := j)]
  refine ⟨m, c, ⟨RatN.count_le hA (le_max_right E D) hd', RatN.count_le hA (le_max_right E D) hm, ?_⟩, ?_⟩
  · intro i j
    exact ⟨T i j, (congrFun (hcol j) i).symm, (hT i j).trans (RatN.q_le hA (le_max_right E D))⟩
  · intro i
    obtain ⟨l, _, hl⟩ := B.adapted_tail i
    let P := c.toLinearMap.comp (horizontalProjection N)
    refine ⟨(basisTail (fun j => B.basis j) l).map P, ?_, ?_⟩
    · rw [horizontalLayer, hl, Set.image_image]
      rfl
    · rw [basisTail, Submodule.map_span]
      have he : P '' ((fun j => B.basis j) '' {j | l ≤ j.val}) =
          Set.range (fun j : {j : Fin d // l ≤ j.val} => realVector (T.col j.val)) := by
        ext z
        simp [P, hcol]
      rw [he]
      exact controlled_mono hA (le_max_right E D)
        (controlled_span hm (fun j : {j : Fin d // l ≤ j.val} => T.col j.val) (fun j i => hT i j.val))

end RationalLayers

end

end LocalUniformity.Bracket
