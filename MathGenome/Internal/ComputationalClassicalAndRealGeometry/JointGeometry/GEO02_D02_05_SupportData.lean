import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05_SupportData
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Clear
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace JointGeometry.GEO02_D02_05_SupportData

open Specs.JointGeometry.PlaneCurve
open Specs.JointGeometry.PlaneCurveClear
open Specs.JointGeometry.PlaneCurveRiemannRoch
open Specs.JointGeometry.GEO02_D02_05_SupportData (DenominatorEncoder DenominatorCorrect SupportData)
open private sectionOrder_eq germ_restrict from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Clear

set_option linter.style.haveILetI false


open Specs.JointGeometry.PlaneCurveLines
open Specs.GEO02.RationalFactorization (Output Correct)
open private order_mul order_pow formCoefficient from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Clear

private theorem irreducible_entry (C : Data ℚ) (L : Line) (out : Output)
    (hc : Correct (restriction C L) out) (p : Entry) (hp : p ∈ entries C L out.2) :
    IrreducibleCode p.1 := by
  obtain hp | hp := List.mem_append.mp hp
  · obtain ⟨⟨g, n⟩, hg, rfl⟩ := List.mem_map.mp hp
    exact ⟨(hc.2.1 _ (List.mem_map.mpr ⟨(g,n), hg, rfl⟩)).1,
      (hc.2.1 _ (List.mem_map.mpr ⟨(g,n), hg, rfl⟩)).2.1⟩
  · split at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst p
      trivial

private theorem supportWeight_append (C : Data ℚ) (P : ClosedPoint C)
    (l r : List (SupportCode × ℤ)) :
    supportWeight C P (l ++ r) = supportWeight C P l + supportWeight C P r := by
  simp [supportWeight]

open Classical in
private theorem rational_contributions (C : Data ℚ) (P : ClosedPoint C)
    (input : RationalDivisorInput C) :
    supportWeight C P (input.map (fun (v, n) => (.inr v.coordinates, -n))) =
      -(input.map fun (v, n) => if RepresentsPoint C v P then n else 0).sum := by
  classical
  induction input with
  | nil => simp [supportWeight]
  | cons x xs ih =>
    obtain ⟨v, n⟩ := x
    have hrep : representsSupport C (.inr v.coordinates) P ↔ RepresentsPoint C v P := by
      constructor
      · rintro ⟨u, huv, hu⟩ d f hf
        rw [← huv]
        exact hu d f hf
      · exact fun hv => ⟨v, rfl, hv⟩
    simp only [List.map_cons, supportWeight, List.sum_cons] at ih ⊢
    rw [ih, hrep]
    split <;> simp_all [add_comm]

private theorem form_germ_multiplicative (C : Data ℚ) [IsIntegral (scheme C)]
    (M : Comparison) (P : ClosedPoint C) (i : Fin 3) (hi : P.val ∈ modelOpen C M i)
    (L : Line) :
    letI : Nonempty (modelOpen C M i) := ⟨⟨P.val, hi⟩⟩
    ((scheme C).germToFunctionField _).hom (formCoefficient C M i L.form) =
      lineFunction C L i P (modelOpen_eq C M i ▸ hi) := by
  letI : Nonempty (modelOpen C M i) := ⟨⟨P.val, hi⟩⟩
  letI : Nonempty (standardOpen C i) := ⟨⟨P.val, modelOpen_eq C M i ▸ hi⟩⟩
  exact germ_restrict (modelOpen_eq C M i).le _

private theorem line_contribution_order (C : Data ℚ) [IsIntegral (scheme C)]
    (hC : IsSmooth C) (hI : IsGeometricallyIntegral C) (hd : 2 ≤ C.degree)
    (M : Comparison) (P : ClosedPoint C) (i : Fin 3) (hi : P.val ∈ modelOpen C M i)
    (lines : List FactoredLine) (hc : ∀ x ∈ lines, Correct (restriction C x.1) x.2.2) :
    letI : Nonempty (modelOpen C M i) := ⟨⟨P.val, hi⟩⟩
    let b := ((scheme C).germToFunctionField _).hom.comp (formCoefficient C M i)
    b (lineProduct lines) ≠ 0 ∧
      functionOrder C hC P (b (lineProduct lines)) =
        supportWeight C P (lineContributions C lines) := by
  classical
  letI : Nonempty (modelOpen C M i) := ⟨⟨P.val, hi⟩⟩
  let b := ((scheme C).germToFunctionField _).hom.comp (formCoefficient C M i)
  change b (lineProduct lines) ≠ 0 ∧
    functionOrder C hC P (b (lineProduct lines)) = _
  induction lines with
  | nil =>
    have ho := order_pow C hC P (b := 1) one_ne_zero 0
    simpa [lineProduct, lineContributions, supportWeight] using
      (show (1 : functionField C) ≠ 0 ∧ functionOrder C hC P 1 = 0 from
        ⟨one_ne_zero, by simpa using ho⟩)
  | cons x xs ih =>
    obtain ⟨L, k, out⟩ := x
    have hx := hc (L,k,out) List.mem_cons_self
    obtain ⟨hn, ho⟩ := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    have hb : b L.form = lineFunction C L i P (modelOpen_eq C M i ▸ hi) :=
      form_germ_multiplicative C M P i hi L
    obtain ⟨hnL, hL⟩ := JointGeometry.PlaneCurveLines.line_orders C hC hI hd L out hx P i
      (modelOpen_eq C M i ▸ hi)
    rw [← hb] at hnL hL
    have hp : lineProduct ((L,k,out) :: xs) = L.form ^ k * lineProduct xs := rfl
    rw [hp, map_mul, map_pow]
    refine ⟨mul_ne_zero (pow_ne_zero _ hnL) hn, ?_⟩
    rw [order_mul C hC P (pow_ne_zero _ hnL) hn, order_pow C hC P hnL, hL, ho]
    change _ = supportWeight C P
      (((entries C L out.2).map fun (p,e) => (Sum.inl (L,p), (k : ℤ) * e)) ++
        lineContributions C xs)
    rw [supportWeight_append]
    congr 1
    simp only [supportWeight, List.map_map]
    rw [← smul_eq_mul (k : ℤ), List.smul_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨p, n⟩ hp
    have hir := irreducible_entry C L out hx _ hp
    by_cases hRep : Represents C L p P <;>
      simp [representsSupport, hRep, hir]

open private chart_cover from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Clear
open JointGeometry.PlaneCurveLines (mergeSupport)
open private mergeSupport_valid from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines

set_option maxHeartbeats 1000000 in
theorem collected_orders_using_merge : CollectsOrders mergeSupport := by
  intro C hIntegral hC hI hd M m s lines input D H hc hs hH hD
  have hvalid : ∀ y ∈ requiredContributions C lines input,
      ∃ P, representsSupport C y.1 P := by
    intro y hy
    rcases List.mem_append.mp hy with hl | hr
    · obtain ⟨⟨L,n,out⟩, hmem, hy⟩ := List.mem_flatMap.mp hl
      obtain ⟨⟨p,k⟩, hp, rfl⟩ := List.mem_map.mp hy
      have hCorrect := hc (L,n,out) hmem
      obtain ⟨P, _, hP, _, _⟩ :=
        (JointGeometry.PlaneCurveLines.line_support C L out
          (JointGeometry.PlaneCurveLines.restriction_nonzero C hI hd L) hCorrect).1 _ hp
      exact ⟨P, irreducible_entry C L out hCorrect _ hp, hP⟩
    · obtain ⟨⟨v,n⟩, hv, rfl⟩ := List.mem_map.mp hr
      obtain ⟨P, hP, _⟩ := JointGeometry.PlaneCurve.rationalTriple_hasPoint C v
      exact ⟨P, v, rfl, hP⟩
  have hv := mergeSupport_valid C (requiredContributions C lines input) hvalid
  have hdistinct := JointGeometry.PlaneCurveLines.mergeSupport_distinct C _ hvalid
  refine ⟨hv, hdistinct.imp ?_, fun P => ?_⟩
  · intro x y h P hP
    have he := (JointGeometry.PlaneCurveLines.compareSupport_correct C x y P P hP.1 hP.2).mpr rfl
    rw [he] at h
    contradiction
  rw [JointGeometry.PlaneCurveLines.mergeSupport_weight C _ hvalid, requiredContributions, supportWeight_append, rational_contributions, ← hD P,
    sub_eq_add_neg]
  congr 1
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((chart_cover C M).symm ▸
    (show P.val ∈ (⊤ : (scheme C).Opens) from trivial))
  letI : Nonempty (modelOpen C M i) := ⟨⟨P.val, hi⟩⟩
  obtain ⟨hn, ho⟩ := line_contribution_order C hC hI hd M P i hi lines hc
  have hgs : genericCoefficient C M m i s =
      (((scheme C).germToFunctionField _).hom.comp (formCoefficient C M i)) (lineProduct lines) :=
    congrArg ((scheme C).germToFunctionField _) (hs i).symm
  have he := hH P i hi
  rw [sectionOrder_eq, hgs, ite_eq_right hn, WithTop.coe_inj, ho] at he
  exact he



open JointGeometry.PlaneCurveLines (runFactorLine mergeSupport restriction_nonzero restrictionValue_eq)
open JointGeometry.GEO02.RationalFactorization (factor_correct rationalPolynomial_rationalCode)
open private factorInput_ne_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines

/-- Factor each restricted homogeneous equation and collect signed orders. -/
def computeSupport : SupportAlgorithm := fun C hI hd lines input =>
  let intersections := lines.flatMap fun (L, n) =>
    ((runFactorLine C L (restriction_nonzero C hI hd L)).2).map
      (fun (p, e) => (Sum.inl (L, p), (n : ℤ) * e))
  mergeSupport (intersections ++ input.map (fun (v, n) => (.inr v.coordinates, -n)))

private theorem runFactorLine_correct (C : Data ℚ) (L : Line) (hn : restriction C L ≠ 0) :
    Correct (restriction C L) (runFactorLine C L hn).1 ∧
      (runFactorLine C L hn).2 = entries C L (runFactorLine C L hn).1.2 := by
  unfold runFactorLine
  dsimp only
  have h := (factor_correct _ (factorInput_ne_zero C L hn)).1.1
  exact ⟨by simpa only [rationalPolynomial_rationalCode, restrictionValue_eq] using h,
    by simp only [entries, infinityOrder, restrictionValue_eq]; rfl⟩

set_option maxHeartbeats 1000000 in
theorem compute_support_correct : SupportAlgorithmCorrect computeSupport := by
  intro C hIntegral hC hI hd M m s lines input D H hs hH hD
  let factored := lines.map (fun (L, n) => (L, n,
    (runFactorLine C L (restriction_nonzero C hI hd L)).1))
  have hfac : ∀ x ∈ factored, Correct (restriction C x.1) x.2.2 := by
    intro x hx
    obtain ⟨⟨L, n⟩, _, rfl⟩ := List.mem_map.mp hx
    exact (runFactorLine_correct C L (restriction_nonzero C hI hd L)).1
  have heq : lineProduct factored = (lines.map (fun (L, n) => L.form ^ n)).prod := by
    simp [lineProduct, factored, Function.comp_def]
  have hout : computeSupport C hI hd lines input =
      mergeSupport (requiredContributions C factored input) := by
    unfold computeSupport requiredContributions lineContributions
    apply congrArg mergeSupport
    apply congrArg (· ++ _)
    simp only [factored, List.flatMap_map]
    apply List.flatMap_congr
    intro x _
    obtain ⟨L, n⟩ := x
    rw [(runFactorLine_correct C L (restriction_nonzero C hI hd L)).2]
  rw [hout]
  exact collected_orders_using_merge C hC hI hd M m s factored input D H hfac
    (heq.symm ▸ hs) hH hD


/-- Choose a line by inspecting the first homogeneous coordinate. -/
def lineThrough (v : Fin 3 → ℚ) : Line :=
  if v 0 = 0 then ⟨Equiv.swap 2 0, 0, 0⟩
  else ⟨Equiv.swap 2 1, v 1 / v 0, 0⟩

theorem line_through_point : LineThroughPoint lineThrough := by
  intro v
  by_cases h : v 0 = 0
  · simp [lineThrough, h, Line.form]
  · simp [lineThrough, h, Line.form, Equiv.swap_apply_def, div_mul_cancel₀ _ h]

def rationalContributions (C : Data ℚ) (input : RationalDivisorInput C) :
    List (SupportCode × ℤ) :=
  input.map (fun (v, n) => (Sum.inr v.coordinates, n))

def positiveEntry : SupportCode × ℤ → Option ((Fin 3 → ℚ) × ℕ)
  | (.inl _, _) => none
  | (.inr w, n) => if 0 < n then some (w, n.toNat) else none

def positiveInput (C : Data ℚ) (input : RationalDivisorInput C) : List ((Fin 3 → ℚ) × ℕ) :=
  (mergeSupport (rationalContributions C input)).filterMap positiveEntry

def positiveLines (C : Data ℚ) (input : RationalDivisorInput C) : List (Line × ℕ) :=
  (positiveInput C input).map (fun (w,n) => (lineThrough w, n))

open private addSupportEntry from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines

private theorem represents_rational (C : Data ℚ) (v : RationalTriple C) (P : ClosedPoint C) :
    representsSupport C (.inr v.coordinates) P ↔ RepresentsPoint C v P := by
  constructor
  · rintro ⟨u, huv, hu⟩ d f hf
    rw [← huv]
    exact hu d f hf
  · exact fun hv => ⟨v, rfl, hv⟩

private theorem mergeSupport_key_mem (l : List (SupportCode × ℤ)) :
    ∀ x ∈ mergeSupport l, x.1 ∈ l.map Prod.fst := by
  have hstep (y : SupportCode) (n : ℤ) (l' : List (SupportCode × ℤ)) :
      ∀ x ∈ addSupportEntry y n l', x.1 = y ∨ x.1 ∈ l'.map Prod.fst := by
    induction l' with
    | nil => simp [addSupportEntry]
    | cons z zs ih =>
      obtain ⟨z, m⟩ := z
      intro x hx
      unfold addSupportEntry at hx
      split at hx
      · obtain rfl | hx := List.mem_cons.mp hx
        · simp
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
      · obtain rfl | hx := List.mem_cons.mp hx
        · simp
        · exact (ih _ hx).imp_right (List.mem_cons_of_mem _)
  induction l with
  | nil => simp [mergeSupport]
  | cons y ys ih =>
    obtain ⟨z, m⟩ := y
    intro x hx
    rcases hstep z m _ x hx with h | h
    · simp [h]
    · obtain ⟨y, hy, he⟩ := List.mem_map.mp h
      exact List.mem_cons_of_mem _ (he ▸ ih y hy)

private theorem supportWeight_of_matching_entry (C : Data ℚ) (P : ClosedPoint C)
    (l : List (SupportCode × ℤ))
    (hl : l.Pairwise (fun x y => ∀ P, ¬ (representsSupport C x.1 P ∧ representsSupport C y.1 P)))
    (a : SupportCode × ℤ) (ha : a ∈ l) (hP : representsSupport C a.1 P) :
    supportWeight C P l = a.2 := by
  classical
  induction l with
  | nil => simp at ha
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp ha with rfl | ha
    · have hz : supportWeight C P ys = 0 := by
        unfold supportWeight
        apply List.sum_eq_zero
        rintro _ hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        exact ite_eq_right (fun hn => hy z hz P ⟨hP, hn⟩)
      simpa [supportWeight, hP] using hz
    · have hn : ¬ representsSupport C y.1 P := fun ht => hy a ha P ⟨ht, hP⟩
      have he := ih hys ha
      simpa [supportWeight, hn] using he

private theorem positiveEntry_some (a : SupportCode × ℤ) (b : (Fin 3 → ℚ) × ℕ) :
    positiveEntry a = some b ↔ a.1 = .inr b.1 ∧ 0 < a.2 ∧ a.2.toNat = b.2 := by
  obtain ⟨a, n⟩ := a
  obtain ⟨w, m⟩ := b
  cases a with
  | inl x => simp [positiveEntry]
  | inr x => by_cases hn : 0 < n <;> simp [positiveEntry, hn]

set_option maxHeartbeats 800000 in
theorem positive_input_correct : PositiveInputCorrect positiveInput := by
  intro C input D hD
  classical
  let raw := rationalContributions C input
  let l := mergeSupport raw
  have hraw : ∀ a ∈ raw, ∃ P, representsSupport C a.1 P := by
    intro a ha
    obtain ⟨⟨v, n⟩, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨P, hP, _⟩ := JointGeometry.PlaneCurve.rationalTriple_hasPoint C v
    exact ⟨P, (represents_rational C v P).mpr hP⟩
  have hvalid := mergeSupport_valid C raw hraw
  have hpair : l.Pairwise
      (fun x y => ∀ P, ¬ (representsSupport C x.1 P ∧ representsSupport C y.1 P)) := by
    have h' : (l.map Prod.fst).Pairwise (fun x y => ∀ P,
        ¬ (representsSupport C x P ∧ representsSupport C y P)) := by
      refine (JointGeometry.PlaneCurveLines.mergeSupport_distinct C raw hraw).imp ?_
      intro x y h P hP
      have he := (JointGeometry.PlaneCurveLines.compareSupport_correct C x y P P hP.1 hP.2).mpr rfl
      rw [he] at h
      contradiction
    exact List.pairwise_map.mp h'
  have hweight (P : ClosedPoint C) : supportWeight C P l = D P := by
    rw [JointGeometry.PlaneCurveLines.mergeSupport_weight C _ hraw, hD P]
    simp only [raw, rationalContributions, supportWeight, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨v, n⟩ _
    simp [represents_rational]
  have hmult (P : ClosedPoint C) (a : SupportCode × ℤ) (ha : a ∈ l)
      (hP : representsSupport C a.1 P) : a.2 = D P :=
    (supportWeight_of_matching_entry C P l hpair a ha hP).symm.trans (hweight P)
  change (∀ a ∈ l.filterMap positiveEntry, _) ∧ _ ∧ _
  refine ⟨?_, ?_, fun P => ?_⟩
  · intro a ha
    obtain ⟨y, hy, ha⟩ := List.mem_filterMap.mp ha
    obtain ⟨hcode, hn, hnat⟩ := (positiveEntry_some y a).mp ha
    obtain ⟨P, hP⟩ := hvalid y hy
    refine ⟨P, hcode ▸ hP, ?_, ?_⟩
    · rw [← hnat, Int.toNat_of_nonneg hn.le, hmult P y hy hP]
    · exact hmult P y hy hP ▸ hn
  · apply List.pairwise_map.mpr
    apply List.pairwise_filterMap.mpr
    refine hpair.imp ?_
    intro x y h a ha b hb P hP
    exact h P ⟨((positiveEntry_some x a).mp ha).1.symm ▸ hP.1,
      ((positiveEntry_some y b).mp hb).1.symm ▸ hP.2⟩
  · constructor
    · intro hpos
      have hex : ∃ a ∈ l, representsSupport C a.1 P := by
        by_contra! hn
        have hz : supportWeight C P l = 0 := by
          unfold supportWeight
          apply List.sum_eq_zero
          rw [List.forall_mem_map]
          rintro ⟨x, n⟩ hx
          exact ite_eq_right (hn (x,n) hx)
        exact hpos.ne' ((hweight P).symm.trans hz)
      obtain ⟨a, ha, hP⟩ := hex
      have hm := hmult P a ha hP
      have hn : 0 < a.2 := hm ▸ hpos
      have hkey := mergeSupport_key_mem raw a ha
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hkey
      obtain ⟨⟨v, n⟩, _, rfl⟩ := List.mem_map.mp hy
      change Sum.inr v.coordinates = a.1 at he
      refine ⟨(v.coordinates, a.2.toNat), List.mem_filterMap.mpr ⟨a, ha, ?_⟩, he.symm ▸ hP⟩
      exact (positiveEntry_some _ _).mpr ⟨he.symm, hn, rfl⟩
    · rintro ⟨a, ha, hP⟩
      obtain ⟨y, hy, he⟩ := List.mem_filterMap.mp ha
      obtain ⟨hcode, hn, _⟩ := (positiveEntry_some y a).mp he
      exact hmult P y hy (hcode.symm ▸ hP) ▸ hn


open private form_section_exists zeroDivisor_exists chart_line_ne_zero from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Clear
open private code_of_factor infinity_entry_mem finite_entry_mem from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines

private theorem line_homogeneous (L : Line) : L.form.IsHomogeneous 1 :=
  ((MvPolynomial.isHomogeneous_X _ _).sub
    (MvPolynomial.isHomogeneous_C_mul_X _ _)).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)

private theorem line_product_homogeneous (l : List (Line × ℕ)) :
    (l.map (fun x : Line × ℕ => x.1.form ^ x.2)).prod.IsHomogeneous (l.map Prod.snd).sum := by
  induction l with
  | nil => simpa only [List.map_nil, List.prod_nil, List.sum_nil] using
      (MvPolynomial.isHomogeneous_one (σ := Fin 3) (R := ℚ))
  | cons x xs ih =>
    obtain ⟨L,n⟩ := x
    simpa using ((line_homogeneous L).pow n).mul ih

private theorem entry_order_positive (C : Data ℚ) (L : Line) (out : Output)
    (hc : Correct (restriction C L) out) (a : Entry) (ha : a ∈ entries C L out.2) :
    0 < a.2 := by
  obtain ⟨p, n⟩ := a
  cases p with
  | none => obtain ⟨hn, rfl⟩ := (infinity_entry_mem C L out.2 n).mp ha
            exact Nat.pos_of_ne_zero hn
  | some g =>
    have hn := (finite_entry_mem C L out.2 g n).mp ha
    exact (code_of_factor C L out hc g n hn).2.2.1

private theorem list_weight_le_sum (l : List ℤ) (a : ℤ) (ha : a ∈ l)
    (hl : ∀ b ∈ l, 0 ≤ b) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    have hbs (c) (hc : c ∈ bs) := hl c (List.mem_cons_of_mem _ hc)
    rcases List.mem_cons.mp ha with rfl | ha
    · simpa only [List.sum_cons, le_add_iff_nonneg_right] using List.sum_nonneg hbs
    · exact (ih ha hbs).trans (le_add_of_nonneg_left (hl b List.mem_cons_self))

set_option maxHeartbeats 2000000 in
theorem positive_line_denominator : PositiveLineDenominator positiveLines := by
  intro C hC hI hd M input D hD
  classical
  letI : GeometricallyIntegral (structureMap C) := hI
  letI : IsIntegral (scheme C) := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
  let lines := positiveLines C input
  let h := (lines.map (fun (L, n) => L.form ^ n)).prod
  let m := (lines.map Prod.snd).sum
  change h.IsHomogeneous m ∧ _ ∧ ∃ s H, _
  have hhom := line_product_homogeneous lines
  obtain ⟨hpositive, _, hcover⟩ := positive_input_correct C input D hD
  refine ⟨hhom, ?_, ?_⟩
  · intro hz
    have he : positiveInput C input = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨P, _, _, hP⟩ := hpositive a ha
      have hp : P ∈ positiveSupport C D := Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr hP.ne', hP⟩
      simp [hz] at hp
    simp [positiveLines, he]
  · obtain ⟨s, hs⟩ := form_section_exists C M h hhom
    let dataOf (x : Line × ℕ) : FactoredLine :=
      (x.1, x.2, (runFactorLine C x.1 (restriction_nonzero C hI hd x.1)).1)
    let factored := lines.map dataOf
    have heq : lineProduct factored = h := by
      simp [lineProduct, factored, h, dataOf, Function.comp_def]
    have hfac : ∀ x ∈ factored, Correct (restriction C x.1) x.2.2 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (runFactorLine_correct C y.1 (restriction_nonzero C hI hd y.1)).1
    have hn (i : Fin 3) [Nonempty (modelOpen C M i)] :
        genericCoefficient C M m i s ≠ 0 := by
      have hg : genericCoefficient C M m i s =
          (((scheme C).germToFunctionField _).hom.comp (formCoefficient C M i))
            (lineProduct factored) := by
        rw [heq]
        exact congrArg ((scheme C).germToFunctionField _) (hs i).symm
      rw [hg]
      -- Nonvanishing of each line in the generic chart follows from the degree hypothesis.
      unfold lineProduct
      rw [map_list_prod, List.map_map]
      apply List.prod_ne_zero
      intro hz
      obtain ⟨x, _, hzero⟩ := List.mem_map.mp hz
      let b (j : Fin 3) : ℚ :=
        if j = x.1.order 0 then -x.1.a else if j = x.1.order 1 then -x.1.b else 1
      have hb : b (x.1.order 2) = 1 := by simp [b, x.1.order.injective.eq_iff]
      have hb0 : b ≠ 0 := fun he => one_ne_zero (hb.symm.trans (congrFun he (x.1.order 2)))
      have hbform : lineForm b = x.1.form := by
        rw [lineForm, ← Equiv.sum_comp x.1.order, Fin.sum_univ_three]
        simp [b, x.1.order.injective.eq_iff, Line.form]
        ring
      apply pow_ne_zero x.2.1 ?_ (by simpa only [Function.comp_apply, map_pow] using hzero)
      rw [← hbform]
      exact chart_line_ne_zero C hd M i hb0
    obtain ⟨H, hH⟩ := zeroDivisor_exists C hC hI M m s hn
    refine ⟨s, H, hs, hn, hH, fun P => ?_⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((chart_cover C M).symm ▸
      (show P.val ∈ (⊤ : (scheme C).Opens) from trivial))
    letI : Nonempty (modelOpen C M i) := ⟨⟨P.val, hi⟩⟩
    have hg : genericCoefficient C M m i s =
        (((scheme C).germToFunctionField _).hom.comp (formCoefficient C M i))
          (lineProduct factored) := by
      rw [heq]
      exact congrArg ((scheme C).germToFunctionField _) (hs i).symm
    have horder := hH P i hi
    rw [sectionOrder_eq, ite_eq_right (hn i), WithTop.coe_inj, hg,
      (line_contribution_order C hC hI hd M P i hi factored hfac).2] at horder
    rw [← horder]
    let weights := (lineContributions C factored).map
      (fun (x, n) => if representsSupport C x P then n else 0)
    change max 0 (D P) ≤ weights.sum
    have hnonneg (b : ℤ) (hb : b ∈ weights) : 0 ≤ b := by
      obtain ⟨⟨x, n⟩, hx, rfl⟩ := List.mem_map.mp hb
      obtain ⟨⟨L, k, out⟩, _, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨⟨p, e⟩, _, he⟩ := List.mem_map.mp hx
      have he' := congrArg Prod.snd he
      change (k : ℤ) * e = n at he'
      have hn' : 0 ≤ n := by
        rw [← he']
        exact mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg e)
      change 0 ≤ if representsSupport C x P then n else 0
      split <;> simp_all
    apply max_le (List.sum_nonneg hnonneg)
    by_cases hP : 0 < D P
    · obtain ⟨⟨w, n⟩, hw, hwP⟩ := (hcover P).mp hP
      obtain ⟨Q, hQ, hnD, _⟩ := hpositive _ hw
      have hQP := (JointGeometry.PlaneCurveLines.compareSupport_correct C (.inr w) (.inr w)
        Q P hQ hwP).mp ((JointGeometry.PlaneCurveLines.compareSupport_correct C (.inr w) (.inr w)
          Q Q hQ hQ).mpr rfl)
      subst Q
      let L := lineThrough w
      let out := (dataOf (L,n)).2.2
      have hmem : dataOf (L,n) ∈ factored :=
        List.mem_map_of_mem (List.mem_map_of_mem hw)
      have hCorr := hfac _ hmem
      obtain ⟨v, hv, hvP⟩ := hwP
      have hlP := (hvP 1 L.form (line_homogeneous L)).mpr
        (hv.symm ▸ line_through_point w)
      obtain ⟨⟨p,k⟩, hp, hpP⟩ := (JointGeometry.PlaneCurveLines.line_support C L out
        (restriction_nonzero C hI hd L) hCorr).2 P |>.mp hlP
      have hk := entry_order_positive C L out hCorr _ hp
      have hkP : representsSupport C (.inl (L,p)) P := ⟨irreducible_entry C L out hCorr _ hp, hpP⟩
      have hkw : (n : ℤ) * k ∈ weights := by
        apply List.mem_map.mpr
        refine ⟨(.inl (L,p), (n : ℤ) * k), ?_, by simp [hkP]⟩
        exact List.mem_flatMap.mpr ⟨dataOf (L,n), hmem, List.mem_map.mpr ⟨(p,k), hp, rfl⟩⟩
      rw [← hnD]
      have hnk : (n : ℤ) ≤ (n : ℤ) * k := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ k by omega) (Int.natCast_nonneg n)
      exact hnk.trans (list_weight_le_sum weights _ hkw hnonneg)
    · exact (le_of_not_gt hP).trans (List.sum_nonneg hnonneg)


private theorem code_X_pow (j : ℕ) :
    Polynomial.ofFn (j + 1) (fun i : Fin (j+1) => if i.val = j then (1:ℚ) else 0) =
      Polynomial.X ^ j := by
  rw [← Polynomial.monomial_one_right_eq_X_pow]
  ext i
  by_cases hi : i < j + 1
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hi, Polynomial.coeff_monomial]
    simp [eq_comm]
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi),
      Polynomial.coeff_monomial, ite_eq_right (by omega)]

open private polyAdd polyAdd_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines
open private coefficientConstant coefficientConstant_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05
open private coefficientMul coefficientMul_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_03

open private coefficientPower coefficientPower_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05
open private linearPolynomial linearPolynomial_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines

private def restrictMonomial (L : Line) (e : Fin 3 → ℕ) (c : ℚ) : Polynomial ℚ :=
  coefficientMul (coefficientConstant c)
    (coefficientMul (coefficientPower (Polynomial.ofFn 2 (fun i => if i.val = 1 then 1 else 0))
      (e (L.order 1))) (coefficientPower (linearPolynomial L) (e (L.order 2))))

private theorem restrictMonomial_correct (L : Line) (e : Fin 3 → ℕ) (c : ℚ) :
    restrictMonomial L e c =
      MvPolynomial.aeval (L.param 1 Polynomial.X)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) c) := by
  have hX : Polynomial.ofFn 2 (fun i => if i.val = 1 then (1 : ℚ) else 0) = Polynomial.X := by
    simpa only [pow_one] using (code_X_pow 1)
  rw [restrictMonomial, coefficientMul_eq, coefficientMul_eq, coefficientPower_eq,
    coefficientPower_eq, hX, linearPolynomial_eq, coefficientConstant_eq,
    MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    ← Equiv.prod_comp L.order, Fin.prod_univ_three]
  simp [Line.param, L.order.injective.eq_iff]

/-- Restriction evaluated directly from the finite list of input monomials. -/
def restrictForm (L : Line) : FormCode → Polynomial ℚ
  | [] => coefficientConstant 0
  | (e,c) :: p => polyAdd (restrictMonomial L e c) (restrictForm L p)

theorem restrictForm_correct (L : Line) (p : FormCode) :
    restrictForm L p = MvPolynomial.aeval (L.param 1 Polynomial.X) p.value := by
  induction p with
  | nil => simp [restrictForm, FormCode.value, coefficientConstant_eq]
  | cons m p ih =>
    obtain ⟨e,c⟩ := m
    simp [restrictForm, FormCode.value, polyAdd_eq, restrictMonomial_correct, ih]

open JointGeometry.GEO02.RationalFactorization (factor rationalCode)

private def rawLineEntries (input : InputCode) (L : Line) : List Entry :=
  let p := restrictForm L input.equation
  if hn : p = coefficientConstant 0 then []
  else
    let out := factor (rationalCode p) (by
      simpa [rationalPolynomial_rationalCode, coefficientConstant_eq, Polynomial.C_0] using hn)
    let missing := input.degree - p.natDegree
    out.2.map (fun (g,n) => (some g,n)) ++
      if missing = 0 then [] else [(none, missing)]

private theorem rawLineEntries_eq (input : InputCode) (C : Data ℚ)
    (d : RationalDivisorInput C) (h : RepresentsInput input C d)
    (hI : IsGeometricallyIntegral C) (hd : 2 ≤ C.degree) (L : Line) :
    rawLineEntries input L =
      (runFactorLine C L (restriction_nonzero C hI hd L)).2 := by
  have hr := restrictionValue_eq C L
  have hq : restrictForm L input.equation = restriction C L := by
    rw [restrictForm_correct, h.2.1]
    rfl
  have hn : restrictForm L input.equation ≠ coefficientConstant 0 := by
    rw [hq, coefficientConstant_eq, Polynomial.C_0]
    exact restriction_nonzero C hI hd L
  rw [rawLineEntries, dite_eq_right hn, runFactorLine]
  simp only [h.1, hq, hr]

/-- Collect the signed contributions before removing zero weights. -/
private def signedSupport (input : InputCode) : List (Line × ℕ) × List (SupportCode × ℤ) :=
  let lines := ((mergeSupport (input.divisor.map (fun (v, n) => (Sum.inr v, n)))).filterMap
    positiveEntry).map (fun (w,n) => (lineThrough w,n))
  let hits := lines.flatMap fun (L,n) =>
    (rawLineEntries input L).map fun (p,e) => (Sum.inl (L,p), (n : ℤ) * e)
  (lines, mergeSupport (hits ++ input.divisor.map (fun (v,n) => (Sum.inr v, -n))))

/-- Multiplication on form codes. Repeated monomials are added by the interpretation. -/
def multiplyForms (p q : FormCode) : FormCode :=
  p.flatMap fun (e,c) => q.map fun (f,d) => (e+f,c*d)

theorem multiplyForms_correct (p q : FormCode) : (multiplyForms p q).value = p.value * q.value := by
  induction p with
  | nil => simp [multiplyForms, FormCode.value]
  | cons x xs ih =>
    obtain ⟨e,c⟩ := x
    simp only [multiplyForms, List.flatMap_cons, FormCode.value, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    rw [ih]
    congr 1
    clear ih
    induction q with
    | nil => simp
    | cons y ys ih =>
      obtain ⟨f,d⟩ := y
      simp only [List.map_cons, List.sum_cons, mul_add, MvPolynomial.monomial_mul_monomial, ih]
      have he : Finsupp.equivFunOnFinite.symm (e + f) =
          Finsupp.equivFunOnFinite.symm e + Finsupp.equivFunOnFinite.symm f := by
        ext i
        rfl
      rw [he]

private def oneForm : FormCode := [(0, 1)]

private theorem oneForm_value : oneForm.value = 1 := by
  have h : Finsupp.equivFunOnFinite.symm (0 : Fin 3 → ℕ) = 0 := by
    ext i
    rfl
  simp [oneForm, FormCode.value, h, ← MvPolynomial.C_apply]

private def lineCode (L : Line) : FormCode :=
  [(Pi.single (L.order 2) 1, 1), (Pi.single (L.order 0) 1, -L.a),
    (Pi.single (L.order 1) 1, -L.b)]

private theorem lineCode_value (L : Line) : (lineCode L).value = L.form := by
  have exponent (i : Fin 3) :
      Finsupp.equivFunOnFinite.symm (Pi.single i (1 : ℕ)) = Finsupp.single i 1 := by
    ext j
    simp [Finsupp.single_apply]
  simp [lineCode, FormCode.value, exponent, Line.form,
    ← MvPolynomial.C_mul_X_eq_monomial, sub_eq_add_neg, add_assoc]

private def powerForm (p : FormCode) : ℕ → FormCode
  | 0 => oneForm
  | n + 1 => multiplyForms p (powerForm p n)

private theorem powerForm_value (p : FormCode) (n : ℕ) : (powerForm p n).value = p.value ^ n := by
  induction n with
  | zero => simp [powerForm, oneForm_value]
  | succ n ih => rw [powerForm, multiplyForms_correct, ih, pow_succ']

/-- Encode the homogeneous product of the weighted lines using finite rational arithmetic. -/
def denominatorCode : DenominatorEncoder
  | [] => oneForm
  | (L, n) :: rest => multiplyForms (powerForm (lineCode L) n) (denominatorCode rest)

theorem denominator_code_correct : DenominatorCorrect denominatorCode := by
  intro lines
  induction lines with
  | nil => simpa [denominatorCode] using oneForm_value
  | cons x xs ih =>
    obtain ⟨L, n⟩ := x
    simp [denominatorCode, multiplyForms_correct, powerForm_value, lineCode_value, ih]

private def positiveOrders (l : List (SupportCode × ℤ)) : List (SupportCode × ℤ) :=
  l.filter (fun y => 0 < y.2)

/-- Compute the weighted denominator lines and the strictly positive jet lengths. -/
def rawSupport : RawSupportAlgorithm := fun input =>
  let out := signedSupport input
  (out.1, positiveOrders out.2)

private theorem positiveOrders_weight (C : Data ℚ) (P : ClosedPoint C)
    (l : List (SupportCode × ℤ)) (h : ∀ y ∈ l, 0 ≤ y.2) :
    supportWeight C P (positiveOrders l) = supportWeight C P l := by
  classical
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases ha : 0 < a.2
    · simpa [positiveOrders, List.filter_cons, ha, supportWeight] using
        congrArg ((if representsSupport C a.1 P then a.2 else 0) + ·) ht
    · have hz : a.2 = 0 := le_antisymm (le_of_not_gt ha) (h a List.mem_cons_self)
      simpa [positiveOrders, List.filter_cons, ha, supportWeight, hz] using ht

private theorem supportWeight_eq_zero (C : Data ℚ) (P : ClosedPoint C)
    (l : List (SupportCode × ℤ))
    (h : ∀ y ∈ l, ¬ representsSupport C y.1 P) : supportWeight C P l = 0 := by
  classical
  unfold supportWeight
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨⟨x, m⟩, hx, rfl⟩ := List.mem_map.mp hn
  exact ite_eq_right (h (x, m) hx)

set_option maxHeartbeats 1000000 in
theorem raw_support_correct :
    Specs.JointGeometry.GEO02_D02_05_SupportData.RawSupportCorrect rawSupport denominatorCode := by
  intro C hC hI hd M input d D hi hD
  letI : GeometricallyIntegral (structureMap C) := hI
  letI : IsIntegral (scheme C) := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
  have hl : (signedSupport input).1 = positiveLines C d := by
    simp [signedSupport, hi.2.2, positiveLines, positiveInput, rationalContributions, Function.comp_def]
  let lines := positiveLines C d
  let l := (signedSupport input).2
  have hcompute : l = computeSupport C hI hd lines d := by
    change (signedSupport input).2 = computeSupport C hI hd (positiveLines C d) d
    have he : (signedSupport input).2 = mergeSupport
        ((signedSupport input).1.flatMap (fun (L,n) =>
          (rawLineEntries input L).map fun (p,e) => (Sum.inl (L,p), (n : ℤ) * e)) ++
          input.divisor.map (fun (v,n) => (Sum.inr v, -n))) := rfl
    rw [he, hl, hi.2.2, computeSupport]
    simp only [rawLineEntries_eq input C d hi hI hd, List.map_map, Function.comp_def]
  obtain ⟨hh, hzero, s, H, hs, hn, hH, hdom⟩ :=
    positive_line_denominator C hC hI hd M d D hD
  have hcollected := compute_support_correct C hC hI hd M _ s lines d D H hs hH hD
  rw [← hcompute] at hcollected
  obtain ⟨hv, hp, hw⟩ := hcollected
  have hcoeff (P : ClosedPoint C) (y : SupportCode × ℤ)
      (hy : y ∈ l) (hP : representsSupport C y.1 P) : y.2 = (H - D) P := by
    rw [Finsupp.sub_apply, ← hw P]
    exact (supportWeight_of_matching_entry C P l (List.pairwise_map.mp hp) y hy hP).symm
  have hnonneg (y : SupportCode × ℤ) (hy : y ∈ l) : 0 ≤ y.2 := by
    obtain ⟨P, hP⟩ := hv y hy
    rw [hcoeff P y hy hP, Finsupp.sub_apply]
    exact sub_nonneg.mpr ((le_max_right 0 (D P)).trans (hdom P))
  have hmem (y : SupportCode × ℤ) (hy : y ∈ positiveOrders l) : y ∈ l ∧ 0 < y.2 := by
    simpa [positiveOrders] using hy
  dsimp only [rawSupport]
  rw [hl, denominator_code_correct]
  refine ⟨hh, hzero, s, H, hs, hn, hH, hdom, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun y hy => ⟨hv y (hmem y hy).1, (hmem y hy).2⟩
  · exact List.Pairwise.sublist (List.Sublist.map Prod.fst (List.filter_sublist)) hp
  · intro P
    exact (positiveOrders_weight C P l hnonneg).trans (hw P)
  · exact fun P y hy hP => hcoeff P y (hmem y hy).1 hP
  · intro P
    rw [Finsupp.mem_support_iff]
    constructor
    · intro hP
      by_contra! hnone
      apply hP
      rw [Finsupp.sub_apply, ← hw P, ← positiveOrders_weight C P l hnonneg]
      exact supportWeight_eq_zero C P (positiveOrders l) hnone
    · rintro ⟨y, hy, hP⟩
      rw [← hcoeff P y (hmem y hy).1 hP]
      exact (hmem y hy).2.ne'

theorem support_data : SupportData :=
  ⟨rawSupport, denominatorCode, denominator_code_correct, raw_support_correct⟩

end JointGeometry.GEO02_D02_05_SupportData
