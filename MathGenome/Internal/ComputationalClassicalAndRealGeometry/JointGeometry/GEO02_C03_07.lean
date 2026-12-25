import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_07
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_07_Frontier
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_07_Complement
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_03

namespace JointGeometry.FGLM

open Frontier Specs.GEO02.FGLMDefs Specs.GEO02.FGLMConversion
open scoped BigOperators
open MvPolynomial

universe u v

variable {K : Type u} [Field K] {n D : ℕ} {E : EffectiveField K}
variable {order : MonomialOrder.{0,v} (Fin n)}

local notation "P" => MvPolynomial (Fin n) K

private theorem trace_to_transGen {data : CodedInput E n D}
    {s t : WorkState E n D} {history cost}
    (h : Trace (order := order) data s history cost t) :
    _root_.Relation.ReflTransGen (fun before after : State K n D =>
      ∃ outcome : TestOutcome K n before.accepted.length,
        stepValue (data.interpret order) before outcome after) s.state t.state := by
  induction h with
  | nil => exact .refl
  | cons hs _ ih =>
    obtain ⟨_, _, _, outcome, hstep, _⟩ := hs
    exact ih.head ⟨outcome, hstep⟩

/-- Independent accepted columns forbid any nonzero ideal element supported on them. -/
private theorem zero_of_accepted_support {I : Ideal P}
    {coordinates : (P ⧸ I) ≃ₗ[K] Column K D} {s : State K n D}
    (hli : LinearIndependent K (fun i : Fin s.accepted.length =>
      (s.accepted.get i).coordinates))
    (hcols : ∀ a ∈ s.accepted, a.coordinates = quotientColumn I coordinates a.monomial)
    {f : P} (hf : f ∈ I)
    (hsupport : ∀ a ∈ f.support, ∃ b ∈ s.accepted, b.monomial = a) : f = 0 := by
  classical
  have find (a : ↥f.support) : ∃ i : Fin s.accepted.length,
      (s.accepted.get i).monomial = a := by
    obtain ⟨b, hb, he⟩ := hsupport a a.2
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
    exact ⟨i, (congrArg Accepted.monomial hi).trans he⟩
  choose index hindex using find
  have hinj : Function.Injective index := by
    intro a b h
    apply Subtype.ext
    rw [← hindex a, ← hindex b, h]
  have hli' : LinearIndependent K (fun a : ↥f.support => quotientColumn I coordinates a) := by
    convert hli.comp index hinj using 1
    funext a
    exact ((hcols _ (List.get_mem _ _)).trans
      (congrArg (quotientColumn I coordinates) (hindex a))).symm
  have hsum : (∑ a : ↥f.support, f.coeff a • quotientColumn I coordinates a) = 0 := by
    have expand : (∑ a : ↥f.support, f.coeff a • (monomial (↑a) 1 : P)) = f := by
      simp only [smul_monomial, smul_eq_mul, mul_one]
      exact (Finset.sum_coe_sort f.support (fun a => monomial a (f.coeff a))).trans
        (support_sum_monomial_coeff f)
    let linear : P →ₗ[K] Column K D :=
      coordinates.toLinearMap.comp (Ideal.Quotient.mkₐ K I).toLinearMap
    have hzero : linear f = 0 := by
      change coordinates (Ideal.Quotient.mk I f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    calc
      _ = ∑ a : ↥f.support, linear (f.coeff a • (monomial ↑a 1 : P)) := by
        simp only [map_smul]
        rfl
      _ = linear _ := (map_sum linear _ _).symm
      _ = 0 := (congrArg linear expand).trans hzero
  apply MvPolynomial.ext
  intro a
  change f.coeff a = 0
  by_cases ha : a ∈ f.support
  · exact Fintype.linearIndependent_iff.mp hli' _ hsum ⟨a, ha⟩
  · exact notMem_support_iff.mp ha

private theorem tail_coeff_zero {a : Monomial n} (tail : List (Monomial n × K))
    (h : ∀ p ∈ tail, p.1 ≠ a) :
    (tail.map (fun p => (monomial p.1 p.2 : P))).sum.coeff a = 0 := by
  induction tail with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp [coeff_monomial, hp, ht]

private theorem head_at {s : State K n D} {I : Ideal P}
    (hrel : RelationsCorrect order I s) (i : Fin s.relations.length) :
    order.degree (polynomialValue (s.relations.get i)) = (s.relations.get i).head :=
  (hrel _ (List.get_mem _ _)).2.1

private theorem reduced_of_completed {I : Ideal P}
    {coordinates : (P ⧸ I) ≃ₗ[K] Column K D} {s : State K n D}
    (hli : LinearIndependent K (fun i : Fin s.accepted.length =>
      (s.accepted.get i).coordinates))
    (hcols : ∀ a ∈ s.accepted, a.coordinates = quotientColumn I coordinates a.monomial)
    (hrel : RelationsCorrect order I s)
    (hcompl : ∀ a : Monomial n, (∃ b ∈ s.accepted, b.monomial = a) ↔
      ∀ g ∈ s.relations, ¬ g.head ≤ a)
    (hheads : s.relations.Pairwise (fun g h => ¬ g.head ≤ h.head ∧ ¬ h.head ≤ g.head)) :
    Groebner.isReducedGroebnerBasis order I (s.relations.map polynomialValue) := by
  classical
  let G := s.relations.map polynomialValue
  have hg (g : P) (h : g ∈ G) : g ≠ 0 ∧ g ∈ I := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    have hc := hrel b hb
    refine ⟨?_, hc.1⟩
    intro hz
    simpa [MonomialOrder.Monic, hz] using hc.2.2.1
  have hlen : G.length = s.relations.length := List.length_map _
  have degree_get (i : Fin G.length) :
      order.degree (G.get i) = (s.relations.get (i.cast hlen)).head := by
    simpa only [G, List.get_eq_getElem, List.getElem_map, Fin.val_cast] using
      head_at hrel (i.cast hlen)
  have hGB : Groebner.isGroebnerBasis order I G := by
    apply (Groebner.isGroebnerBasis_iff_zeroRemainder order I G hg).mpr
    intro f hf states q r ht
    obtain ⟨he, hr, _⟩ := Groebner.divisionTraceCorrect order G ht
    have hsum : (∑ i : Fin G.length, q i * G.get i) ∈ I :=
      Submodule.sum_mem I fun i _ => I.mul_mem_left _ (hg _ (List.get_mem _ _)).2
    have hri : r ∈ I := by
      have h := I.sub_mem hf hsum
      rwa [he, add_sub_cancel_left] at h
    apply zero_of_accepted_support hli hcols hri
    intro a ha
    apply (hcompl a).mpr
    intro g hmem
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have h := hr a ha (i.cast hlen.symm)
    simpa only [degree_get, Fin.cast_cast, Fin.cast_refl, id_eq, hi] using h
  refine ⟨hGB, ?_, ?_, ?_⟩
  · intro g h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact (hrel b hb).2.2.1
  · intro i j hij
    rw [degree_get, degree_get]
    have hij' : i.cast hlen ≠
        j.cast hlen := fun h => hij (Fin.cast_injective _ h)
    rcases lt_or_gt_of_ne hij' with h | h
    · exact (List.pairwise_iff_get.mp hheads _ _ h).2
    · exact (List.pairwise_iff_get.mp hheads _ _ h).1
  · intro g h a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    obtain ⟨_, hdegree, hmonic, htail⟩ := hrel b hb
    have he : polynomialValue b - order.leadingTerm (polynomialValue b) =
        -(b.tail.map fun p => (monomial p.1 p.2 : P)).sum := by
      change order.leadingCoeff (polynomialValue b) = 1 at hmonic
      rw [MonomialOrder.leadingTerm, hdegree, hmonic, polynomialValue]
      abel
    have hacc : ∃ c ∈ s.accepted, c.monomial = a := by
      by_contra hn
      have hzero := tail_coeff_zero b.tail (a := a) fun p hp hpa => by
        obtain ⟨c, hc, hcp⟩ := (htail p hp).2
        exact hn ⟨c, hc, hcp.trans hpa⟩
      simp [he, mem_support_iff, hzero] at ha
    rw [← hGB.2]
    intro hm
    obtain ⟨i, hi⟩ := (Groebner.monomial_mem_leadingMonomialIdeal_iff order G a).mp hm
    rw [degree_get] at hi
    exact (hcompl a).mp hacc _ (List.get_mem _ _) hi

private theorem unit_of_no_acceptances {I : Ideal P} {s : State K n D}
    (hrel : RelationsCorrect order I s)
    (hcompl : ∀ a : Monomial n, (∃ b ∈ s.accepted, b.monomial = a) ↔
      ∀ g ∈ s.relations, ¬ g.head ≤ a)
    (hheads : s.relations.Pairwise (fun g h => ¬ g.head ≤ h.head ∧ ¬ h.head ≤ g.head))
    (hempty : s.accepted = []) :
    s.relations.map polynomialValue = [1] := by
  classical
  have hex : ∃ g ∈ s.relations, g.head ≤ 0 := by
    by_contra! hn
    simpa [hempty] using (hcompl 0).mpr hn
  obtain ⟨g, hg, hg0⟩ := hex
  have hzero : g.head = 0 := le_antisymm hg0 zero_le
  have hsingle : s.relations = [g] := by
    cases hls : s.relations with
    | nil => simp [hls] at hg
    | cons b bs =>
      rw [hls, List.pairwise_cons] at hheads
      rw [hls, List.mem_cons] at hg
      rcases hg with rfl | hg
      · have hb : bs = [] := by
          cases bs with
          | nil => rfl
          | cons a as =>
            have hh := (hheads.1 a (by simp)).1
            exact (hh (by rw [hzero]; exact zero_le)).elim
        simp [hb]
      · have hh := (hheads.1 g hg).2
        exact (hh (by rw [hzero]; exact zero_le)).elim
  have ht : g.tail = [] := by
    cases he : g.tail with
    | nil => rfl
    | cons p ps =>
      obtain ⟨b, hb, _⟩ := ((hrel g (by simp [hsingle])).2.2.2 p (by simp [he])).2
      simp [hempty] at hb
  simp [hsingle, polynomialValue, hzero, ht]

/-- Execute FGLM on the given coded unit vector and multiplication matrices. -/
def convert (cmp : OrderComparison order) (data : CodedInput E n D) :
    CompletedRun order data :=
  Frontier.run cmp data

/-- On correct quotient data, the computed basis is reduced and the test budget holds. -/
theorem convert_correct (cmp : OrderComparison order) (data : CodedInput E n D) :
    CorrectResult (convert cmp data) := by
  intro I coordinates hq
  let result := convert cmp data
  have hcorrect := Frontier.run_result_correct cmp data I coordinates hq
  change leastFirstValue order result.1.2.1 ∧ _ at hcorrect
  obtain ⟨_, _, hli, hcols, hrel, hrank, hbudget⟩ := hcorrect
  have htrace := trace_to_transGen result.2.1
  obtain ⟨hcompl, hheads⟩ := completedRunComplement htrace result.2.2
  refine ⟨hbudget.trans (Nat.add_le_add_left (Nat.mul_le_mul_left n hrank) 1),
    reduced_of_completed hli hcols hrel hcompl hheads, ?_⟩
  intro hD
  exact unit_of_no_acceptances hrel hcompl hheads
    (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hD ▸ hrank)))

/-- A single executable conversion meets the correctness and arithmetic bounds. -/
theorem conversion_correct : conversionSpec.{u,v} := by
  obtain ⟨C, hC⟩ := Frontier.cost_bound.{u,v}
  refine ⟨C, @convert, ?_⟩
  intro K _ n D E order cmp data
  exact ⟨hC data (convert cmp data).2.1, convert_correct cmp data⟩

end JointGeometry.FGLM
