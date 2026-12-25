import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_07_Reduced
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_07_Check
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_07
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Groebner

open MvPolynomial Specs.GEO02.Division
open Specs.JointGeometry.Groebner (ReducedBasisAlgorithms finishedPairQueue)

universe u v

theorem canonicalReducedBasis : Specs.JointGeometry.Groebner.canonicalReducedBasis.{u,v} := by
  intro n K _ m I
  obtain ⟨H, hH⟩ := existsReducedGroebnerBasis m I
  refine ⟨H, hH, fun G hG => reducedGroebnerBasisPerm m I G H hG hH,
    reducedGroebnerBasisMinimalLeaders m I H hH, ?_⟩
  rintro rfl
  exact (reducedGroebnerBasisBot m H).mp hH

namespace CodedReduction

open CodedDivision (divides divides_true leader leader_degree leading denote_leading
  add sub denote_add denote_sub divide divide_correct trace_check)
open private tail_reduction_properties standard_iff_indivisible
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_07_Reduced
open private monic monic_exact from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_07_Check
open private checkSupport checkSupport_true from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_02

variable {n : ℕ} {K : Type u} [Field K] {m : MonomialOrder.{0,v} (Fin n)}
variable (E : EffectiveField K) (c : Comparison m)
local notation "S" => Stored E c.toStorageOrder
local notation "P" => MvPolynomial (Fin n) K

variable (G : List (Stored E c.toStorageOrder))

local notation "V" => G.map (denote (E := E) (o := c.toStorageOrder))
local notation "d" => fun i : Fin G.length => m.degree (denote (G.get i))

private theorem get_value (i : Fin G.length) :
    (V).get (i.cast (List.length_map _).symm) = denote (G.get i) := by
  simp [List.get_eq_getElem]

/-- The first position with each minimal leader survives. -/
private def selected (i : Fin G.length) : Bool :=
  decide (∀ j : Fin G.length,
    divides (leader E c (G.get j)).1 (leader E c (G.get i)).1 = true →
    divides (leader E c (G.get i)).1 (leader E c (G.get j)).1 = true ∧ i ≤ j)

private def indices : List (Fin G.length) :=
  (List.finRange G.length).filter (selected E c G)

private theorem mem_indices (i : Fin G.length) :
    i ∈ indices E c G ↔ ∀ j, d j ≤ d i → d i ≤ d j ∧ i ≤ j := by
  simp [indices, selected, List.mem_finRange, divides_true, leader_degree]

variable {I : Ideal (MvPolynomial (Fin n) K)}

local notation "J" => initialIdeal m I
local notation "MinimalLeader" => fun a =>
  Minimal (fun b : Fin n →₀ ℕ => monomial b (1 : K) ∈ J) a

private theorem monomial_mem_initial_iff (hG : isGroebnerBasis m I V) (a : Fin n →₀ ℕ) :
    monomial a (1 : K) ∈ J ↔ ∃ i : Fin G.length, d i ≤ a := by
  have he : leadingMonomialIdeal m V = J := hG.2
  rw [← he, monomial_mem_leadingMonomialIdeal_iff]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.cast (List.length_map _), ?_⟩
    simpa [List.get_eq_getElem] using hi
  · rintro ⟨i, hi⟩
    exact ⟨i.cast (List.length_map _).symm, by simpa only [get_value] using hi⟩

private theorem selected_minimal (hG : isGroebnerBasis m I V) {i : Fin G.length}
    (hi : i ∈ indices E c G) : MinimalLeader (d i) := by
  refine ⟨(monomial_mem_initial_iff E c G hG _).mpr ⟨i, le_rfl⟩, ?_⟩
  intro a ha hai
  obtain ⟨j, hj⟩ := (monomial_mem_initial_iff E c G hG _).mp ha
  exact (((mem_indices E c G i).mp hi j (hj.trans hai)).1).trans hj

private theorem minimal_selected (hG : isGroebnerBasis m I V) {a : Fin n →₀ ℕ}
    (ha : MinimalLeader a) : ∃ i ∈ indices E c G, d i = a := by
  classical
  obtain ⟨k, hk⟩ := (monomial_mem_initial_iff E c G hG _).mp ha.1
  have hdegree (j : Fin G.length) (hj : d j ≤ a) : d j = a :=
    le_antisymm hj (ha.2 ((monomial_mem_initial_iff E c G hG _).mpr ⟨j, le_rfl⟩) hj)
  let T : Finset (Fin G.length) := Finset.univ.filter (fun j => d j = a)
  have memT (j : Fin G.length) : j ∈ T ↔ d j = a := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have ht : T.Nonempty := ⟨k, (memT k).mpr (hdegree k hk)⟩
  let i := T.min' ht
  have hi : d i = a := (memT i).mp (T.min'_mem ht)
  refine ⟨i, (mem_indices E c G i).mpr ?_, hi⟩
  intro j hj
  have hja := hdegree j (hi ▸ hj)
  exact ⟨by rw [hi, hja], T.min'_le j ((memT j).mpr hja)⟩

private theorem selected_incomparable {i j : Fin G.length}
    (hi : i ∈ indices E c G) (hj : j ∈ indices E c G) (hle : d j ≤ d i) : i = j := by
  obtain ⟨hrev, hij⟩ := (mem_indices E c G i).mp hi j hle
  exact le_antisymm hij ((mem_indices E c G j).mp hj i hrev).2

/-- Reduce the tail of a monic polynomial and put its leading term back. -/
private def reduceTail (hG : ∀ g ∈ G, denote g ≠ 0) (g : S) : S :=
  let l := leading E c g
  add E c l (divide E c G (sub E c g l) hG).2.2

private theorem reduceTail_trace (hG : ∀ g ∈ G, denote g ≠ 0) (g : S)
    (hm : m.leadingCoeff (denote g) = 1) :
    ∃ (states : List (DivisionState P (V).length)) (q : Fin (V).length → P) (r : P),
      isDivisionTrace m V (denote g - leadingMonomial m (denote g)) states q r ∧
      denote (reduceTail E c G hG g) = leadingMonomial m (denote g) + r := by
  let l := leading E c g
  let f := sub E c g l
  let out := divide E c G f hG
  have h := (divide_correct E c G f hG).1
  have ht := (trace_check E c G f out.1 out.2.1 out.2.2).mp h
  have hl : denote l = leadingMonomial m (denote g) := by
    rw [show l = leading E c g from rfl, denote_leading, MonomialOrder.leadingTerm, hm]
    rfl
  have hf : denote f = denote g - leadingMonomial m (denote g) := by
    change denote (sub E c g l) = _
    rw [denote_sub, hl]
  refine ⟨_, _, denote out.2.2, hf ▸ ht, ?_⟩
  change denote (add E c l out.2.2) = _
  rw [denote_add, hl]

private theorem reduceTail_correct (hG : isGroebnerBasis m I V)
    (hg0 : ∀ g ∈ G, denote g ≠ 0) (g : S) (hg : g ∈ G)
    (hm : m.leadingCoeff (denote g) = 1) :
    let p := denote (reduceTail E c G hg0 g)
    p ∈ I ∧ m.degree p = m.degree (denote g) ∧ m.leadingCoeff p = 1 ∧
      hasStandardSupport (K := K) J (p - m.leadingTerm p) := by
  obtain ⟨states, q, r, ht, hp⟩ := reduceTail_trace E c G hg0 g hm
  have ht' : isDivisionTrace m V
      (C (m.leadingCoeff (denote g))⁻¹ * denote g - leadingMonomial m (denote g)) states q r := by
    simpa [hm] using ht
  rw [show denote (reduceTail E c G hg0 g) = _ from hp]
  exact tail_reduction_properties m I hG (List.mem_map_of_mem hg) ht'

private def reduce (hg0 : ∀ g ∈ G, denote g ≠ 0) : List S :=
  (indices E c G).map fun i => reduceTail E c G hg0 (G.get i)

private theorem reduce_correct (hG : isGroebnerBasis m I V)
    (hg0 : ∀ g ∈ G, denote g ≠ 0) (hm : ∀ g ∈ G, m.leadingCoeff (denote g) = 1) :
    isReducedGroebnerBasis m I ((reduce E c G hg0).map denote) := by
  let L := indices E c G
  let p (i : Fin G.length) := denote (reduceTail E c G hg0 (G.get i))
  let H := L.map p
  change isReducedGroebnerBasis m I ((reduce E c G hg0).map denote)
  rw [show (reduce E c G hg0).map denote = H from List.map_map]
  have props (i : Fin G.length) := reduceTail_correct E c G hG hg0 (G.get i)
    (G.get_mem i) (hm _ (G.get_mem i))
  have lead (i : Fin G.length) : m.degree (p i) = d i := (props i).2.1
  have hmem {h : P} : h ∈ H ↔ ∃ i ∈ L, p i = h := List.mem_map
  have entry (i : Fin H.length) :
      H.get i = p (L.get (i.cast (List.length_map _))) := by
    simp [H, List.get_eq_getElem]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨i, _, rfl⟩ := hmem.mp hh
    exact ⟨MonomialOrder.Monic.ne_zero (m := m) (props i).2.2.1, (props i).1⟩
  · obtain ⟨B, hB⟩ := existsReducedGroebnerBasis m I
    have sameLeaders (a : Fin n →₀ ℕ) :
        (∃ h ∈ H, m.degree h = a) ↔ ∃ b ∈ B, m.degree b = a := by
      rw [reducedGroebnerBasisMinimalLeaders m I B hB]
      constructor
      · rintro ⟨h, hh, rfl⟩
        obtain ⟨i, hi, rfl⟩ := hmem.mp hh
        rw [lead]
        exact selected_minimal E c G hG hi
      · intro ha
        obtain ⟨i, hi, hea⟩ := minimal_selected E c G hG ha
        exact ⟨p i, hmem.mpr ⟨i, hi, rfl⟩, (lead i).trans hea⟩
    have sameRange :
        Set.range (fun i : Fin H.length => leadingMonomial m (H.get i)) =
          Set.range (fun i : Fin B.length => leadingMonomial m (B.get i)) := by
      apply Set.ext
      intro t
      change (∃ i : Fin H.length, monomial (m.degree (H.get i)) (1 : K) = t) ↔
        (∃ i : Fin B.length, monomial (m.degree (B.get i)) (1 : K) = t)
      constructor <;> rintro ⟨i, rfl⟩
      · obtain ⟨b, hb, he⟩ := (sameLeaders _).mp ⟨_, H.get_mem i, rfl⟩
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
        exact ⟨j, by rw [he]⟩
      · obtain ⟨h, hh, he⟩ := (sameLeaders _).mpr ⟨_, B.get_mem i, rfl⟩
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hh
        exact ⟨j, by rw [he]⟩
    change Ideal.span (Set.range fun i : Fin H.length => leadingMonomial m (H.get i)) = J
    rw [sameRange]
    exact hB.1.2
  · intro h hh
    obtain ⟨i, _, rfl⟩ := hmem.mp hh
    exact (props i).2.2.1
  · intro i j hne hle
    rw [entry, entry, lead, lead] at hle
    have he := selected_incomparable E c G (L.get_mem _) (L.get_mem _) hle
    have hn : L.Nodup := (List.nodup_finRange _).filter _
    exact hne (Fin.ext (congrArg (fun k : Fin L.length => k.val) (hn.injective_get he)))
  · intro h hh
    obtain ⟨i, _, rfl⟩ := hmem.mp hh
    exact (props i).2.2.2

private def checkLeaders : Bool :=
  decide (∀ i j : Fin G.length, i ≠ j →
    divides (leader E c (G.get j)).1 (leader E c (G.get i)).1 = false)

private theorem checkLeaders_exact :
    checkLeaders E c G = true ↔
      ∀ i j : Fin (V).length, i ≠ j → ¬ m.degree ((V).get j) ≤ m.degree ((V).get i) := by
  simp only [checkLeaders, decide_eq_true_eq, Bool.eq_false_iff]
  let e := Fin.castOrderIso (List.length_map (denote (E := E) (o := c.toStorageOrder))
    (as := G))
  constructor
  · intro h i j hij
    have hne : e i ≠ e j := fun he => hij (e.injective he)
    simpa [e, List.get_eq_getElem, divides_true, leader_degree] using h (e i) (e j) hne
  · intro h i j hij
    have hne : e.symm i ≠ e.symm j := fun he => hij (e.symm.injective he)
    simpa [e, List.get_eq_getElem, divides_true, leader_degree] using h (e.symm i) (e.symm j) hne

private def checkReduced : Bool :=
  checkLeaders E c G &&
    G.all (fun g => monic E c g && checkSupport E c G (sub E c g (leading E c g)))

private theorem checkReduced_exact (hG : isGroebnerBasis m I V) :
    checkReduced E c G = true ↔ isReducedGroebnerBasis m I V := by
  simp only [checkReduced, Bool.and_eq_true, checkLeaders_exact, List.all_eq_true,
    monic_exact, checkSupport_true, denote_sub, denote_leading]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hG, ?_, hl, ?_⟩
    · intro g hg
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
      exact (h s hs).1
    · intro g hg
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
      exact (standard_iff_indivisible m I hG _).mpr (h s hs).2
  · intro h
    refine ⟨h.2.2.1, fun g hg => ⟨h.2.1 _ (List.mem_map_of_mem hg), ?_⟩⟩
    exact (standard_iff_indivisible m I hG _).mp (h.2.2.2 _ (List.mem_map_of_mem hg))

private theorem stored_nonzero (hG : isGroebnerBasis m I V) :
    ∀ g ∈ G, denote g ≠ 0 :=
  fun _ hg => (hG.1 _ (List.mem_map_of_mem hg)).1

private def construct (F : List S) :=
  let out := buchberger E c F
  (out.val, reduce E c out.val.entries (stored_nonzero E c out.val.entries out.property.2.2.2))

private theorem finished_monic (F : List S)
    (queue : Specs.JointGeometry.Groebner.StoredPairQueue m E c F.length)
    (h : finishedPairQueue m (queue.denote (F := F))) :
    ∀ g ∈ queue.entries, m.leadingCoeff (denote g) = 1 := by
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
  have hc := (h.2.1.1 (i.cast (List.length_map _).symm)).1
  change m.leadingCoeff ((queue.entries.map denote).get (i.cast (List.length_map _).symm)) = 1 at hc
  rwa [get_value] at hc

private theorem construct_correct (F : List S) :
    let (queue, H) := construct E c F
    let G := queue.entries.map denote
    let I : Ideal P := Ideal.span {p | p ∈ F.map denote}
    Relation.ReflTransGen (Specs.JointGeometry.Groebner.divisionQueueStep m)
      (Specs.JointGeometry.Groebner.initialPairQueueValue m (F.map denote))
      (queue.denote (F := F)) ∧
    finishedPairQueue m (queue.denote (F := F)) ∧
    isReducedGroebnerBasis m I (H.map denote) ∧
    ∀ h ∈ H.map denote, ∃ g ∈ G,
      Minimal (fun a => monomial a (1 : K) ∈ initialIdeal m I) (m.degree g) ∧
      ∃ (states : List (DivisionState P G.length)) (q : Fin G.length → P) (r : P),
        isDivisionTrace m G (g - leadingMonomial m g) states q r ∧
        h = leadingMonomial m g + r := by
  let out := buchberger E c F
  let G := out.val.entries
  have hG : isGroebnerBasis m (Ideal.span {p | p ∈ F.map denote}) (G.map denote) :=
    out.property.2.2.2
  let hg0 := stored_nonzero E c G hG
  have hm := finished_monic E c F out.val out.property.2
  refine ⟨out.property.1, out.property.2, reduce_correct E c G hG hg0 hm, ?_⟩
  intro h hh
  change h ∈ (reduce E c G hg0).map denote at hh
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hh
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  exact ⟨denote (G.get i), List.mem_map_of_mem (G.get_mem i),
    selected_minimal E c G hG hi, reduceTail_trace E c G hg0 _ (hm _ (G.get_mem i))⟩

def algorithms : ReducedBasisAlgorithms E c where
  construct := construct E c
  construct_correct := construct_correct E c
  basisCheck := BasisCheck.algorithms E c
  checkReduced := checkReduced E c
  checkReduced_exact := fun _ _ => checkReduced_exact E c _

end CodedReduction

theorem effectiveReducedBasis : Specs.JointGeometry.Groebner.effectiveReducedBasis.{u,v} := by
  intro n K _ m E c
  exact ⟨CodedReduction.algorithms E c⟩

end JointGeometry.Groebner
