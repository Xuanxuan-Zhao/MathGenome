import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.OrbitChain
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Words
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Coarse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.OrbitWords
import Mathlib.Tactic.Linarith
import Batteries.Tactic.OpenPrivate

open scoped NNReal

namespace Geo05.OrbitWords

open private dist_inv_mul_smul from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.OrbitChain

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
  [IsIsometricSMul G X]

/-- Read a list of generators as a signed word with only positive letters. -/
private theorem exists_signed_word {S : Set G} (hS : Subgroup.closure S = ⊤)
    (w : List G) (hw : ∀ s ∈ w, s ∈ S) :
    ∃ l : List (S × Bool), l.length = w.length ∧
      (Group.Generators.ofSet hS).wordProd l = w.prod := by
  induction w with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons s w ih =>
      obtain ⟨l, hl, hprod⟩ := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
      refine ⟨(⟨s, hw s (List.mem_cons_self)⟩, true) :: l, ?_, ?_⟩
      · simp [hl]
      · rw [Group.Generators.wordProd_cons, hprod]
        rfl

private theorem displacement_mul_le (o : X) (a b : G) :
    dist o ((a * b) • o) ≤ dist o (a • o) + dist o (b • o) := by
  simpa only [mul_smul, dist_smul] using
    dist_triangle o (a • o) ((a * b) • o)

/-- Each signed letter in the short displacement set contributes at most one
copy of the displacement radius. -/
private theorem signed_word_displacement_le (o : X) (R : ℝ≥0)
    (hS : Subgroup.closure (displacementSet G o (2 * R + 1)) = ⊤)
    (l : List (displacementSet G o (2 * R + 1) × Bool)) :
    dist o ((Group.Generators.ofSet hS).wordProd l • o) ≤
      (2 * (R : ℝ) + 1) * (l.length : ℝ) := by
  induction l with
  | nil => simp
  | cons letter l ih =>
      obtain ⟨s, b⟩ := letter
      rw [Group.Generators.wordProd_cons, Group.Generators.ofSet_val,
        List.length_cons, Nat.cast_succ, mul_add, mul_one]
      have hs : cond b (s : G) (s : G)⁻¹ ∈ displacementSet G o (2 * R + 1) := by
        cases b
        · exact OrbitChain.shortDisplacement_inv o R (s : G) s.property
        · exact s.property
      change dist o (cond b (s : G) (s : G)⁻¹ • o) ≤ (↑(2 * R + 1 : ℝ≥0) : ℝ) at hs
      push_cast at hs
      exact (displacement_mul_le o _ _).trans ((add_le_add hs ih).trans_eq (add_comm _ _))

/-- For the short displacement generating set, the orbit map satisfies the
Švarc–Milnor distance bounds and is a quasi-isometry. -/
theorem orbitWordQuasiIsometry (o : X) (R : ℝ≥0) (hgeo : Geodesic X)
    (hnet : IsOrbitNet G o R) (hfinite : HasFiniteDisplacements G o) :
    let S := displacementSet G o (2 * R + 1)
    S.Finite ∧ Group.FG G ∧
      ∃ hS : Subgroup.closure S = ⊤,
        (∀ g h : G, wordDist hS g h - 1 ≤ dist (g • o) (h • o) ∧
          dist (g • o) (h • o) ≤ (2 * (R : ℝ) + 1) * wordDist hS g h) ∧
        (letI : NormedGroup G := wordNormedGroup hS
         IsQuasiIsometry (fun g : G => g • o)) := by
  dsimp only
  have hS := OrbitChain.shortDisplacement_closure o R hgeo hnet
  have hSf := hfinite (2 * R + 1)
  refine ⟨hSf, Group.fg_iff.mpr ⟨_, hS, hSf⟩, hS, ?_⟩
  have hbounds (g h : G) :
      wordDist hS g h - 1 ≤ dist (g • o) (h • o) ∧
        dist (g • o) (h • o) ≤ (2 * (R : ℝ) + 1) * wordDist hS g h := by
    rw [← dist_inv_mul_smul o g h]
    let P := Group.Generators.ofSet hS
    change (P.wordLength (g⁻¹ * h) : ℝ) - 1 ≤ dist o ((g⁻¹ * h) • o) ∧
      dist o ((g⁻¹ * h) • o) ≤ (2 * (R : ℝ) + 1) * (P.wordLength (g⁻¹ * h) : ℝ)
    constructor
    · obtain ⟨w, hw, hprod, hlen⟩ := OrbitChain.exists_short_word o R hgeo hnet (g⁻¹ * h)
      obtain ⟨l, hl, hword⟩ := exists_signed_word hS w hw
      have hshort : P.wordLength (g⁻¹ * h) ≤ w.length :=
        (P.wordLength_le_iff _).mpr ⟨l, hl.le, hword.trans hprod⟩
      have hreal : (P.wordLength (g⁻¹ * h) : ℝ) ≤ (w.length : ℝ) := by
        exact_mod_cast hshort
      exact sub_le_iff_le_add.mpr (hreal.trans hlen)
    · obtain ⟨l, hl, hprod⟩ := P.exists_isGeodesic (g⁻¹ * h)
      have hlen := hl.eq
      rw [hprod] at hlen
      rw [hlen, ← hprod]
      exact signed_word_displacement_le o R hS l
  refine ⟨hbounds, ?_⟩
  let : NormedGroup G := wordNormedGroup hS
  constructor
  · let C : ℝ := 2 * (R : ℝ) + 1
    have hC : 1 ≤ C := by linarith [R.coe_nonneg]
    refine ⟨C, 1, hC, zero_le_one, fun g h => ?_⟩
    have hpair := hbounds g h
    rw [dist_wordNormedGroup hS g h]
    constructor
    · have hscaled := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hC)
        (dist_nonneg (x := g) (y := h))
      rw [dist_wordNormedGroup hS g h, one_mul] at hscaled
      exact (sub_le_sub_right hscaled 1).trans hpair.1
    · exact hpair.2.trans (le_add_of_nonneg_right zero_le_one)
  · apply isCoarselySurjective_iff.mpr
    refine ⟨R, fun y => ?_⟩
    obtain ⟨x, hx, hdist⟩ := isDenseWithin_iff.mp hnet.2 y (Set.mem_univ y)
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hx
    exact ⟨a, by simpa only [dist_comm] using hdist⟩

end Geo05.OrbitWords
