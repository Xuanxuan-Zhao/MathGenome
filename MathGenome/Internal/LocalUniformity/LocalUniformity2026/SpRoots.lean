import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRoots
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.EdgeError
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpMatch

namespace LocalUniformity.SpRoots

open SpRecordsSpec SpRelationSpec SpMatchSpec SpExpandSpec SpReachSpec SpSupportSpec
open SpRootsSpec GridDSpec Finset Filter
open FilteredNilmanifold (dilate)
open scoped Classical BigOperators

noncomputable section

open private diameter_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam
open private obstruction_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpecifiedRoot

private theorem comparison_mono {N : NilpotentLieGroup} {k d : ℕ}
    {F : FilteredLieGroup N k} {V : Type*} {W : WindowFamily F V}
    {b : Module.Basis (Fin d) ℝ N.Algebra} {Λ : Subgroup N.G}
    {T D D' : ℝ} {a c : V × ℕ} {e g : ℝ → N.G}
    (hT : 0 < T) (h : D ≤ D') (hc : Comparison W b Λ T D a c e g) :
    Comparison W b Λ T D' a c e g :=
  ⟨hc.1, hc.2.1, hc.2.2.1.trans (mul_le_mul_of_nonneg_right h hT.le),
    hc.2.2.2.1, hc.2.2.2.2.1, diameter_mono h hc.2.2.2.2.2.1,
    diameter_mono h hc.2.2.2.2.2.2⟩

private theorem cluster_mono {N : NilpotentLieGroup} {k d : ℕ}
    {F : FilteredLieGroup N k} {V : Type*} {W : WindowFamily F V}
    {b : Module.Basis (Fin d) ℝ N.Algebra} {Λ : Subgroup N.G}
    {T D D' : ℝ} {A : Finset (V × ℕ)} (h : D ≤ D') (hc : IsCluster W b Λ T D A) :
    IsCluster W b Λ T D' A :=
  ⟨hc.1.trans h, fun a ha c hc' => Diam.relatedMono W b Λ T D D' a c h (hc.2 a ha c hc')⟩

private theorem member_regularUnion {N : NilpotentLieGroup} {k d : ℕ}
    {X : FilteredNilmanifold N k} {V E : Type*} [Fintype V] [Fintype E]
    {C : PositionBounds} {G : ComparisonGraph X d V E C} {U : Finset V}
    {ζ D : ℝ} {a : V × ℕ} {F : Finset (V × ℕ)}
    (hF : F ∈ eligible G U ζ D) (ha : a ∈ F) :
    F ⊆ regularUnion G U ζ D a :=
  fun _ hx => mem_biUnion.mpr ⟨F, mem_filter.mpr ⟨hF, ha⟩, hx⟩

private theorem regularUnion_subset {N : NilpotentLieGroup} {k d : ℕ}
    {X : FilteredNilmanifold N k} {V E : Type*} [Fintype V] [Fintype E]
    {C : PositionBounds} {G : ComparisonGraph X d V E C} {U : Finset V}
    {ζ D : ℝ} {a : V × ℕ} :
    regularUnion G U ζ D a ⊆ members G U := by
  intro x hx
  obtain ⟨F, hF, hxF⟩ := mem_biUnion.mp hx
  exact mem_powerset.mp (mem_filter.mp (mem_filter.mp hF).1).1 hxF

private theorem reached_regular {V E : Type*} [Fintype E]
    (I : Incidence V E) (U A : Finset V) (R : Finset E) (regular : V → Prop)
    (hA : ∀ a ∈ A, regular a) (hR : ∀ e ∈ R, regular (I.dst e)) :
    ∀ j a, a ∈ reached I U R A j → regular a := by
  intro j
  induction j with
  | zero => exact hA
  | succ j ih =>
    intro a ha
    rw [reached] at ha
    rcases mem_union.mp ha with h | h
    · exact ih a h
    · obtain ⟨e, he, _, rfl⟩ := (mem_filter.mp h).2
      exact hR e he

private theorem card_bound_by_fibers {A B : Type*} [DecidableEq B] (s : Finset A) (t : Finset B)
    (f : A → B) (M : ℝ) (hm : ∀ a ∈ s, f a ∈ t)
    (hf : ∀ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ M) :
    (s.card : ℝ) ≤ t.card * M := by
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  exact (sum_le_sum hf).trans_eq (by simp)

section Records
universe u v w z

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
  (G : ComparisonGraph X d V E C)

private theorem record_q_mem (e : E) : G.incidence.q e ∈ bandPrimes G.T := by
  unfold bandPrimes
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (G.comparison e).2.1.2.2),
    (G.comparison e).2.1⟩

/-- Reversal bounds each fiber with terminal vertex and both ordered labels fixed. -/
private theorem records_by_terminal (R : Finset E) (U : Finset V)
    (pSet : V → Finset ℕ) (M : ℝ) (hM : ∀ a ∈ U, ((pSet a).card : ℝ) ≤ M)
    (hR : ∀ e ∈ R, G.incidence.dst e ∈ U ∧ G.incidence.p e ∈ pSet (G.incidence.dst e)) :
    (R.card : ℝ) ≤ (U.card : ℝ) * (M * (primeCount G.T : ℝ) * (G.J₀ : ℝ)) := by
  rw [mul_assoc M]
  apply card_bound_by_fibers R U G.incidence.dst (M * ((primeCount G.T : ℝ) * G.J₀)) (fun e he => (hR e he).1)
  intro a ha
  let S := R.filter fun e => G.incidence.dst e = a
  have bound : (S.card : ℝ) ≤ (pSet a).card * ((primeCount G.T : ℝ) * (G.J₀ : ℝ)) := by
    apply card_bound_by_fibers S (pSet a) G.incidence.p _
    · intro e he
      have ⟨heR, hea⟩ := mem_filter.mp he
      simpa only [hea] using (hR e heR).2
    · intro p hp
      let Q := S.filter fun e => G.incidence.p e = p
      unfold primeCount
      change (Q.card : ℝ) ≤ ((bandPrimes G.T).card : ℝ) * (G.J₀ : ℝ)
      apply card_bound_by_fibers Q (bandPrimes G.T) G.incidence.q (G.J₀ : ℝ)
        (fun e _ => record_q_mem G e)
      intro q hq
      let F := Q.filter fun e => G.incidence.q e = q
      have hf : F.image G.incidence.reverse ⊆
          univ.filter (fun e => G.incidence.src e = a ∧
            G.incidence.p e = q ∧ G.incidence.q e = p) := by
        intro e he
        obtain ⟨f, hf, rfl⟩ := mem_image.mp he
        obtain ⟨hfQ, hfq⟩ := mem_filter.mp hf
        obtain ⟨hfS, hfp⟩ := mem_filter.mp hfQ
        have hfa := (mem_filter.mp hfS).2
        simp [G.incidence.reverse_src, G.incidence.reverse_p, G.incidence.reverse_q,
          hfa, hfp, hfq]
      have hcard := (card_le_card hf).trans (G.multiplicity_le a q p)
      rw [card_image_of_injective _ G.incidence.reverse_involutive.injective] at hcard
      exact_mod_cast hcard
  exact bound.trans (mul_le_mul_of_nonneg_right (hM a ha) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

/-- Remove the exceptional records and the records meeting an unassigned vertex,
including both orientations. -/
private theorem two_sided_deletions (fine bad : Finset E) (U A : Finset V)
    (hF : fine ⊆ recordsBetween G.incidence U U)
    (hRev : ∀ e ∈ fine, G.incidence.reverse e ∈ fine) :
    ∃ retained ⊆ fine,
      (∀ e ∈ retained, G.incidence.reverse e ∈ retained) ∧
      (∀ e ∈ retained, e ∉ bad ∧ G.incidence.src e ∈ A ∧ G.incidence.dst e ∈ A) ∧
      (fine.card : ℝ) - retained.card ≤
        2 * ((bad.card : ℝ) + ((U \ A).card : ℝ) *
          ((primeCount G.T : ℝ) * (primeCount G.T : ℝ) * (G.J₀ : ℝ))) := by
  let drop := fine.filter fun e => G.incidence.dst e ∉ A
  let kill := bad ∪ drop
  let retained := fine \ (kill ∪ kill.image G.incidence.reverse)
  have hdrop := records_by_terminal G drop (U \ A) (fun _ => bandPrimes G.T)
    (primeCount G.T : ℝ) (fun _ _ => le_rfl) (by
      intro e he
      obtain ⟨hef, hea⟩ := mem_filter.mp he
      have heU := (mem_filter.mp (hF hef)).2.2
      exact ⟨mem_sdiff.mpr ⟨heU, hea⟩, (by
        unfold bandPrimes
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (G.comparison e).1.2.2),
          (G.comparison e).1⟩)⟩)
  refine ⟨retained, sdiff_subset, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hef, hnot⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨hRev e hef, fun h => ?_⟩
    rcases mem_union.mp h with h | h
    · exact hnot (mem_union_right _ (mem_image.mpr
        ⟨_, h, G.incidence.reverse_involutive e⟩))
    · obtain ⟨f, hf, heq⟩ := mem_image.mp h
      have : f = e := G.incidence.reverse_involutive.injective heq
      exact hnot (mem_union_left _ (this ▸ hf))
  · intro e he
    obtain ⟨hef, hnot⟩ := mem_sdiff.mp he
    refine ⟨fun h => hnot (mem_union_left _ (mem_union_left _ h)), ?_, ?_⟩
    · by_contra h
      have hd : G.incidence.reverse e ∈ drop :=
        mem_filter.mpr ⟨hRev e hef, by simpa only [G.incidence.reverse_dst]⟩
      exact hnot (mem_union_right _ (mem_image.mpr
        ⟨_, mem_union_right _ hd, G.incidence.reverse_involutive e⟩))
    · by_contra h
      exact hnot (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hef,h⟩)))
  · have hsub : fine \ retained ⊆ kill ∪ kill.image G.incidence.reverse := by
      intro e he
      obtain ⟨hef, hen⟩ := mem_sdiff.mp he
      by_contra hn
      exact hen (mem_sdiff.mpr ⟨hef, hn⟩)
    have hcard := card_le_card hsub
    have hsplit := card_sdiff_add_card_eq_card (show retained ⊆ fine from sdiff_subset)
    have hkill := card_union_le bad drop
    have hlim := card_union_le kill (kill.image G.incidence.reverse)
    rw [card_image_of_injective _ G.incidence.reverse_involutive.injective] at hlim
    have hs : ((fine \ retained).card : ℝ) + retained.card = fine.card := by exact_mod_cast hsplit
    have hh : ((fine \ retained).card : ℝ) ≤ (kill ∪ kill.image G.incidence.reverse).card := by exact_mod_cast hcard
    have hk : (kill.card : ℝ) ≤ (bad.card : ℝ) + drop.card := by exact_mod_cast hkill
    have hl : ((kill ∪ kill.image G.incidence.reverse).card : ℝ) ≤ (kill.card : ℝ) + kill.card := by exact_mod_cast hlim
    linarith

end Records

set_option maxHeartbeats 1500000 in
theorem rootsPreservingFineErrors.{u,v,w,z} :
    rootsPreservingFineErrorsStatement.{u,v,w,z} := by
  classical
  intro k d
  obtain ⟨Cr, Kr, root⟩ := SpecifiedRoot.specifiedRoot.{u,v,w} k d
  obtain ⟨Ce, Ke, edge⟩ := EdgeError.preservingEdgeError.{u,v,w} k d
  let C₀ := max Cr Ce
  let r := (Kr + 3) * Ke + 1
  let b := (Kr + 3) * C₀ + 3 * C₀ + Kr + r + 10
  refine ⟨b, by dsimp [b]; omega, ?_⟩
  intro N X V E _ _ C G U H P R₁ L labels M S
    hmodel hP hHP hGP hJPY hR₁ hPS hST hTh hm hNo hMatch
  let n : ℝ := U.card
  let m : ℝ := primeCount G.T
  let α := S ^ (-(10 : ℝ))
  let ζ := S ^ (-(30 : ℝ))
  let I := G.incidence
  let B := P ^ b
  have hP1 : 1 ≤ P := by linarith
  have hH1 : 1 ≤ H := by linarith [hmodel.1]
  have hPow (j : ℕ) (hj : j ≤ b) : P ^ j ≤ B := pow_le_pow_right₀ hP1 hj
  have hP_B : P ≤ B := by simpa using hPow 1 (by dsimp [b]; omega)
  have hS : 2 ≤ S := hP.trans (hP_B.trans hPS)
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hP_S : P ≤ S := hP_B.trans hPS
  have hmS (j : ℕ) (hj : j ≤ 1000) : S ^ j ≤ m :=
    (pow_le_pow_right₀ hS1 hj).trans hm
  have hm0 : 0 < m := (pow_pos hS0 1000).trans_le hm
  have hα : α = (S ^ (10 : ℕ))⁻¹ := by
    dsimp [α]
    rw [Real.rpow_neg hS0.le]
    norm_num
  have hα0 : 0 < α := by rw [hα]; positivity
  have hlarge : S < α ^ 2 * m / P := by
    have hp : 0 < P := by linarith
    have hnum : S * P * (S ^ (10 : ℕ)) ^ 2 < m := calc
      _ ≤ S * S * (S ^ (10 : ℕ)) ^ 2 := by gcongr
      _ = S ^ (22 : ℕ) := by ring
      _ < S ^ (23 : ℕ) := pow_lt_pow_right₀ (by linarith) (by decide)
      _ ≤ m := hmS 23 (by decide)
    rw [hα, inv_pow, inv_mul_eq_div, div_div, lt_div_iff₀ (by positivity)]
    convert hnum using 1
    ring
  have hsize : S ≤ α * m / P := by
    refine (le_of_lt hlarge).trans ?_
    have ha : α ≤ 1 := by
      rw [hα]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
    gcongr
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left ha hα0.le
  have hmα : m ≤ α * m ^ 2 := by
    rw [hα, inv_mul_eq_div, le_div_iff₀ (by positivity), pow_two]
    exact mul_le_mul_of_nonneg_left (hmS 10 (by decide)) hm0.le
  have hlen {Z : ℝ} (hZ : Z ≤ B) : Z * G.T ^ 4 ≤ G.windows.length := calc
    _ ≤ G.T * G.T ^ 4 := mul_le_mul_of_nonneg_right (hZ.trans (hPS.trans hST)) (by positivity)
    _ = G.T ^ 5 := by ring
    _ ≤ G.T ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := hTh
  let Dreg := P ^ (2 : ℕ)
  let Droot := P ^ (Kr + 2)
  let J := ⌈Dreg + 2⌉₊
  have hReg : 2 ≤ Dreg := hP.trans (by simpa [Dreg] using
    (pow_le_pow_right₀ hP1 (show 1 ≤ (2 : ℕ) by decide)))
  have hRReg : Dreg ≤ Droot := pow_le_pow_right₀ hP1 (by omega)
  have hDroot : 2 ≤ Droot := hReg.trans hRReg
  have hDrootB : Droot ≤ B := hPow _ (by dsimp [b]; omega)
  have hJ : (J : ℝ) ≤ P ^ (4 : ℕ) := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ Dreg + 2 by linarith)
    have hpp : 4 ≤ P ^ (2 : ℕ) := by nlinarith
    dsimp [J, Dreg] at *
    nlinarith [sq_nonneg (P ^ (2 : ℕ) - 2)]
  have hRegPower (j : ℕ) : (H * Dreg) ^ j ≤ P ^ (3 * j) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right hHP (by positivity)
  have hRootPower (j : ℕ) : (H * Droot) ^ j ≤ P ^ ((Kr + 3) * j) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [show Kr + 3 = 1 + (Kr + 2) by omega, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right hHP (by positivity)
  have hRegTest : (H * Dreg) ^ C₀ ≤ B := (hRegPower _).trans (hPow _ (by dsimp [b]; omega))
  have hRootTest : (H * Droot) ^ C₀ ≤ B :=
    (hRootPower _).trans (hPow _ (by dsimp [b]; omega))
  have hRegSize : (J : ℝ) * (H * Dreg) ^ C₀ ≤ S := calc
    _ ≤ P ^ (4 : ℕ) * P ^ (3 * C₀) := by
      exact mul_le_mul hJ (hRegPower _) (pow_nonneg (by positivity) _) (by positivity)
    _ = P ^ (4 + 3 * C₀) := (pow_add ..).symm
    _ ≤ S := (hPow _ (by dsimp [b]; omega)).trans hPS
  have hRootDiameter : H ^ Kr * Dreg ≤ Droot := by
    rw [show Droot = P ^ Kr * Dreg from pow_add ..]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hHP _) (by positivity)
  have hEdgeBudget : (H * Droot) ^ Ke * (G.J₀ : ℝ) ≤ P ^ r := calc
    _ ≤ P ^ ((Kr + 3) * Ke) * P := by
      exact mul_le_mul (hRootPower _) hJPY (Nat.cast_nonneg _) (by positivity)
    _ = _ := (pow_succ ..).symm
  have hGDroot : G.diameter ≤ Droot :=
    hGP.trans ((show P ≤ Dreg by
      simpa [Dreg] using (pow_le_pow_right₀ hP1 (show 1 ≤ (2 : ℕ) by decide))).trans hRReg)
  have hComparison e := comparison_mono G.T_pos hGDroot (G.comparison e)
  have hNoReg (a : V) (ha : a ∈ U) : ¬ UnitGridObstruction X G.basis
      (G.windows.trajectory a) (window G.windows a) ((H * Dreg) ^ C₀) :=
    fun ho => hNo a ha (obstruction_mono (hRegTest.trans hR₁) ho)
  have hNoRoot (a : V) (ha : a ∈ U) : ¬ UnitGridObstruction X G.basis
      (G.windows.trajectory a) (window G.windows a) ((H * Droot) ^ C₀) :=
    fun ho => hNo a ha (obstruction_mono (hRootTest.trans hR₁) ho)
  have heach := fun y : ↥U => edge C₀ (le_max_right Cr Ce) X G.lattice G.basis
    G.windows H G.T Droot hmodel G.T_pos hDroot (hlen hRootTest) y.val (hNoRoot y.val y.property)
  choose badPrimes hbadSize hbadBand hEdge using heach
  have assemble (ell : ℕ) (Dstar : ℝ) (assigned : Finset V) (fine : Finset E)
      (hAssignedU : assigned ⊆ U)
      (hFine : fine ⊆ recordsBetween I U U)
      (hFineRev : ∀ e ∈ fine, I.reverse e ∈ fine)
      (hMiss : ((U \ assigned).card : ℝ) ≤ P * α * n)
      (hFineLoss : ((recordsBetween I U U).card : ℝ) - fine.card ≤ P * α * n * m ^ 2)
      (hUnion : ∀ v ∈ assigned,
        (v, ell) ∈ regularUnion G U ζ Dstar (v, ell) ∧
        IsCluster G.windows G.basis G.lattice G.T Dreg (regularUnion G U ζ Dstar (v, ell)) ∧
        α * m / P ≤ ((regularUnion G U ζ Dstar (v, ell)).card : ℝ))
      (hMatched : ∀ e ∈ fine, I.src e ∈ assigned → I.dst e ∈ assigned →
        ∃ F ∈ eligible G U ζ Dstar, ∃ Q ∈ eligible G U ζ Dstar,
          Matched G U ell e F Q Dstar ⌈α ^ 2 * m / P⌉₊ ∧
          α ^ 2 * m / P ≤ ((Q.image Prod.snd).card : ℝ)) :
      RootsOnFineGraph G U ell Dstar Droot B assigned fine := by
    let union := fun v => regularUnion G U ζ Dstar (v, ell)
    have roots : ∀ v : ↥assigned, ∃ β δv : ℝ → N.G,
        ∃ anchor : ↥(union v.val),
          anchor.val = (v.val, ell) ∧ IsRootAt G.windows G.basis G.lattice Droot _ anchor β ∧
          X.OnGrid 1 G.lattice δv ∧
          ∀ t, dilate (ell : ℝ) β t = G.windows.trajectory v.val t * δv t := by
      intro v
      obtain ⟨hv, hcluster, hcard⟩ := hUnion v.val v.property
      have mult p : labelMultiplicity (union v.val) p ≤ J := by
        exact_mod_cast (Diam.clusterMultiplicity G.windows G.basis G.lattice G.T Dreg
          (union v.val) G.T_pos hcluster p).trans (Nat.le_ceil _)
      let anchor : ↥(union v.val) := ⟨(v.val, ell), hv⟩
      obtain ⟨β, hβ⟩ := root C₀ (le_max_left Cr Ce) X G.lattice G.basis G.windows H G.T Dreg
        (union v.val) J hmodel hcluster mult (hRegSize.trans (hsize.trans hcard)) (hlen hRegTest)
        (fun x hx => hNoReg x.1 (mem_product.mp (regularUnion_subset hx)).1) anchor
      obtain ⟨hb, Err, δ, ha, hfit⟩ := hβ
      refine ⟨β, δ anchor, anchor, rfl, ⟨hb, Err, δ, ha, ?_⟩, (hfit anchor).2.1, ?_⟩
      · intro x
        exact ⟨(hfit x).1, (hfit x).2.1, diameter_mono hRootDiameter (hfit x).2.2⟩
      · intro t
        have ht := (hfit anchor).1 t
        rw [ha t, one_mul] at ht
        exact ht
    choose β δv anchor hanchor hβ hδ hroot using roots
    let g' : V → ℝ → N.G := fun v => if hv : v ∈ assigned then β ⟨v, hv⟩ else 1
    let δ : V → ℝ → N.G := fun v => if hv : v ∈ assigned then δv ⟨v, hv⟩ else 1
    let pSet := fun v : V => if hv : v ∈ U then badPrimes ⟨v, hv⟩ else ∅
    let bad := fine.filter fun e => I.p e ∈ pSet (I.dst e)
    have hbad : bad ⊆ fine := filter_subset _ _
    have hbadCount : (bad.card : ℝ) ≤ n * ((H * Droot) ^ Ke * m * (G.J₀ : ℝ)) :=
      records_by_terminal G bad U pSet _ (fun v hv => by
        simpa only [pSet, dite_eq_left hv] using hbadSize ⟨v,hv⟩) (by
        intro e he
        obtain ⟨hef, hep⟩ := mem_filter.mp he
        exact ⟨(mem_filter.mp (hFine hef)).2.2, hep⟩)
    obtain ⟨retained, hRF, hrev, hclean, hdeletion⟩ :=
      two_sided_deletions G fine bad U assigned hFine hFineRev
    let eligibleEdges := (fine \ bad) ∩ recordsBetween I assigned assigned
    have hRetained : retained ⊆ eligibleEdges := by
      intro e he
      obtain ⟨hNotBad, hs, ht⟩ := hclean e he
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hRF he, hNotBad⟩,
        mem_filter.mpr ⟨mem_univ _, hs, ht⟩⟩
    have edge_roots : ∀ e : ↥eligibleEdges, ∃ ρ : ℝ → N.G, X.OnGrid 1 G.lattice ρ ∧
        ∀ t, dilate (I.q e.val : ℝ) (g' (I.src e.val)) t =
          G.error e.val (t / (ell : ℝ)) * dilate (I.p e.val : ℝ) (g' (I.dst e.val)) t * ρ t := by
      intro e
      obtain ⟨hef, hen⟩ := mem_sdiff.mp (mem_inter.mp e.property).1
      obtain ⟨_, hx, hy⟩ := mem_filter.mp (mem_inter.mp e.property).2
      let v : ↥assigned := ⟨I.src e.val, hx⟩
      let w : ↥assigned := ⟨I.dst e.val, hy⟩
      obtain ⟨F, hF, Q, hQ, hMatched', hLabels⟩ := hMatched e.val hef hx hy
      obtain ⟨_, _, hyQ, _, pairs, f, hsubF, hxPair, _, hrec, hQeq, _⟩ := hMatched'
      have hFU : F ⊆ union v.val := member_regularUnion hF (hsubF hxPair)
      have hQU : Q ⊆ union w.val := member_regularUnion hQ hyQ
      have hwU := hAssignedU hy
      have hyU : I.dst e.val ∈ U := hwU
      have hnot : I.p e.val ∉ badPrimes ⟨w.val, hwU⟩ := by
        intro hp
        exact hen (mem_filter.mpr ⟨hef, by dsimp only [pSet]; rw [dite_eq_left hyU]; exact hp⟩)
      have hvcluster := cluster_mono hRReg (hUnion v.val hx).2.1
      have hwcluster := cluster_mono hRReg (hUnion w.val hy).2.1
      have hLabels' := (hRootTest.trans hPS).trans_lt (hlarge.trans_le hLabels)
      have hMatches : ∀ r ∈ Q.image Prod.snd,
          EdgeErrorSpec.HasMatch G.windows G.basis G.lattice G.T Droot
            (union v.val) (union w.val) (I.p e.val) (I.q e.val) r (β v) (β w) := by
        intro r hr
        obtain ⟨y, hyQ', rfl⟩ := mem_image.mp hr
        rw [hQeq] at hyQ'
        obtain ⟨x, hxP, rfl⟩ := mem_image.mp hyQ'
        let xv : ↥(union v.val) := ⟨x, hFU (hsubF hxP)⟩
        let yw : ↥(union w.val) :=
          ⟨(I.dst (f x), x.2), hQU (hQeq ▸ mem_image_of_mem _ hxP)⟩
        obtain ⟨_, Av, δx, _, hFitX⟩ := hβ v
        obtain ⟨_, Bw, δy, _, hFitY⟩ := hβ w
        obtain ⟨_, hsrc, hp, hq⟩ := hrec x hxP
        have hc := hComparison (f x)
        change Comparison G.windows G.basis G.lattice G.T Droot
          (I.src (f x), I.p (f x)) (I.dst (f x), I.q (f x)) _ _ at hc
        rw [hsrc, hp, hq] at hc
        exact ⟨x.1, I.dst (f x), xv.property, yw.property,
          Av xv, Bw yw, G.error (f x), δx xv, δy yw, G.rightFactor (f x),
          (hFitX xv).2.2, (hFitY yw).2.2, (hFitX xv).2.1, (hFitY yw).2.1,
          (hFitX xv).1, (hFitY yw).1, hc⟩
      rw [show g' (I.src e.val) = β v by exact dite_eq_left hx,
        show g' (I.dst e.val) = β w by exact dite_eq_left hy]
      exact
        hEdge ⟨w.val, hwU⟩ v.val (I.p e.val) (I.q e.val) ell
          (G.error e.val) (G.rightFactor e.val) (β v) (β w) (union v.val) (union w.val)
          (anchor v) (anchor w) Droot Droot (Q.image Prod.snd) hnot (hComparison e.val)
          hvcluster hwcluster (hanchor v) (hanchor w) (hβ v) (hβ w) hLabels' hMatches
    choose ρe hρ hidentity using edge_roots
    let ρ : E → ℝ → N.G := fun e => if he : e ∈ eligibleEdges then ρe ⟨e, he⟩ else 1
    have hBadPower : (bad.card : ℝ) ≤ P ^ r * n * m := calc
      _ ≤ n * ((H * Droot) ^ Ke * m * (G.J₀ : ℝ)) := hbadCount
      _ = ((H * Droot) ^ Ke * (G.J₀ : ℝ)) * n * m := by ring
      _ ≤ _ := by gcongr
    have hLoss : ((recordsBetween I U U).card : ℝ) - retained.card ≤ B * α * n * m ^ 2 := by
      have hd :=
        calc
          (fine.card : ℝ) - retained.card
            ≤ 2 * ((bad.card : ℝ) + ((U \ assigned).card : ℝ) * (m * m * G.J₀)) := hdeletion
          _ ≤ 2 * (P ^ r * n * (α * m ^ 2) + (P * α * n) * (m * m * P)) := by
            gcongr
            exact hBadPower.trans (by gcongr)
      have hrP : P ≤ P ^ r := by
        simpa using (pow_le_pow_right₀ hP1 (show 1 ≤ r by dsimp [r]; omega))
      have hcoef : P + 2 * (P ^ r + P ^ 2) ≤ B := by
        have hr2 : P ^ 2 ≤ P ^ (r+1) := pow_le_pow_right₀ hP1 (by dsimp [r]; omega)
        have hr1 : P ^ r ≤ P ^ (r+1) := pow_le_pow_right₀ hP1 (by omega)
        calc
          _ ≤ 5 * P ^ (r+1) := by linarith [hrP.trans hr1]
          _ ≤ P ^ (r+1) * P ^ (3 : ℕ) := by
            have hp3 : 5 ≤ P ^ (3 : ℕ) := (by norm_num : (5 : ℝ) ≤ 2^3).trans
              (pow_le_pow_left₀ (by norm_num) hP _)
            rw [mul_comm 5]
            exact mul_le_mul_of_nonneg_left hp3 (by positivity)
          _ ≤ B := by rw [← pow_add]; exact hPow _ (by dsimp [b]; omega)
      have hL := add_le_add hFineLoss hd
      have hBound := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hα0.le)
          (show 0 ≤ n by positivity)) (sq_nonneg m)
  
      calc
        _ = (((recordsBetween I U U).card : ℝ) - fine.card) +
            ((fine.card : ℝ) - retained.card) := by ring
        _ ≤ _ := hL
        _ = (P + 2 * (P ^ r + P ^ 2)) * α * n * m ^ 2 := by ring
        _ ≤ _ := hBound
    refine ⟨bad, retained, g', δ, ρ, hAssignedU, hFine, hbad,
      hBadPower.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hPow r (by dsimp [b]; omega)) (by positivity)) hm0.le), hRetained, hrev,
      hMiss.trans (by gcongr), hLoss, ?_, ?_⟩
    · intro v hv
      exact ⟨anchor ⟨v,hv⟩, hanchor ⟨v,hv⟩, by simpa only [g', dite_eq_left hv] using hβ ⟨v,hv⟩,
        by simpa only [δ, dite_eq_left hv] using hδ ⟨v,hv⟩,
        by simpa only [g', δ, dite_eq_left hv] using hroot ⟨v,hv⟩⟩
    · intro e hef hs ht hen
      have he : e ∈ eligibleEdges :=
        mem_inter.mpr ⟨mem_sdiff.mpr ⟨hef, hen⟩, mem_filter.mpr ⟨mem_univ _, hs, ht⟩⟩
      simpa only [ρ, dite_eq_left he] using And.intro (hρ ⟨e, he⟩) (hidentity ⟨e, he⟩)
  obtain ⟨hStar, hStarUnion, hUnionP, hGood, hBand, hCount, hData⟩ := hMatch
  have hUnionReg : M.unionDiameter ≤ Dreg :=
    hUnionP.trans (by simpa [Dreg] using pow_le_pow_right₀ hP1 (show 1 ≤ (2 : ℕ) by decide))
  refine ⟨Droot, hStar, hStarUnion.trans hUnionP, hDroot, hDrootB, hGood, hBand, hCount, ?_⟩
  intro ell hell
  obtain ⟨hAssigned, _, hFine, _, hRev, hMiss, hLoss, hUnion, hMatched⟩ := hData ell hell
  refine assemble ell M.Dstar _ _ hAssigned hFine hRev hMiss hLoss ?_ hMatched
  intro v hv
  obtain ⟨ha, hSize, hCluster⟩ := hUnion v hv
  exact ⟨ha, cluster_mono hUnionReg hCluster, hSize⟩

set_option maxHeartbeats 800000 in
/-- Package a supported matching as explicit data for root assembly. -/
private theorem valid_of_supported.{u,v,w,z}
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
    {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
    {G : ComparisonGraph X d V E C} {U : Finset V}
    {H D₀ c₀ c₂ β t₀ P : ℝ} {L : ℕ} {labels : Finset ℕ} {seeds : ℕ → Finset V}
    (hH1 : 1 ≤ H) (hD₀ : 2 ≤ D₀)
    (hMatch : SupportedMatching G U H D₀ c₀ c₂ β t₀ P L labels seeds) :
    ∃ M : FineMatchingData V E, ValidFineMatching G U labels P L M := by
  let S := SpScaleSpec.S G.Y G.windows.length
  let α := S ^ (-(10 : ℝ))
  let ζ := S ^ (-(30 : ℝ))
  let m : ℝ := primeCount G.T
  let I := G.incidence
  obtain ⟨q, c, a, θ, _, _, cover, exceptional, good, hGood, hCount, _, hBudget,
    hRegular, hGraphs⟩ := hMatch
  let D := fun j : ℕ => D₀ * (H ^ q) ^ j
  let Dstar := H ^ c * D (L + 2)
  let unionDiameter := H ^ c * Dstar
  have hDmono : Monotone D := fun j j' hj => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_pow₀ hH1) hj) (by linarith only [hD₀])
  have hDge (j : ℕ) : 2 ≤ D j :=
    (show 2 ≤ D 0 by simpa [D] using hD₀).trans (hDmono (Nat.zero_le j))
  have hDstar_ge : D (L + 2) ≤ Dstar :=
    le_mul_of_one_le_left (by linarith only [hDge (L + 2)]) (one_le_pow₀ hH1)
  have hDstar2 := (hDge (L + 2)).trans hDstar_ge
  have hStarUnion : Dstar ≤ unionDiameter :=
    le_mul_of_one_le_left (by linarith only [hDstar2]) (one_le_pow₀ hH1)
  choose hBand coarse fine hGraphs using hGraphs
  let R := fun ell => (seeds ell).filter fun v => (v, ell) ∉ exceptional
  let M : FineMatchingData V E :=
    ⟨Dstar, unionDiameter, good, R,
      fun ell => if he : ell ∈ good then coarse ell he else ∅,
      fun ell => if he : ell ∈ good then fine ell he else ∅⟩
  refine ⟨M, hDstar2, hStarUnion, hBudget, hGood, hBand, hCount, ?_⟩
  intro ell hell
  let A := reached I U (coarse ell hell) (R ell) L
  let assigned := reached I U (fine ell hell) A 1
  simp only [FineMatchingData.assigned, M, dite_eq_left hell]
  obtain ⟨_, hCoarse, hFine, _, _, hFineLoss, _, _, hMiss, hAssigned, hMatched⟩ := hGraphs ell hell
  have hAssigned' : ∀ v ∈ assigned, ∃ F ∈ eligible G U ζ (D (L + 1)),
      (v, ell) ∈ F ∧ α * m / P ≤ (F.card : ℝ) := hAssigned
  have hAssignedU : assigned ⊆ U := by
    intro v hv
    obtain ⟨F, hF, hvF, _⟩ := hAssigned' v hv
    exact (mem_product.mp (mem_powerset.mp (mem_filter.mp hF).1 hvF)).1
  have hCoarseA : ∀ v ∈ A, (v, ell) ∉ exceptional :=
    reached_regular I U (R ell) (coarse ell hell) _ (fun v hv => (mem_filter.mp hv).2)
      (fun e he => (hCoarse.2.2 e he).2.1) L
  have hRegularA : ∀ v ∈ assigned, (v, ell) ∉ exceptional :=
    reached_regular I U A (fine ell hell) _ hCoarseA (fun e he => (hFine.2.2 e he).2.1) 1
  refine ⟨hAssignedU, hCoarse.1, hFine.1, hCoarse.2.1, hFine.2.1, hMiss, hFineLoss, ?_, ?_⟩
  · intro v hv
    obtain ⟨F, hF, hvF, hSize⟩ := hAssigned' v hv
    obtain ⟨hFsub, hFc, hFζ⟩ := mem_filter.mp hF
    have hFstar : F ∈ eligible G U ζ Dstar :=
      mem_filter.mpr ⟨hFsub, cluster_mono
        ((hDmono (by omega : L + 1 ≤ L + 2)).trans hDstar_ge) hFc, hFζ⟩
    have hSub := member_regularUnion hFstar hvF
    exact ⟨hSub hvF, hSize.trans (Nat.cast_le.mpr (card_le_card hSub)),
      hRegular (v, ell) (mem_powerset.mp hFsub hvF) (hRegularA v hv)⟩
  · intro e he hs ht
    obtain ⟨F, _, hF, Q, hQ, hMatch, hLabels⟩ := hMatched e he hs ht
    obtain ⟨hCluster, hRest⟩ := hMatch
    exact ⟨F, hF, Q, hQ, ⟨cluster_mono hDstar_ge hCluster,
      hRest.1, hRest.2.1, hRest.2.2.1, by
        obtain ⟨A, r, hSub, hAnchor, hRec, hInc, hImage, hLabels'⟩ := hRest.2.2.2
        refine ⟨A, r, hSub, hAnchor, hRec, hInc, hImage, ?_⟩
        exact hLabels'.trans (by gcongr)⟩, hLabels⟩

set_option maxHeartbeats 500000 in
/-- Restrict the fine record comparisons to the symmetric graph used by the lift. -/
private theorem individualRoots_of_matched.{u,v,w,z}
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
    {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
    {G : ComparisonGraph X d V E C} {U : Finset V}
    {P B : ℝ} {L : ℕ} {labels : Finset ℕ} {M : FineMatchingData V E}
    (h : MatchedIndividualRoots G U labels P B L M) :
    IndividualRoots G U labels P B := by
  obtain ⟨Droot, hDstar2, hDstarP, hDroot2, hDrootB, hGoodLabels, hGoodBand,
    hGoodCount, hRoots⟩ := h
  refine ⟨M.Dstar, Droot, M.good, hDstar2, hDstarP, hDroot2, hDrootB, hGoodLabels, hGoodBand,
    hGoodCount, ?_⟩
  intro ell hell
  obtain ⟨bad, retained, g', δ, ρ, hAssigned, hFine, hBad, hBadCount, hRetained, hReverse,
    hMiss, hLoss, hAnchor, hEdges⟩ := hRoots ell hell
  refine ⟨_, _, bad, retained, g', δ, ρ, hAssigned, hFine,
    hBad, hBadCount, fun e he => (mem_sdiff.mp (mem_inter.mp (hRetained he)).1).1,
    hReverse, hMiss, hLoss, hAnchor, ?_⟩
  intro e he
  obtain ⟨hf, hb⟩ := mem_sdiff.mp (mem_inter.mp (hRetained he)).1
  obtain ⟨_, hs, ht⟩ := mem_filter.mp (mem_inter.mp (hRetained he)).2
  exact ⟨hs, ht, hEdges e hf hs ht hb⟩

theorem rootsFromMatching.{u,v,w,z} : rootsFromMatchingStatement.{u,v,w,z} := by
  intro k d
  obtain ⟨b, hb, hRoots⟩ := rootsPreservingFineErrors.{u,v,w,z} k d
  refine ⟨b, hb, ?_⟩
  intro N X V E _ _ C G U H D₀ c₀ c₂ β t₀ P R₁ L labels seeds S
    hmodel hP hHP hGD₀ hD₀P hJPY hR₁ hPS hST hTh hm hNo hMatch
  obtain ⟨M, hM⟩ := valid_of_supported (by linarith [hmodel.1]) (G.diameter_ge.trans hGD₀) hMatch
  exact individualRoots_of_matched
    (hRoots G U H P R₁ L labels M hmodel hP hHP (hGD₀.trans hD₀P) hJPY
      hR₁ hPS hST hTh hm hNo hM)

set_option maxHeartbeats 1000000 in
theorem rootsSpectral.{i,u,v,w,z} : rootsSpectralStatement.{i,u,v,w,z} := by
  intro k d
  obtain ⟨A, hA, matchGraph⟩ := SpMatch.matchSupported.{u,v,w,z} k d
  obtain ⟨b, hb, root⟩ := rootsFromMatching.{u,v,w,z} k d
  refine ⟨A, b, hA, hb, ?_⟩
  intro ι l x R p hx hR hp
  obtain ⟨q, hq, hRq⟩ := hR
  let Q := q + p * 2 + 1
  have hQ : 0 < Q := by dsimp [Q]; linarith
  refine ⟨Q, hQ, ?_⟩
  have hStar : Tendsto (fun j => SpScaleSpec.tStar (x j)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hx))
  have hStarMin := tendsto_atTop.mp hStar (max 1 (16 * (A : ℝ) * b))
  have hExpDom := tendsto_atTop.mp ((tendsto_exp_div_rpow_atTop Q).comp hStar) 2
  filter_upwards [hRq, hStarMin, hExpDom] with j hRj hMin hEj
  let t := SpScaleSpec.tStar (x j)
  have ht₁ : 1 ≤ t := (le_max_left ..).trans hMin
  have ht : 0 < t := zero_lt_one.trans_le ht₁
  have htAB : 16 * (A : ℝ) * b ≤ t := (le_max_right ..).trans hMin
  intro N X V E _ _ C G S hR₂ hES hST hTh hm
  have hEnvS : SpScaleSpec.spectralEnvelope Q (x j) ≤ S := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hES
    have htQ : 0 < t ^ Q := Real.rpow_pos_of_pos ht _
    have hh : 2 ≤ Real.exp t / t ^ Q := hEj
    have h := (le_div_iff₀ htQ).mp hh
    change t ^ Q ≤ Real.exp t / 2
    linarith
  intro U H D₀ c₀ c₂ β c₁ cStar dStar Cmix t₀ L labels seeds n m P R₁ hL hModel hU
    hH hGD₀ hD₀ hJ₀ hSize hc₀ hc₂ hβ hl hmR hSeeds hExp hMix hd hCM hCMR
    hLayer hCut hT₀ hLoss hNo
  have hRP : R j ≤ P := by
    have hexp : 1 ≤ A * (L + 3)^2 :=
      Nat.succ_le_of_lt (Nat.mul_pos hA (pow_pos (by omega) _))
    simpa only [P, pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ R j) hexp
  have hPower : P ^ b ≤ R₁ := by
    have hL' : (L : ℝ) + 3 ≤ 4 * t ^ p := by
      have htP := Real.one_le_rpow ht₁ hp.le
      linarith
    have hLsq : ((L : ℝ) + 3)^2 ≤ (4 * t ^ p)^2 :=
      pow_le_pow_left₀ (by positivity) hL' _
    change (R j ^ (A * (L + 3)^2)) ^ b ≤ Real.exp (t ^ Q)
    rw [← pow_mul]
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ R j)
      ((le_abs_self _).trans hRj) _).trans ?_
    change Real.exp (t ^ q) ^ (A * (L + 3)^2 * b) ≤ Real.exp (t ^ Q)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    calc
      _ ≤ (A : ℝ) * (4 * t ^ p)^2 * b * t ^ q := by gcongr
      _ = (16 * (A : ℝ) * b) * ((t ^ p)^2 * t ^ q) := by ring
      _ ≤ t * ((t ^ p)^2 * t ^ q) :=
        mul_le_mul_of_nonneg_right htAB (by positivity)
      _ = t ^ Q := by
        dsimp [Q]
        rw [Real.rpow_add_one ht.ne', Real.rpow_add ht, Real.rpow_mul ht.le,
          Real.rpow_two]
        ring
  have hP₂ : 2 ≤ P := hR₂.trans hRP
  have hPpow : P ≤ P ^ b := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ P) (Nat.succ_le_of_lt hb)
  have hPS : P ≤ S := (hPpow.trans hPower).trans hEnvS
  have hLen : P * G.T ^ (3 : ℕ) ≤ G.windows.length := calc
    _ ≤ G.T * G.T ^ 3 := mul_le_mul_of_nonneg_right (hPS.trans hST) (pow_nonneg G.T_pos.le _)
    _ = G.T ^ 4 := by ring
    _ ≤ G.T ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := hTh
  have hData := matchGraph G U H D₀ (R j) c₀ c₂ β c₁ cStar dStar Cmix t₀ L labels seeds
    hModel hU (by linarith) hR₂ hH hGD₀ hD₀ hJ₀ hSize hc₀ hc₂ hβ hPS hm hLen
    hl hmR hSeeds hExp hMix hd hCM hCMR hLayer hCut hT₀ hLoss
  exact ⟨hPower, root G U H D₀ c₀ c₂ β t₀ P R₁ L labels seeds hModel hP₂
    (hH.trans hRP) hGD₀ (hD₀.trans hRP) (hJ₀.trans hRP) hPower (hPower.trans hEnvS)
    hST hTh hm hNo hData⟩

end
end LocalUniformity.SpRoots
