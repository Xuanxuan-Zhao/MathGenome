import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.AssociatedSections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedBundle
import Batteries.Tactic.OpenPrivate

open Set Topology TopologicalSpace MulOpposite
open scoped Manifold ContDiff

namespace GeoEleven.AssociatedSections

open Specs.GeoEleven.AssociatedBundle
open Specs.GeoEleven.AssociatedSections
open Specs.GeoEleven.BundleCharts

open private act_unit base_unit mk_eq_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedBundle

section

variable {EB EP EH EF : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {B P H F : Type*}
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]
  [TopologicalSpace H] [ChartedSpace EH H]
  [TopologicalSpace F] [ChartedSpace EF F]
  [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H F]
  {π : P → B} [ChartedSpace (EB × EF) (Total H P F)]

local notation "Q" => Total H P F

variable {hover : RightActionOverValue H π}
local notation "β" => (base π hover : Q → B)

private theorem representativeInChart
    (c : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π)
    (d : BundleChart (EB := EB) (EP := EB × EF) (EF := EF) β F)
    (hd : d.baseSet = c.baseSet)
    (hcoord : ∀ p f, π p ∈ c.baseSet →
      d.chart (mk (H := H) p f) = (π p, (c.chart p).2 • f))
    {p : P} {q : Q} (hp : π p ∈ c.baseSet) (hq : β q = π p) :
    let f := (c.chart p).2⁻¹ • (d.chart q).2
    mk (H := H) p f = q ∧ ∀ w, mk (H := H) p w = q → w = f := by
  let a := (c.chart p).2
  let f := a⁻¹ • (d.chart q).2
  change mk (H := H) p f = q ∧ ∀ w, mk (H := H) p w = q → w = f
  have hmem : q ∈ d.chart.source := by
    rw [d.source_eq, mem_preimage, hd, hq]
    exact hp
  refine ⟨d.chart.injOn ?_ hmem ?_, ?_⟩
  · rw [d.source_eq, mem_preimage, hd]
    exact hp
  · rw [hcoord p f hp]
    exact Prod.ext (hq.symm.trans (d.over_base q hmem).symm) (smul_inv_smul a _)
  · intro w hw
    have hs := congrArg Prod.snd ((hcoord p w hp).symm.trans (congrArg d.chart hw))
    change a • w = (d.chart q).2 at hs
    change w = a⁻¹ • (d.chart q).2
    rw [← hs, inv_smul_smul]

private theorem continuousSections
    [LieGroup 𝓘(ℝ, EH) ∞ H] [ContMDiffSMul 𝓘(ℝ, EH) 𝓘(ℝ, EF) ∞ H F]
    (hp : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π)
    {ι : Type*} (c : ι → PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π)
    (cover : ∀ b : B, ∃ i, b ∈ (c i).baseSet)
    (d : ι → BundleChart (EB := EB) (EP := EB × EF) (EF := EF) β F)
    (hd : ∀ i, (d i).baseSet = (c i).baseSet)
    (hcoord : ∀ i p f, π p ∈ (c i).baseSet →
      (d i).chart (mk (H := H) p f) = (π p, ((c i).chart p).2 • f)) :
    (∀ (p : P) (q : Q), β q = π p → ∃! f : F, mk (H := H) p f = q) ∧
    ∃ e : {u : P → F // Continuous u ∧ ∀ p (h : H), u (op h • p) = h⁻¹ • u p} ≃
        {s : B → Q // Continuous s ∧ ∀ b, β (s b) = b},
      ∀ u p, (e u).val (π p) = mk (H := H) p (u.val p) := by
  classical
  let U := {u : P → F // Continuous u ∧ ∀ p (h : H), u (op h • p) = h⁻¹ • u p}
  let S := {s : B → Q // Continuous s ∧ ∀ b, β (s b) = b}
  let : ContinuousSMul H F :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, EH)) (I' := 𝓘(ℝ, EF)) ∞
  have rep (p : P) (q : Q) (hq : β q = π p) : ∃! f : F, mk (H := H) p f = q := by
    obtain ⟨i, hi⟩ := cover (π p)
    obtain ⟨heq, huniq⟩ := representativeInChart (c i) (d i) (hd i) (hcoord i) hi hq
    exact ⟨_, heq, huniq⟩
  let lift (s : S) (p : P) : F := (rep p (s.val (π p)) (s.property.2 (π p))).choose
  have hlift (s : S) (p : P) : mk (H := H) p (lift s p) = s.val (π p) :=
    (rep p (s.val (π p)) (s.property.2 (π p))).choose_spec.1
  have lift_cont (s : S) : Continuous (lift s) := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨i, hi⟩ := cover (π p)
    have hc : p ∈ (c i).chart.source := (c i).source_eq ▸ hi
    have hs : s.val (π p) ∈ (d i).chart.source := by
      rw [(d i).source_eq, mem_preimage, hd i, s.property.2]
      exact hi
    have ha := ((c i).chart.continuousAt hc).snd
    have hinv : Continuous (fun a : H => a⁻¹) := (contMDiff_inv 𝓘(ℝ, EH) ∞).continuous
    have hsp : ContinuousAt (fun x : P => s.val (π x)) p :=
      (s.property.1.comp hp.1.continuous).continuousAt
    have hf := (((d i).chart.continuousAt hs).comp'
      (f := fun x : P => s.val (π x)) hsp).snd
    refine ((hinv.continuousAt.comp' ha).smul hf).congr_of_eventuallyEq ?_
    filter_upwards [((c i).baseSet.isOpen.preimage hp.1.continuous).mem_nhds hi] with p' hp'
    exact (representativeInChart (c i) (d i) (hd i) (hcoord i) hp'
      (s.property.2 (π p'))).2 _ (hlift s p')
  have lift_twist (s : S) (p : P) (h : H) : lift s (op h • p) = h⁻¹ • lift s p := by
    have he : mk (H := H) (op h • p) (h⁻¹ • lift s p) = s.val (π (op h • p)) := by
      rw [hover, ← hlift s p]
      exact (mk_eq_iff.mpr ⟨h, rfl, rfl⟩).symm
    exact (rep _ _ (s.property.2 _)).unique (hlift s _) he
  let i₀ (b : B) := (cover b).choose
  have hi₀ (b : B) : b ∈ (c (i₀ b)).baseSet := (cover b).choose_spec
  let descend (u : U) (b : B) : Q :=
    mk (H := H) (unitSection (c (i₀ b)) b) (u.val (unitSection (c (i₀ b)) b))
  have hdescend (u : U) (p : P) : descend u (π p) = mk (H := H) p (u.val p) := by
    let i := i₀ (π p)
    let a := ((c i).chart p).2
    have ha := act_unit (c i) (hi₀ (π p)) hover
    exact mk_eq_iff.mpr ⟨a, ha,
      (u.property.2 (unitSection (c i) (π p)) a).symm.trans (congrArg u.val ha)⟩
  have descend_cont (u : U) : Continuous (descend u) := by
    rw [continuous_iff_continuousAt]
    intro b
    obtain ⟨i, hi⟩ := cover b
    have htarget : (b, (1 : H)) ∈ (c i).chart.target :=
      (c i).target_eq ▸ ⟨hi, mem_univ _⟩
    have hloc : ContinuousAt (unitSection (c i)) b :=
      ((c i).chart.continuousAt_symm htarget).comp' (f := fun b' : B => (b', (1 : H)))
        (continuous_id.prodMk continuous_const).continuousAt
    have hmk : Continuous (fun x : P × F => mk (H := H) x.1 x.2) :=
      continuous_quotient_mk'
    refine (hmk.continuousAt.comp'
      (hloc.prodMk (u.property.1.continuousAt.comp' hloc))).congr_of_eventuallyEq ?_
    filter_upwards [(c i).baseSet.isOpen.mem_nhds hi] with b' hb'
    simpa only [base_unit (c i) hb'] using hdescend u (unitSection (c i) b')
  let toSection (u : U) : S :=
    ⟨descend u, descend_cont u, fun b => base_unit (c (i₀ b)) (hi₀ b)⟩
  let toMap (s : S) : U := ⟨lift s, lift_cont s, lift_twist s⟩
  refine ⟨rep, ⟨{ toFun := toSection, invFun := toMap, left_inv := ?_, right_inv := ?_ },
    hdescend⟩⟩
  · intro u
    apply Subtype.ext
    funext p
    exact (rep p _ ((toSection u).property.2 (π p))).unique
      (hlift (toSection u) p) (hdescend u p).symm
  · intro s
    apply Subtype.ext
    funext b
    exact (hlift s (unitSection (c (i₀ b)) b)).trans
      (congrArg s.val (base_unit (c (i₀ b)) (hi₀ b)))

end

set_option maxHeartbeats 500000 in
/-- Smooth and continuous equivariant functions describe the sections of the orbit quotient. -/
theorem associatedSections : associatedSectionsType := by
  intro EB EP EH EF _ _ _ _ _ _ _ _ B P H F _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π hp ι c cover
  obtain ⟨ht₂, hcount, C, hman, hβ, hb, hq, hl, d, hd, he, hi, ht, hs⟩ :=
    GeoEleven.AssociatedBundle.associatedBundle (EF := EF) (F := F) π hp c cover
  let := C
  obtain ⟨hrep, hc⟩ := continuousSections hp c cover d hd he
  exact ⟨ht₂, hcount, C, hman, hβ, hb, hq, hl, d, hd, he, hi, ht, hrep, hs, hc⟩

/-- For a smooth linear action, this quotient is a smooth vector bundle. -/
theorem associatedVectorBundle : associatedVectorBundleType :=
  GeoEleven.AssociatedBundle.associatedVectorBundle

end GeoEleven.AssociatedSections
