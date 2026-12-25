import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C04_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TameDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Baire.LocallyCompactRegular

namespace JointGeometry.GEO13

open Set Filter Topology FirstOrder
open Specs.JointGeometry.GEO13_TameDerivative
open Specs.JointGeometry.GEO13_Definability (graphLimit fiber)

open private dCongr dPull dAnd dNot dLe dLt dEx dScalarSection
  graphLimit_iff_boxes from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dRingEq stableRight_definable from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice
open private scalar_coord scalar_const from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private dEval dMember dIoo' from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MonotoneInterval

noncomputable section

local instance : IsRealClosed ℝ := realIsRealClosed
universe v w

set_option linter.style.haveILetI false

private abbrev DefPred (E : Expansion ℝ) {ι : Type} (P : (ι → ℝ) → Prop) :=
  Definable E {z | P z}

variable {E : Expansion.{0,v,w} ℝ} {n : ℕ}
variable {a b : Fin n → ℝ} {δ : ℝ} {h : (Fin n → ℝ) × ℝ → ℝ}

private abbrev SpatialGraph (E : Expansion ℝ) (U : Set (Fin n → ℝ))
    (δ : ℝ) (h : (Fin n → ℝ) × ℝ → ℝ) :=
  DefPred E (fun z : (Fin n ⊕ (Fin 1 ⊕ Fin 1)) → ℝ =>
    z ∘ Sum.inl ∈ U ∧ z (.inr (.inl 0)) ∈ Ioo 0 δ ∧
      h (z ∘ Sum.inl, z (.inr (.inl 0))) = z (.inr (.inr 0)))

private theorem isOpen_coordinateBox : IsOpen (openBox a b) := by
  rw [show openBox a b = univ.pi (fun i => Ioo (a i) (b i)) by
    ext x
    simp [openBox, Specs.JointGeometry.GEO13_OMin.openBox]
  ]
  exact isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

private theorem spatial_hasDerivAt {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hc : ContDiffOn ℝ 1 h (U ×ˢ Ioo 0 δ))
    (i : Fin n) (y : Fin n → ℝ) {s t : ℝ} (hy : Function.update y i s ∈ U)
    (ht : t ∈ Ioo 0 δ) :
    HasDerivAt (fun u => h (Function.update y i u, t))
      (spatialPartial h i (Function.update y i s) t) s := by
  have hd := hc.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds (mk_mem_prod hy ht))
  have hp := (hasDerivAt_update y i s).prodMk (hasDerivAt_const s t)
  exact (hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s hp

private theorem scalar_graphLimit_iff {s : Set ℝ} {f : ℝ → ℝ} {x r : ℝ} :
    graphLimit {z : Fin 1 ⊕ Fin 1 → ℝ |
      z (.inl 0) ∈ s ∧ f (z (.inl 0)) = z (.inr 0)}
      (fun _ => x) (fun _ => r) ↔ Tendsto f (𝓝[s] x) (𝓝 r) := by
  rw [graphLimit_iff_boxes]
  constructor
  · intro H
    apply tendsto_def.mpr
    intro V hV
    obtain ⟨l, u, hr, hV'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
    let B : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => l) (fun _ => u)
    obtain ⟨A, hA, hAB⟩ := H B (fun _ => hr)
    filter_upwards [nhdsWithin_le_nhds
      (Ioo_mem_nhds (hA 0).1 (hA 0).2), self_mem_nhdsWithin] with q hq hqs
    have h := hAB (Sum.elim (fun _ => q) (fun _ => f q)) ⟨hqs, rfl⟩
      (fun j => by fin_cases j; exact hq)
    exact hV' (h 0)
  · intro H B hB
    have he := H.eventually (Ioo_mem_nhds (hB 0).1 (hB 0).2)
    obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
    obtain ⟨l, u, hx, hW'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
    refine ⟨Sum.elim (fun _ => l) (fun _ => u), fun _ => hx, ?_⟩
    intro z hz hz'
    have hz'' := hsub ⟨hW' (hz' 0), hz.1⟩
    intro j
    fin_cases j
    change B (.inl 0) < z (.inr 0) ∧ z (.inr 0) < B (.inr 0)
    rw [← hz.2]
    exact hz''

private theorem pull_spatial_graph {ι : Type} {U : Set (Fin n → ℝ)}
    (hg : SpatialGraph E U δ h) (p : Fin n → ι) (t r : ι) :
    DefPred E (fun z => z ∘ p ∈ U ∧ z t ∈ Ioo 0 δ ∧ h (z ∘ p, z t) = z r) :=
  dPull hg (Sum.elim p (Sum.elim (fun _ => t) (fun _ => r)))

private theorem definable_spatialPartial {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hg : SpatialGraph E U δ h) (hc : ContDiffOn ℝ 1 h (U ×ˢ Ioo 0 δ))
    (i : Fin n) : SpatialGraph E U δ (fun p => spatialPartial h i p.1 p.2) := by
  -- Encode the secant slope by an equation with the two graph values.
  let R : Set (((Fin n ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) → ℝ) :=
    {z | let y := z ∘ Sum.inl ∘ Sum.inl
         let t := z (.inl (.inr 0))
         let s := z (.inr (.inl 0))
         y ∈ U ∧ Function.update y i s ∈ U ∧ t ∈ Ioo 0 δ ∧ s ≠ y i ∧
           (h (Function.update y i s, t) - h (y,t)) / (s - y i) = z (.inr (.inr 0))}
  have hR : Definable E R := by
    let K := (Fin n ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)
    let p : Fin n → K := fun j => .inl (.inl j)
    let t : K := .inl (.inr 0)
    let s : K := .inr (.inl 0)
    let q : K := .inr (.inr 0)
    letI := Ring.compatibleRingOfRing ℝ
    have eqn : DefPred E (fun z : K ⊕ Fin 2 → ℝ =>
        z (.inr 1) = z (.inl q) * (z (.inl s) - z (.inl (p i))) + z (.inr 0)) := by
      simp only [sub_eq_add_neg]
      exact dRingEq (E := E) (Language.Term.var (.inr 1 : K ⊕ Fin 2))
        (Language.Term.var (.inl q) *
          (Language.Term.var (.inl s) + -Language.Term.var (.inl (p i))) +
          Language.Term.var (.inr 0))
    have h₁ := pull_spatial_graph (ι := K ⊕ Fin 2) hg (fun j => Sum.inl (p j)) (.inl t) (.inr 0)
    have h₂ := pull_spatial_graph (ι := K ⊕ Fin 2) hg
      (fun j => Sum.inl (if j = i then s else p j)) (.inl t) (.inr 1)
    have hn := dNot (dAnd (dLe (E := E) (Sum.inl s : K ⊕ Fin 2) (.inl (p i)))
      (dLe (.inl (p i)) (.inl s)))
    have hdef := dEx (dAnd h₁ (dAnd h₂ (dAnd hn eqn)))
    refine dCongr hdef (fun z => ?_)
    have hup : (fun j => z (if j = i then s else p j)) = Function.update (z ∘ p) i (z s) := by
      ext j
      simp only [Function.update_apply, Function.comp_apply]
      split <;> rfl
    change (z ∘ p ∈ U ∧ Function.update (z ∘ p) i (z s) ∈ U ∧ z t ∈ Ioo 0 δ ∧
      z s ≠ z (p i) ∧ (h (Function.update (z ∘ p) i (z s), z t) -
        h (z ∘ p, z t)) / (z s - z (p i)) = z q) ↔ _
    constructor
    · rintro ⟨hy, hu, ht, hs, hr⟩
      refine ⟨![h (z ∘ p, z t), h (Function.update (z ∘ p) i (z s), z t)], ?_⟩
      have he := (div_eq_iff (sub_ne_zero.mpr hs)).mp hr
      have hh : h (Function.update (z ∘ p) i (z s), z t) =
          z q * (z s - z (p i)) + h (z ∘ p, z t) := by linarith
      change (z ∘ p ∈ U ∧ z t ∈ Ioo 0 δ ∧ h (z ∘ p, z t) = _) ∧
        ((fun j => z (if j = i then s else p j)) ∈ U ∧ z t ∈ Ioo 0 δ ∧
         h ((fun j => z (if j = i then s else p j)), z t) = _) ∧
        ¬ (z s ≤ z (p i) ∧ z (p i) ≤ z s) ∧ _ = z q * (z s - z (p i)) + _
      rw [hup]
      exact ⟨⟨hy, ht, rfl⟩, ⟨hu, ht, rfl⟩, fun hh => hs (le_antisymm hh.1 hh.2), hh⟩
    · rintro ⟨w, hw⟩
      change ((z ∘ p ∈ U ∧ z t ∈ Ioo 0 δ ∧ h (z ∘ p, z t) = w 0) ∧
        ((fun j => z (if j = i then s else p j)) ∈ U ∧ z t ∈ Ioo 0 δ ∧
         h ((fun j => z (if j = i then s else p j)), z t) = w 1) ∧
        ¬ (z s ≤ z (p i) ∧ z (p i) ≤ z s) ∧
        w 1 = z q * (z s - z (p i)) + w 0) at hw
      rw [hup, ← le_antisymm_iff] at hw
      rcases hw with ⟨⟨hy, ht, h₀⟩, ⟨hu, _, h₁⟩, hn, he⟩
      refine ⟨hy, hu, ht, hn, (div_eq_iff (sub_ne_zero.mpr hn)).mpr ?_⟩
      rw [h₀, h₁, he, add_sub_cancel_right]
  have hl := definable_limit_family E hR
  let coord : ((Fin n ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) → (Fin n ⊕ (Fin 1 ⊕ Fin 1)) :=
    Sum.elim (Sum.elim Sum.inl (fun _ => .inr (.inl 0)))
      (Sum.elim (fun _ => .inl i) (fun _ => .inr (.inr 0)))
  -- Project the original graph to recover its domain.
  have hdom : DefPred E (fun z : Fin n ⊕ (Fin 1 ⊕ Fin 1) → ℝ =>
      z ∘ Sum.inl ∈ U ∧ z (.inr (.inl 0)) ∈ Ioo 0 δ) := by
    refine dCongr (dEx (κ := Fin 1) (pull_spatial_graph hg
      (fun j => Sum.inl (Sum.inl j : Fin n ⊕ (Fin 1 ⊕ Fin 1)))
      (.inl (.inr (.inl 0))) (Sum.inr 0))) ?_
    intro z
    exact ⟨fun ⟨hy, ht⟩ => ⟨fun _ => h (z ∘ Sum.inl, z (.inr (.inl 0))), hy, ht, rfl⟩,
      fun ⟨_, hy, ht, _⟩ => ⟨hy, ht⟩⟩
  refine dCongr (dAnd hdom (dPull hl coord)) (fun z => ?_)
  let y := z ∘ Sum.inl
  let t := z (.inr (.inl 0))
  let r := z (.inr (.inr 0))
  have hlim (hy : y ∈ U) (ht : t ∈ Ioo 0 δ) :
      graphLimit (fiber R ((z ∘ coord) ∘ Sum.inl))
        (fun _ => y i) (fun _ => r) ↔ spatialPartial h i y t = r := by
    have hset : fiber R ((z ∘ coord) ∘ Sum.inl) =
        {w : Fin 1 ⊕ Fin 1 → ℝ | w (.inl 0) ∈
          {s | Function.update y i s ∈ U ∧ s ≠ y i} ∧
          (h (Function.update y i (w (.inl 0)), t) - h (y,t)) /
            (w (.inl 0) - y i) = w (.inr 0)} := by
      ext w
      let s := w (.inl 0)
      let q := w (.inr 0)
      change (y ∈ U ∧ Function.update y i s ∈ U ∧ t ∈ Ioo 0 δ ∧ s ≠ y i ∧
        (h (Function.update y i s,t) - h (y,t)) / (s - y i) = q) ↔
        ((Function.update y i s ∈ U ∧ s ≠ y i) ∧
          (h (Function.update y i s,t) - h (y,t)) / (s - y i) = q)
      simp only [hy, ht, true_and, and_assoc]
    have hs := spatial_hasDerivAt hU hc i y (s := y i) (by simpa using hy) ht
    rw [Function.update_eq_self] at hs
    have hnear : {s | Function.update y i s ∈ U} ∈ 𝓝 (y i) :=
      (hasDerivAt_update y i (y i)).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simpa using hy))
    have hf : 𝓝[{s | Function.update y i s ∈ U ∧ s ≠ y i}] (y i) = 𝓝[≠] (y i) :=
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hnear)
    rw [hset, scalar_graphLimit_iff (f := fun s =>
      (h (Function.update y i s,t) - h (y,t)) / (s - y i)), hf]
    rw [hasDerivAt_iff_tendsto_slope] at hs
    have he : (fun s => slope (fun u => h (Function.update y i u, t)) (y i) s) =
        (fun s => (h (Function.update y i s, t) - h (y,t)) / (s - y i)) := by
      ext s
      rw [slope_def_field, Function.update_eq_self]
    rw [← he]
    exact ⟨fun H => (tendsto_nhds_unique hs H), fun H => H ▸ hs⟩
  exact ⟨fun ⟨hy, ht, hr⟩ => ⟨⟨hy, ht⟩, (hlim hy ht).2 hr⟩,
    fun ⟨⟨hy, ht⟩, hr⟩ => ⟨hy, ht, (hlim hy ht).1 hr⟩⟩

private theorem definable_bad {U : Set (Fin n → ℝ)} (hδ : 0 < δ)
    (hg : SpatialGraph E U δ h) :
    Definable E {y ∈ U | ¬ Tendsto (fun t => h (y,t)) (𝓝[>] 0) (𝓝 0)} := by
  have hlimit := definable_limit_family E hg
  have hatZero := dScalarSection
    (dPull hlimit (Sum.elim Sum.inl (fun _ => Sum.inr (0 : Fin 1)))) 0
  have hU : Definable E U := by
    have hG := dScalarSection (dPull hg
      (Sum.elim (fun j => Sum.inl (Sum.inl j : Fin n ⊕ Fin 1))
        (Sum.elim (fun _ : Fin 1 => Sum.inr (0 : Fin 1)) (fun _ : Fin 1 => Sum.inl (Sum.inr 0)))))
      (δ / 2)
    refine dCongr (dEx (κ := Fin 1) hG) (fun y => ?_)
    have ht : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
    exact ⟨fun hy => ⟨fun _ => h (y, δ / 2), hy, ht, rfl⟩,
      fun ⟨_, hy, _, _⟩ => hy⟩
  refine dCongr (dAnd hU (dNot hatZero)) (fun y => and_congr_right fun hy => not_congr ?_)
  let G : Set (Fin n ⊕ (Fin 1 ⊕ Fin 1) → ℝ) :=
    {z | z ∘ Sum.inl ∈ U ∧ z (.inr (.inl 0)) ∈ Ioo 0 δ ∧
      h (z ∘ Sum.inl, z (.inr (.inl 0))) = z (.inr (.inr 0))}
  have hf : fiber G y = {w : Fin 1 ⊕ Fin 1 → ℝ |
      w (.inl 0) ∈ Ioo 0 δ ∧ h (y, w (.inl 0)) = w (.inr 0)} := by
    ext w
    change (y ∈ U ∧ w (.inl 0) ∈ Ioo 0 δ ∧ h (y, w (.inl 0)) = w (.inr 0)) ↔ _
    simp [hy]
  change Tendsto (fun t => h (y,t)) (𝓝[>] 0) (𝓝 0) ↔
    graphLimit (fiber G y) (fun _ => 0) (fun _ => 0)
  rw [hf, scalar_graphLimit_iff (f := fun t => h (y,t)), nhdsWithin_Ioo_eq_nhdsGT hδ]

private theorem eventually_abs_ge {U : Set (Fin n → ℝ)} (ho : IsOMinimal E)
    (hg : SpatialGraph E U δ h) (hδ : 0 < δ) {y : Fin n → ℝ} (hy : y ∈ U)
    (hn : ¬ Tendsto (fun t => h (y,t)) (𝓝[>] 0) (𝓝 0)) :
    ∃ ε > 0, ∃ r > 0, r ≤ δ ∧ ∀ t ∈ Ioo 0 r, ε ≤ |h (y,t)| := by
  have hg' : DefPred E (fun z : Fin 2 → ℝ => z 0 ∈ Ioo 0 δ ∧ h (y,z 0) = z 1) := by
    letI := E.interpretation
    let f : (Fin 2 → ℝ) → (Fin n ⊕ (Fin 1 ⊕ Fin 1)) → ℝ :=
      fun z => Sum.elim y (Sum.elim (fun _ => z 0) (fun _ => z 1))
    have hf : (univ : Set ℝ).DefinableMap E.language f := by
      rintro (j | j | j)
      · exact scalar_const (y j)
      · exact scalar_coord 0
      · exact scalar_coord 1
    exact dCongr (hg.preimage_map hf) (fun z => by simp [f, hy])
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε, hε, hn⟩ := hn
  let S := {t ∈ Ioo 0 δ | h (y,t) ∈ Ioo (-ε) ε}
  have hS : Definable₁ E S :=
    dEval (f := fun t => h (y,t)) hg' (0 : Fin 1) (P := fun _ v => v ∈ Ioo (-ε) ε)
      (dMember (dIoo' E (-ε) ε) (Sum.inr 0))
  obtain ⟨r, hr, hs | hs⟩ := stableRight_definable ho hS 0
  · exact False.elim (hn ((nhdsGT_basis 0).eventually_iff.mpr
      ⟨r, hr, fun t ht => by
        change ¬ ε ≤ dist (h (y,t)) 0
        rw [not_le, Real.dist_eq, sub_zero, abs_lt]
        exact (hs ht).2⟩))
  · refine ⟨ε, hε, min r δ, lt_min hr hδ, min_le_right _ _, fun t ht => ?_⟩
    have hnot := hs (show t ∈ Ioo 0 r from ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
    apply le_of_not_gt
    intro hlt
    exact hnot ⟨⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, abs_lt.mp hlt⟩

private theorem spatialPartial_continuousOn {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hc : ContDiffOn ℝ 1 h (U ×ˢ Ioo 0 δ)) (i : Fin n) :
    ContinuousOn (fun p => spatialPartial h i p.1 p.2) (U ×ˢ Ioo 0 δ) := by
  exact (hc.continuousOn_fderiv_of_isOpen (hU.prod isOpen_Ioo) le_rfl).clm_apply
    continuousOn_const

private theorem not_uniform_partial_bound {U V : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hV : IsOpen V) (hne : V.Nonempty) (hVU : V ⊆ U)
    (hc : ContDiffOn ℝ 1 h (U ×ˢ Ioo 0 δ)) (i : Fin n)
    (hlim : ∀ y ∈ U, Tendsto (fun t => h (y,t)) (𝓝[>] 0) (𝓝 0))
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrδ : r ≤ δ)
    (hb : ∀ y ∈ V, ∀ t ∈ Ioo 0 r, ε ≤ |spatialPartial h i y t|) : False := by
  obtain ⟨y, hy⟩ := hne
  let p := Function.update y i
  have hp : Continuous p := by
    exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_update y i s).continuousAt
  have hy' : p (y i) ∈ V := by simpa [p] using hy
  obtain ⟨l, u, hmem, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hp.continuousAt.preimage_mem_nhds (hV.mem_nhds hy'))
  obtain ⟨b', hb₁, hb₂⟩ := exists_between hmem.2
  have hseg : ∀ s ∈ Icc (y i) b', p s ∈ V := fun s hs =>
    hsub ⟨hmem.1.trans_le hs.1, hs.2.trans_lt hb₂⟩
  have hb' : p b' ∈ U := hVU (hseg b' ⟨hb₁.le, le_rfl⟩)
  have hl' : p (y i) ∈ U := hVU hy'
  have hmvt : ∀ t ∈ Ioo 0 r, ε * (b' - y i) ≤ |h (p b', t) - h (p (y i), t)| := by
    intro t ht
    have htδ : t ∈ Ioo 0 δ := ⟨ht.1, ht.2.trans_le hrδ⟩
    have hd s (hs : s ∈ Icc (y i) b') :=
      spatial_hasDerivAt hU hc i y (hVU (hseg s hs)) htδ
    obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope (fun u => h (p u,t)) hb₁
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    have hbound := hb (p s) (hseg s (Ioo_subset_Icc_self hs)) t ht
    rw [← (hd s (Ioo_subset_Icc_self hs)).deriv, he, abs_div,
      abs_of_pos (sub_pos.mpr hb₁)] at hbound
    exact (le_div_iff₀ (sub_pos.mpr hb₁)).mp hbound
  have hl := ((hlim _ hb').sub (hlim _ hl')).abs
  simp only [sub_self, abs_zero] at hl
  have hlt := hl.eventually (gt_mem_nhds (mul_pos hε (sub_pos.mpr hb₁)))
  obtain ⟨t, ht, ht'⟩ := (hlt.and (Ioo_mem_nhdsGT hr)).exists
  exact (not_lt_of_ge (hmvt t ht')) ht

private theorem interior_bad_empty {i : Fin n} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (ho : IsOMinimal E) (hδ : 0 < δ)
    (hg : SpatialGraph E U δ (fun p => spatialPartial h i p.1 p.2))
    (hc : ContDiffOn ℝ 1 h (U ×ˢ Ioo 0 δ))
    (hlim : ∀ y ∈ U, Tendsto (fun t => h (y,t)) (𝓝[>] 0) (𝓝 0)) :
    ¬ (interior {y ∈ U | ¬ Tendsto (spatialPartial h i y) (𝓝[>] 0) (𝓝 0)}).Nonempty := by
  intro hn
  let W := interior {y ∈ U | ¬ Tendsto (spatialPartial h i y) (𝓝[>] 0) (𝓝 0)}
  have hW : IsOpen W := isOpen_interior
  have hWU : W ⊆ U := interior_subset.trans (fun _ hy => hy.1)
  letI : Nonempty W := hn.to_subtype
  letI : BaireSpace W := hW.baireSpace
  -- Baire category makes the positive bound and the initial interval uniform.
  let cutoff (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hp (k : ℕ) : 0 < cutoff k := by dsimp [cutoff]; positivity
  let A (k : ℕ) : Set W :=
    {y | ∀ t ∈ Ioo 0 (min δ (cutoff k)), cutoff k ≤ |spatialPartial h i y.val t|}
  have hclosed (k : ℕ) : IsClosed (A k) := by
    rw [show A k = ⋂ t : Ioo 0 (min δ (cutoff k)),
        {y : W | cutoff k ≤ |spatialPartial h i y.val t.val|} by ext y; simp [A]
    ]
    apply isClosed_iInter
    intro t
    apply isClosed_le continuous_const
    apply Continuous.abs
    have hmap : Continuous (fun y : W => (y.val, t.val)) :=
      continuous_subtype_val.prodMk continuous_const
    exact (spatialPartial_continuousOn hU hc i).comp_continuous hmap
      (fun y => ⟨hWU y.property, t.property.1, t.property.2.trans_le (min_le_left _ _)⟩)
  have hcover : ⋃ k, A k = univ := by
    apply eq_univ_of_forall
    intro y
    have hy := interior_subset y.property
    obtain ⟨ε, hε, r, hr, _, hb⟩ := eventually_abs_ge ho hg hδ hy.1 hy.2
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hε hr)
    refine mem_iUnion.mpr ⟨k, fun t ht => ?_⟩
    have hk' : cutoff k < min ε r := hk
    exact (hk'.trans_le (min_le_left _ _)).le.trans
      (hb t ⟨ht.1, ht.2.trans ((min_le_right δ (cutoff k)).trans_lt
        (hk'.trans_le (min_le_right _ _)))⟩)
  obtain ⟨k, hk⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let V : Set (Fin n → ℝ) := Subtype.val '' interior (A k)
  have hV : IsOpen V := hW.isOpenMap_subtype_val _ isOpen_interior
  refine not_uniform_partial_bound hU hV (hk.image _) (fun _ ⟨y, _, he⟩ => he ▸ hWU y.property)
    hc i hlim (hp k) (lt_min hδ (hp k)) (min_le_left _ _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact interior_subset hy

/-- A definable scalar family vanishing pointwise has spatial partials
vanishing outside definable sets of smaller dimension. -/
theorem tame_spatial_derivative : tameDerivativeStatement.{v,w} := by
  intro E ho n a b δ h hδ hg hc hlim i
  let U := openBox a b
  let bad := {y ∈ U | ¬ Tendsto (spatialPartial h i y) (𝓝[>] 0) (𝓝 0)}
  have hU : IsOpen U := isOpen_coordinateBox
  have hd := definable_spatialPartial hU hg hc i
  have hb : Definable E bad := definable_bad hδ hd
  refine ⟨hb, lt_of_le_of_ne (intrinsic_dimension_le_ambient E ho bad) ?_⟩
  intro he
  have ht : Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n =
      (inferInstance : TopologicalSpace (Fin n → ℝ)) := by
    unfold Specs.JointGeometry.GEO13_RCF.coordinateTopology
    rw [← OrderTopology.topology_eq_generate_intervals (α := ℝ)]
  have hi := (intrinsic_dimension_full_iff_interior E ho hb).mp he
  rw [ht] at hi
  exact interior_bad_empty hU ho hδ hd hc hlim hi

end

end JointGeometry.GEO13
