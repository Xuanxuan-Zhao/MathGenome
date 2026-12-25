import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C06_03
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13

open Set Filter Topology FirstOrder
open Specs.JointGeometry.GEO13_C06_01
open Specs.JointGeometry.GEO13_C06_03

theorem definable_choice_for_family : choiceStatement.{u,v,w,i} := definable_choice

theorem definable_closed_bounded_image : imageStatement.{u,v,w} := closed_bounded_image

theorem definable_closed_projection : projectionStatement.{u,v,w} := closed_projection

open private D dCongr dPull dAnd dNot dEx dFiniteAll dScalarSection
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dRingEq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice
open private definable_openInterval from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_01
open private dRadius dMulEqOne definable_scalar_coordinate bounded_scalar_lower_limit
  box_mem_nhds approach_tendsto from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections

universe u v w

private abbrev fieldOrderTopology {F : Type u} [Preorder F] : TopologicalSpace F :=
  Preorder.topology F
attribute [local instance] fieldOrderTopology

private theorem fieldHasOrderTopology {F : Type u} [Preorder F] : OrderTopology F := ⟨rfl⟩
attribute [local instance] fieldHasOrderTopology

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

private abbrev unitInterval (F : Type*) [Zero F] [One F] [Preorder F] :=
  Ioo (0 : F) 1

private theorem openInterval_unit :
    Specs.JointGeometry.GEO13_OMin.openInterval ((0 : F) : WithBot F) ((1 : F) : WithTop F) =
      unitInterval F := by
  ext t
  change ((0 : F) : WithBot F) < ↑t ∧ (↑t : WithTop F) < ↑(1 : F) ↔ _
  simp [unitInterval]

private theorem definable_unit (E : Expansion.{u,v,w} F) : Definable₁ E (unitInterval F) := by
  rw [← openInterval_unit]
  exact definable_openInterval E _ _

private abbrev CurveDefinable (E : Expansion.{u,v,w} F) {n : ℕ} (q : F → Fin n → F) :=
  DefinableMap E (fun x : {z : Fin 1 → F // z 0 ∈ unitInterval F} => q (x.val 0))

private theorem bounded_curve_limit (ho : IsOMinimal E) {n : ℕ} {q : F → Fin n → F}
    (hq : CurveDefinable E q) {B : F}
    (hB : ∀ t ∈ unitInterval F, ∀ j, |q t j| ≤ B) :
    ∃ a : Fin n → F, Tendsto q (𝓝[unitInterval F] 0) (𝓝 a) := by
  have hL : lowerEndpointFilter ((0 : F) : WithBot F) ((1 : F) : WithTop F) =
      𝓝[unitInterval F] 0 := by
    rw [lowerEndpointFilter.eq_def, openInterval_unit]
    rfl
  have hne : (Specs.JointGeometry.GEO13_OMin.openInterval
      ((0 : F) : WithBot F) ((1 : F) : WithTop F)).Nonempty := by
    rw [openInterval_unit]
    exact nonempty_Ioo.mpr zero_lt_one
  have hfilter : (lowerEndpointFilter ((0 : F) : WithBot F) ((1 : F) : WithTop F)).NeBot := by
    rw [hL]
    exact left_nhdsWithin_Ioo_neBot zero_lt_one
  have hcoord (j : Fin n) : ∃ a : F,
      Tendsto (fun t => q t j) (𝓝[unitInterval F] 0) (𝓝 a) := by
    have hg := definable_scalar_coordinate (I := unitInterval F) (q := q)
      (f := fun x => q (x.val 0)) hq (fun _ _ => rfl) j
    rw [← hL]
    apply bounded_scalar_lower_limit (B := B) ho hne hfilter
    · rw [← openInterval_unit] at hg
      exact hg
    · intro t ht
      exact hB t ((openInterval_unit (F := F)) ▸ ht) j
  choose a ha using hcoord
  exact ⟨a, tendsto_pi_nhds.mpr ha⟩

private theorem curve_continuous_initial (ho : IsOMinimal E) {n : ℕ} {q : F → Fin n → F}
    (hq : CurveDefinable E q) :
    ∃ d : F, 0 < d ∧ d ≤ 1 ∧ ContinuousOn q (Ioo 0 d) := by
  classical
  have hpartition (j : Fin n) := (monotonicity_and_one_sided_limits E ho
    (s := unitInterval F) (f := fun t => q t j) ordConnected_Ioo
    (definable_scalar_coordinate (q := q) hq (fun _ _ => rfl) j)).1
  choose cuts hcuts using hpartition
  let endpoints := insert (1 : F) (Finset.univ.biUnion cuts)
  have hn : endpoints.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let d := endpoints.min' hn
  have hdmem : d ∈ endpoints := Finset.min'_mem _ _
  have hd : 0 < d := by
    rcases Finset.mem_insert.mp hdmem with he | he
    · rw [he]
      exact zero_lt_one
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
      exact ((hcuts j).1 hj).1
  have hd1 : d ≤ 1 :=
    Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨d, hd, hd1, continuousOn_pi.mpr fun j => ?_⟩
  apply ((hcuts j).2 (Ioo 0 d) (nonempty_Ioo.mpr hd) ordConnected_Ioo ?_).1
  intro t ht
  refine ⟨⟨ht.1, ht.2.trans_le hd1⟩, fun hmem => ?_⟩
  exact (not_lt_of_ge (Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem⟩)))) ht.2

private theorem dScale {ι : Type*} (a b : ι) (d : F) :
    D E (fun z => z a = d * z b) := by
  letI := Ring.compatibleRingOfRing F
  have h := dRingEq (E := E) (Language.Term.var (.inl a : ι ⊕ Fin 1))
    (Language.Term.var (.inr 0) * Language.Term.var (.inl b))
  exact dScalarSection h d

private theorem definable_rescaled_curve {n : ℕ} {q : F → Fin n → F}
    (hq : CurveDefinable E q) {d : F}
    (hscale : MapsTo (fun t => d * t) (unitInterval F) (unitInterval F)) :
    CurveDefinable E (fun t => q (d * t)) := by
  let e : Fin 1 ⊕ Fin n → (Fin 1 ⊕ Fin n) ⊕ Fin 1 :=
    Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  apply dCongr (dAnd (dPull (definable_unit E) Sum.inl)
    (dEx (dAnd (dPull hq e) (dScale (.inr 0) (.inl (.inl 0)) d))))
  intro z
  rw [← Sum.elim_comp_inl_inr z]
  generalize (z ∘ Sum.inl) = x
  generalize (z ∘ Sum.inr) = y
  change (∃ p : {z : Fin 1 → F // z 0 ∈ unitInterval F},
    Sum.elim x y ∘ Sum.inl = p.val ∧ Sum.elim x y ∘ Sum.inr = q (d * p.val 0)) ↔
    x 0 ∈ unitInterval F ∧ ∃ w : Fin 1 → F,
      (∃ p : {z : Fin 1 → F // z 0 ∈ unitInterval F},
        Sum.elim w y ∘ Sum.inl = p.val ∧ Sum.elim w y ∘ Sum.inr = q (p.val 0)) ∧
      w 0 = d * x 0
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · rintro ⟨⟨_, hx⟩, rfl, rfl⟩
    exact ⟨hx, fun _ => d * x 0, ⟨⟨_, hscale hx⟩, rfl, rfl⟩, rfl⟩
  · rintro ⟨hx, w, ⟨p, rfl, hy⟩, hw⟩
    exact ⟨⟨x, hx⟩, rfl, hy.trans (congrArg q hw)⟩

/-- Choose in each fiber, then rescale a common interval of coordinate continuity. -/
private theorem select_continuous_curve (ho : IsOMinimal E) {n : ℕ}
    {P : F → (Fin n → F) → Prop}
    (hP : D E (fun z : Fin 1 ⊕ Fin n → F => P (z (.inl 0)) (z ∘ Sum.inr)))
    (hne : ∀ t ∈ unitInterval F, ∃ y, P t y) :
    ∃ q : F → Fin n → F, ∃ d : F, 0 < d ∧ d ≤ 1 ∧
      CurveDefinable E q ∧ ContinuousOn q (unitInterval F) ∧
      ∀ t ∈ unitInterval F, P (d * t) (q t) := by
  classical
  obtain ⟨f, hf, hmem⟩ := definable_choice E ho (definable_unit E) hP
    (fun x hx => hne (x 0) hx)
  let p : F → Fin n → F :=
    fun t => if ht : t ∈ unitInterval F then f ⟨fun _ => t, ht⟩ else 0
  have hp (t : F) (ht : t ∈ unitInterval F) : p t = f ⟨fun _ => t, ht⟩ := dite_eq_left ht
  have hpx (x : {z : Fin 1 → F // z 0 ∈ unitInterval F}) : p (x.val 0) = f x := by
    rw [hp _ x.property]
    congr 1
    apply Subtype.ext
    funext j
    rw [Fin.eq_zero j]
  have hpd : CurveDefinable E p := by
    exact (congrArg (fun g : {z : Fin 1 → F // z 0 ∈ unitInterval F} → Fin n → F =>
      DefinableMap E g) (funext hpx)).mpr hf
  obtain ⟨d, hd, hd1, hc⟩ := curve_continuous_initial ho hpd
  have hscale : MapsTo (fun t => d * t) (unitInterval F) (Ioo 0 d) :=
    fun t ht => ⟨mul_pos hd ht.1, (mul_lt_mul_of_pos_left ht.2 hd).trans_eq (mul_one d)⟩
  have hsub : Ioo (0 : F) d ⊆ unitInterval F := Ioo_subset_Ioo_right hd1
  refine ⟨fun t => p (d * t), d, hd, hd1,
    definable_rescaled_curve hpd (fun t ht => hsub (hscale ht)),
    hc.comp' (continuous_const.mul continuous_id).continuousOn hscale, ?_⟩
  intro t ht
  have ht' : d * t ∈ unitInterval F := hsub (hscale ht)
  change P (d * t) (p (d * t))
  rw [hp _ ht']
  exact hmem ⟨fun _ => d * t, ht'⟩


private theorem closed_of_curve_limits (ho : IsOMinimal E)
    {n : ℕ} {s : Set (Fin n → F)} (hs : Definable E s)
    (h : ∀ q : F → Fin n → F, CurveDefinable E q → ContinuousOn q (unitInterval F) →
      MapsTo q (unitInterval F) s → ∃ a ∈ s, Tendsto q (𝓝[unitInterval F] 0) (𝓝 a)) :
    IsClosed s := by
  apply isClosed_of_closure_subset
  intro a ha
  let P (t : F) (x : Fin n → F) := x ∈ s ∧ x ∈ boxAround a t
  have hd : D E (fun z : Fin 1 ⊕ Fin n → F => P (z (.inl 0)) (z ∘ Sum.inr)) :=
    dAnd (dPull hs Sum.inr)
      (dFiniteAll fun j : Fin n => dRadius (.inl 0 : Fin 1 ⊕ Fin n) (.inr j) (a j))
  have hne (t : F) (ht : t ∈ unitInterval F) : ∃ x, P t x := by
    obtain ⟨x, hx, hxs⟩ := mem_closure_iff_nhds.mp ha _ (box_mem_nhds ht.1)
    exact ⟨x, hxs, hx⟩
  obtain ⟨q, d, _, hd1, hq, hc, hp⟩ := select_continuous_curve ho hd hne
  obtain ⟨b, hb, hlim⟩ := h q hq hc (fun t ht => (hp t ht).1)
  have haLim : Tendsto q (𝓝[unitInterval F] 0) (𝓝 a) := by
    apply approach_tendsto
    intro t ht j
    have hdt : d * t ≤ t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 ht.1.le
    obtain ⟨hl, hr⟩ := (hp t ht).2 j
    exact ⟨(sub_le_sub_left hdt _).trans_lt hl, hr.trans_le (add_le_add_right hdt _)⟩
  haveI : (𝓝[unitInterval F] (0 : F)).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  rwa [tendsto_nhds_unique haLim hlim]

private theorem coordinate_bound_of_curve_limits (ho : IsOMinimal E)
    {n : ℕ} {s : Set (Fin n → F)} (hs : Definable E s)
    (h : ∀ q : F → Fin n → F, CurveDefinable E q → ContinuousOn q (unitInterval F) →
      MapsTo q (unitInterval F) s → ∃ a ∈ s, Tendsto q (𝓝[unitInterval F] 0) (𝓝 a))
    (j : Fin n) : ∃ B : F, ∀ x ∈ s, |x j| ≤ B := by
  classical
  by_contra! hu
  let P (t : F) (x : Fin n → F) :=
    x ∈ s ∧ ∃ b : F, t * b = 1 ∧ ¬ (0 - b < x j ∧ x j < 0 + b)
  have hd : D E (fun z : Fin 1 ⊕ Fin n → F => P (z (.inl 0)) (z ∘ Sum.inr)) := by
    apply dAnd (dPull hs Sum.inr)
    let t : (Fin 1 ⊕ Fin n) ⊕ Fin 1 := .inl (.inl 0)
    let b : (Fin 1 ⊕ Fin n) ⊕ Fin 1 := .inr 0
    refine dCongr (dEx (dAnd (dMulEqOne t b)
      (dNot (dRadius (.inr 0) (.inl (.inr j)) 0)))) ?_
    intro z
    exact ⟨fun ⟨b, hb⟩ => ⟨fun _ => b, hb⟩, fun ⟨b, hb⟩ => ⟨b 0, hb⟩⟩
  have hne (t : F) (ht : t ∈ unitInterval F) : ∃ x, P t x := by
    obtain ⟨x, hx, hxj⟩ := hu t⁻¹
    refine ⟨x, hx, t⁻¹, mul_inv_cancel₀ ht.1.ne', ?_⟩
    simpa only [zero_add, zero_sub, ← abs_lt] using not_lt_of_ge hxj.le
  obtain ⟨q, d, hdpos, _, hq, hc, hp⟩ := select_continuous_curve ho hd hne
  obtain ⟨a, _, ha⟩ := h q hq hc (fun t ht => (hp t ht).1)
  let L := 𝓝[unitInterval F] (0 : F)
  haveI : L.NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  have ht0 : Tendsto (fun t : F => t) L (𝓝 0) := nhdsWithin_le_nhds
  have hdt : Tendsto (fun t : F => d * t) L (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := d)).mul ht0
  have hqj := (tendsto_pi_nhds.mp ha j).abs
  have hlim : Tendsto (fun t => (d * t) * |q t j|) L (𝓝 0) := by
    simpa only [zero_mul] using hdt.mul hqj
  have he : ∀ᶠ t in L, (d * t) * |q t j| ∈ Ici (1 : F) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : F)) (s := unitInterval F)] with t ht
    obtain ⟨b, hb, hbj⟩ := (hp t ht).2
    have hle : b ≤ |q t j| := by
      rw [zero_sub, zero_add, ← abs_lt, not_lt] at hbj
      exact hbj
    rw [mem_Ici, ← hb]
    exact mul_le_mul_of_nonneg_left hle (mul_pos hdpos ht.1).le
  exact (not_le_of_gt (zero_lt_one : (0 : F) < 1)) (isClosed_Ici.mem_of_tendsto hlim he)

theorem closed_bounded_iff_curve_limits : curveCriterionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n s hs
  constructor
  · rintro ⟨hclosed, B, hB⟩ q hq _ hqs
    obtain ⟨a, ha⟩ := bounded_curve_limit ho hq (B := B)
      (fun t ht j => hB _ (hqs ht) j)
    haveI : (𝓝[unitInterval F] (0 : F)).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
    refine ⟨a, hclosed.mem_of_tendsto ha ?_, ha⟩
    filter_upwards [self_mem_nhdsWithin (a := (0 : F)) (s := unitInterval F)] with t ht
    exact hqs ht
  · intro h
    refine ⟨closed_of_curve_limits ho hs h, ?_⟩
    choose b hb using coordinate_bound_of_curve_limits ho hs h
    refine ⟨∑ j : Fin n, max 0 (b j), fun x hx j => ?_⟩
    exact (hb j x hx).trans <| (le_max_right 0 (b j)).trans <|
      Finset.single_le_sum (fun i _ => le_max_left 0 (b i)) (Finset.mem_univ j)

end JointGeometry.GEO13
