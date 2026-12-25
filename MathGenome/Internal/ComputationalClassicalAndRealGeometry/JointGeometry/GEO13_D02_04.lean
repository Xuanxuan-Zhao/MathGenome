import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C05_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LocalEuler
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CompactEuler
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13_D02_04

open Set Topology
open OrderedRing Homology.Specs LocalEuler.Specs
open Specs.JointGeometry.GEO13_C05_04
open Specs.JointGeometry.GEO13_D02_04
open Specs.JointGeometry.GEO13_OMin (pureExpansion Definable DefinableMap)
open Specs.JointGeometry.GEO13_EulerIntegral (eulerCharacteristic)
open GEO13_Pure (definableIffSemialgebraic definableMapIffSemialgebraicMap)

open private radius_nonneg radius_sq radius_eq_zero radius_scale
  abs_coord_le_radius definable_sphere
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C05_04
open private dAnd dPull dCongr from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private coneQuotient_isQuotientMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LocalEuler
open private singularEuler_homeomorph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CompactEuler

noncomputable section

local instance : IsRealClosed ℝ :=
  IsRealClosed.of_linearOrderedField
    (fun hx => Real.isSquare_iff.mpr hx)
    (fun hp => D07.Appendix.RealOddExtensions.odd_polynomial_has_real_zero _ hp)

abbrev radialLink := @Specs.JointGeometry.GEO13_D02_04.radialLink

variable {n k : ℕ}

private theorem radius_eq_sqrt (a x : Fin n → ℝ) :
    radius a x = Real.sqrt (∑ j, (x j - a j)^2) := by
  rw [← radius_sq, Real.sqrt_sq (radius_nonneg a x)]

private theorem link_eq (X : Set (Fin n → ℝ)) (a : Fin n → ℝ) (r : ℝ) :
    radialLink X a r = sphere a r ∩ X := by
  ext x
  simp [Specs.JointGeometry.GEO13_D02_04.radialLink, sphere, radius_eq_sqrt, and_comm]

private theorem continuous_real_radius (a : Fin n → ℝ) : Continuous (radius a) := by
  simp only [show radius a = fun x => Real.sqrt (∑ j, (x j - a j)^2) from
    funext (radius_eq_sqrt a)]
  fun_prop

private theorem isCompact_link {X : Set (Fin n → ℝ)} (hX : IsClosed X)
    (a : Fin n → ℝ) (r : ℝ) : IsCompact (radialLink X a r) := by
  rw [link_eq]
  apply (isCompact_univ_pi (fun j : Fin n => isCompact_Icc
    (a := a j - r) (b := a j + r))).of_isClosed_subset
  · exact (isClosed_eq (continuous_real_radius a) continuous_const).inter hX
  · intro x hx
    refine mem_pi.mpr fun j _ => ?_
    have h := abs_coord_le_radius a x j
    rw [show radius a x = r from hx.1, abs_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem semialgebraic_link {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X)
    (a : Fin n → ℝ) (r : ℝ) : IsSemialgebraic (radialLink X a r) := by
  rw [link_eq]
  exact (definableIffSemialgebraic _).mp (dAnd (definable_sphere (E := pureExpansion ℝ) a r)
    ((definableIffSemialgebraic _).mpr hX))

/-- Flatten two nested subspaces to a subspace of the original ambient space. -/
private def flatten {T : Type*} [TopologicalSpace T] (S B : Set T) :
    {x : S // x.val ∈ B} ≃ₜ (S ∩ B : Set T) where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem realRadialData (a : Fin n → ℝ) (A : Fin k → Set (Fin n → ℝ))
    (hA : ∀ i, IsSemialgebraic (A i)) :
    ∃ r : ℝ, 0 < r ∧
      (∃ h : closedBall a r ≃ₜ closedBall a r,
        (∀ x, x.val = a → (h x).val = a) ∧
        ∀ i x, x.val ∈ markedCone a r (A i) ↔ (h x).val ∈ A i) ∧
      ∀ s t : ℝ, 0 < s → s ≤ r → 0 < t → t ≤ r →
        ∃ h : sphere a s ≃ₜ sphere a t,
          IsSemialgebraicMap (fun x => (h x).val) ∧
          ∀ i x, x.val ∈ A i ↔ (h x).val ∈ A i := by
  have h := GEO13_C05_04.semialgebraic_radial_conical a A hA
  unfold HasRadialConicalStructure at h
  dsimp only at h
  rw [← OrderTopology.topology_eq_generate_intervals (α := ℝ)] at h
  obtain ⟨r, hr, ⟨f, _, _, hf, hm⟩, hs⟩ := h
  exact ⟨r, hr, ⟨f, hf, hm⟩, hs⟩

private theorem restrict_semialgebraic {D B : Set (Fin n → ℝ)} (hB : IsSemialgebraic B)
    (f : D → Fin n → ℝ) (hf : IsSemialgebraicMap f)
    {D' : Set (Fin n → ℝ)} (hD' : D' = D ∩ B) :
    IsSemialgebraicMap (fun x : D' => f ⟨x.val, (show x.val ∈ D ∩ B from hD' ▸ x.property).1⟩) := by
  subst D'
  unfold IsSemialgebraicMap
  apply (definableIffSemialgebraic _).mp
  refine dCongr (dAnd ((definableIffSemialgebraic _).mpr hf)
    (dPull ((definableIffSemialgebraic _).mpr hB) (Fin.castAdd n))) ?_
  intro z
  change (∃ x : (D ∩ B : Set (Fin n → ℝ)), Fin.append x.val (f ⟨x.val, x.property.1⟩) = z) ↔
    (∃ x : D, Fin.append x.val (f x) = z) ∧ z ∘ Fin.castAdd n ∈ B
  have hleft (x y : Fin n → ℝ) : Fin.append x y ∘ Fin.castAdd n = x :=
    funext (Fin.append_left x y)
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨⟨x.val, x.property.1⟩, rfl⟩, by simpa only [hleft] using x.property.2⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨⟨x.val, x.property, by simpa only [hleft] using hx⟩, rfl⟩

private theorem restrict_sphere_homeomorph {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X)
    {a : Fin n → ℝ} {r s : ℝ} (h : sphere a r ≃ₜ sphere a s)
    (hd : IsSemialgebraicMap (fun x => (h x).val))
    (hx : ∀ x, x.val ∈ X ↔ (h x).val ∈ X) :
    ∃ e : radialLink X a r ≃ₜ radialLink X a s,
      IsSemialgebraicMap (fun x => (e x).val) ∧
      ∀ x, (e x).val = (h ⟨x.val, (show x.val ∈ sphere a r ∩ X from link_eq X a r ▸ x.property).1⟩).val := by
  let e := (Homeomorph.setCongr (link_eq X a r)).trans
    ((flatten (sphere a r) X).symm.trans ((h.subtype hx).trans
      ((flatten (sphere a s) X).trans (Homeomorph.setCongr (link_eq X a s).symm))))
  exact ⟨e, restrict_semialgebraic hX _ hd (link_eq X a r), fun _ => rfl⟩

theorem compatibleLinks : compatibleLinksStatement := by
  intro n k X a _ hX _ A hA
  let B : Fin (k+1) → Set (Fin n → ℝ) := Fin.cons X A
  have hB : ∀ i, IsSemialgebraic (B i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [B] using hX
    · simpa [B] using hA j
  obtain ⟨ε, hε, _, hs⟩ := realRadialData a B hB
  refine ⟨ε, hε, fun r s hr hr' hs' hs'' => ?_⟩
  obtain ⟨h, hd, hm⟩ := hs r s hr hr'.le hs' hs''.le
  obtain ⟨e, he, heq⟩ := restrict_sphere_homeomorph hX h hd (hm 0)
  exact ⟨e, he, fun i x => by
    rw [heq]
    simpa only [B, Fin.cons_succ] using
      hm i.succ ⟨x.val, (show x.val ∈ sphere a r ∩ X from link_eq X a r ▸ x.property).1⟩⟩

private def conePoint {X : Set (Fin n → ℝ)} {a : Fin n → ℝ} {r : ℝ} :
    ClosedCone (radialLink X a r) → (Fin n → ℝ)
  | none => a
  | some (x, t) => radialScale a t.val.val x.val

private theorem conePoint_continuous {X : Set (Fin n → ℝ)} {a : Fin n → ℝ} {r : ℝ} :
    Continuous (conePoint (X := X) (a := a) (r := r)) := by
  apply (coneQuotient_isQuotientMap (L := radialLink X a r)).continuous_iff.mpr
  apply continuous_sum_dom.mpr
  refine ⟨continuous_const, ?_⟩
  have h : (fun p : radialLink X a r × unitInterval =>
      conePoint (coneQuotient (radialLink X a r) (.inr p))) =
      fun p => radialScale a p.2.val p.1.val := by
    funext p
    by_cases ht : p.2 = 0
    · have hq : coneQuotient (radialLink X a r) (.inr p) = vertex _ := by
        unfold coneQuotient vertex
        exact dite_eq_left ht
      rw [hq]
      funext j
      change a j = a j + p.2.val * (p.1.val j - a j)
      simp [ht]
    · simp [coneQuotient, conePoint, ht]
  change Continuous (fun p : radialLink X a r × unitInterval =>
    conePoint (coneQuotient (radialLink X a r) (.inr p)))
  rw [h]
  apply continuous_pi
  intro j
  have ht : Continuous (fun p : radialLink X a r × unitInterval => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hx : Continuous (fun p : radialLink X a r × unitInterval => p.1.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  exact continuous_const.add (ht.mul (hx.sub continuous_const))

private theorem positive_height (t : PositiveHeight) : 0 < (t.val.val : ℝ) :=
  lt_of_le_of_ne t.val.property.1 (fun h => t.property (Subtype.ext h.symm))

private theorem conePoint_radius {X : Set (Fin n → ℝ)} {a : Fin n → ℝ} {r : ℝ}
    (x : radialLink X a r) (t : PositiveHeight) :
    radius a (conePoint (some (x, t))) = t.val.val * r := by
  change radius a (radialScale a t.val.val x.val) = _
  rw [radius_scale a x.val t.val.property.1]
  rw [(show x.val ∈ sphere a r ∩ X from link_eq X a r ▸ x.property).1]

private theorem conePoint_injective {X : Set (Fin n → ℝ)} {a : Fin n → ℝ} {r : ℝ}
    (hr : 0 < r) : Function.Injective (conePoint (X := X) (a := a) (r := r)) := by
  have hne (x : radialLink X a r) (t : PositiveHeight) :
      conePoint (some (x, t)) ≠ a := by
    intro h
    have hrad := conePoint_radius x t
    rw [h, (radius_eq_zero a a).mpr rfl] at hrad
    exact (mul_pos (positive_height t) hr).ne' hrad.symm
  intro z w h
  cases z with
  | none =>
    cases w with
    | none => rfl
    | some p => exact (hne p.1 p.2 h.symm).elim
  | some p =>
    cases w with
    | none => exact (hne p.1 p.2 h).elim
    | some q =>
      have hrad := congrArg (radius a) h
      rw [conePoint_radius p.1 p.2, conePoint_radius q.1 q.2] at hrad
      have ht : p.2 = q.2 :=
        Subtype.ext (Subtype.ext (mul_right_cancel₀ hr.ne' hrad))
      have hx : p.1 = q.1 := by
        apply Subtype.ext
        funext j
        have hj := congrFun h j
        change a j + p.2.val.val * (p.1.val j - a j) =
          a j + q.2.val.val * (q.1.val j - a j) at hj
        rw [← ht] at hj
        exact add_right_cancel (mul_left_cancel₀ (positive_height p.2).ne'
          (add_left_cancel hj) : p.1.val j + -a j = q.1.val j + -a j)
      exact congrArg some (Prod.ext hx ht)

private theorem conePoint_range {X : Set (Fin n → ℝ)} {a : Fin n → ℝ} {r : ℝ}
    (ha : a ∈ X) : range (conePoint (X := X) (a := a) (r := r)) = markedCone a r X := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    cases z with
    | none => exact Or.inl ⟨rfl, ha⟩
    | some p => exact Or.inr ⟨p.2.val.val, ⟨positive_height p.2, p.2.val.property.2⟩,
        p.1.val, (show p.1.val ∈ sphere a r ∩ X from link_eq X a r ▸ p.1.property), rfl⟩
  · rintro (⟨rfl, _⟩ | ⟨t, ht, y, hy, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some (⟨y, link_eq X a r ▸ hy⟩,
        ⟨⟨t, ht.1.le, ht.2⟩, fun h => ht.1.ne' (congrArg Subtype.val h)⟩), rfl⟩

private def geometricConeHomeomorph {X : Set (Fin n → ℝ)} {a : Fin n → ℝ} {r : ℝ}
    (ha : a ∈ X) (hr : 0 < r) [CompactSpace (radialLink X a r)] :
    ClosedCone (radialLink X a r) ≃ₜ (markedCone a r X : Set (Fin n → ℝ)) := by
  let f (z : ClosedCone (radialLink X a r)) : markedCone a r X :=
    ⟨conePoint z, conePoint_range ha ▸ mem_range_self z⟩
  have hc : Continuous f := conePoint_continuous.subtype_mk _
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ h => conePoint_injective hr (congrArg Subtype.val h), fun x => ?_⟩
    have hx : x.val ∈ range (conePoint (X := X) (a := a) (r := r)) := by
      rw [conePoint_range ha]
      exact x.property
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, Subtype.ext hz⟩
  let q := coneQuotient_isQuotientMap (L := radialLink X a r)
  letI : CompactSpace (ClosedCone (radialLink X a r)) := q.surjective.compactSpace q.continuous
  exact (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hc hc.isClosedMap

private theorem markedCone_subset_ball {X : Set (Fin n → ℝ)} {a : Fin n → ℝ} {r : ℝ}
    (hr : 0 < r) : markedCone a r X ⊆ closedBall a r := by
  intro x hx
  rcases hx with ⟨hxa, _⟩ | ⟨t, ht, y, hy, rfl⟩
  · subst x
    change radius a a ≤ r
    rw [(radius_eq_zero a a).mpr rfl]
    exact hr.le
  · change radius a (radialScale a t y) ≤ r
    rw [radius_scale a y ht.1.le, (show radius a y = r from hy.1)]
    exact mul_le_of_le_one_left hr.le ht.2

private theorem pointedConeNeighborhood {X : Set (Fin n → ℝ)} (a : X) {r : ℝ} (hr : 0 < r)
    [CompactSpace (radialLink X a.val r)]
    (h : closedBall a.val r ≃ₜ closedBall a.val r)
    (hc : ∀ x, x.val = a.val → (h x).val = a.val)
    (hm : ∀ x, x.val ∈ markedCone a.val r X ↔ (h x).val ∈ X) :
    ∃ U : Set X, ∃ ha : a ∈ interior U,
      ∃ e : U ≃ₜ ClosedCone (radialLink X a.val r),
        e ⟨a, interior_subset ha⟩ = vertex _ := by
  let U : Set X := {x | x.val ∈ closedBall a.val r}
  have ha : a ∈ interior U := by
    have hop : IsOpen {x : X | radius a.val x.val < r} :=
      isOpen_lt ((continuous_real_radius a.val).comp continuous_subtype_val) continuous_const
    apply interior_mono (t := U) (s := {x : X | radius a.val x.val < r})
      (fun x hx => (show radius a.val x.val < r from hx).le)
    rw [hop.interior_eq]
    change radius a.val a.val < r
    rwa [(radius_eq_zero a.val a.val).mpr rfl]
  let f := (flatten X (closedBall a.val r)).trans
    ((Homeomorph.setCongr (inter_comm X (closedBall a.val r))).trans
      (flatten (closedBall a.val r) X).symm)
  let g := (h.subtype (p := fun x => x.val ∈ markedCone a.val r X)
    (q := fun x => x.val ∈ X) hm).symm
  let i := (flatten (closedBall a.val r) (markedCone a.val r X)).trans
    (Homeomorph.setCongr (inter_eq_right.mpr (markedCone_subset_ball hr)))
  let c := geometricConeHomeomorph a.property hr
  refine ⟨U, ha, (f.trans (g.trans i)).trans c.symm, ?_⟩
  apply c.injective
  let point : U := ⟨a, interior_subset ha⟩
  change c (c.symm ((g.trans i) (f point))) = c (vertex _)
  rw [c.apply_symm_apply]
  apply Subtype.ext
  let p : closedBall a.val r := ⟨a.val, point.property⟩
  change (h.symm p).val = a.val
  have hp : h p = p := Subtype.ext (hc p rfl)
  exact congrArg Subtype.val (h.symm_apply_eq.mpr hp.symm)

private theorem localEuler_link {X : Set (Fin n → ℝ)} (hX : IsClosed X)
    (hsa : IsSemialgebraic X) (a : X) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ hfin : LocalFinite a,
      ∀ r : ℝ, 0 < r → r < ε →
        relativeEuler F (puncturedPair X a) hfin =
          1 - eulerCharacteristic (radialLink X a.val r) := by
  obtain ⟨ε, hε, ⟨h, hc, hm⟩, hs⟩ :=
    realRadialData a.val (fun _ : Fin 1 => X) (fun _ => hsa)
  have hk := isCompact_link hX a.val ε
  let : CompactSpace (radialLink X a.val ε) := isCompact_iff_compactSpace.mp hk
  obtain ⟨hL, heL⟩ := GEO13.compactEuler_eq_ordinaryEuler
    (radialLink X a.val ε) hk (semialgebraic_link hsa _ _) F
  obtain ⟨U, ha, e, he⟩ := pointedConeNeighborhood a hε h hc (hm 0)
  obtain ⟨hfin, hEuler⟩ := LocalEuler.coneEuler X (radialLink X a.val ε) a
    isClosed_singleton U ha e he hL
  refine ⟨ε, hε, hfin, fun r hr hrε => ?_⟩
  obtain ⟨g, hg, hmark⟩ := hs ε r hε le_rfl hr hrε.le
  obtain ⟨g', _, _⟩ := restrict_sphere_homeomorph hsa g hg (hmark 0)
  obtain ⟨_, hi⟩ := singularEuler_homeomorph F g' hL
  obtain ⟨_, her⟩ := GEO13.compactEuler_eq_ordinaryEuler
    (radialLink X a.val r) (isCompact_link hX _ _) (semialgebraic_link hsa _ _) F
  exact hEuler.trans (congrArg (fun z : ℤ => 1 - z) (hi.trans her.symm))

theorem germInvariant : germInvariantStatement := by
  intro n m X Y hX hXsa hY hYsa a b U V ha hb e he
  obtain ⟨ε, hε, hfinX, hEulerX⟩ := localEuler_link hX hXsa a
  obtain ⟨δ, hδ, hfinY, hEulerY⟩ := localEuler_link hY hYsa b
  obtain ⟨hfinY', heq⟩ := LocalEuler.germEuler X Y a b isClosed_singleton isClosed_singleton
    U V ha hb e he hfinX
  refine ⟨ε, δ, hε, hδ, fun r s hr hr' hs hs' => ?_⟩
  have hx := hEulerX r hr hr'
  have hy := hEulerY s hs hs'
  exact sub_right_inj.mp (hx.symm.trans (heq.trans hy))

end

end JointGeometry.GEO13_D02_04
