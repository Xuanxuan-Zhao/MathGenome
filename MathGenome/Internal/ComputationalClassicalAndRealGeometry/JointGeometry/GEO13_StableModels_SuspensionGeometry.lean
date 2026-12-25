import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels_SuspensionGeometry

noncomputable section

open CategoryTheory
open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs
open JointGeometry.StableModels.Specs

universe u

namespace JointGeometry.StableModels.SuspensionGeometry

open JointGeometry.StableModels.SuspensionGeometry.Specs (parityCoordinate coherenceSource coherenceTarget transitionTarget
  SuspensionShiftCoherence TensorTransitionHomotopy suspensionReflection_mk)

abbrev suspensionFunctor := Specs.suspensionFunctor.{u}
abbrev forwardShiftFunctor := Specs.forwardShiftFunctor.{u}
abbrev suspensionReflection := Specs.suspensionReflection.{u}
abbrev suspensionShiftLevel := Specs.suspensionShiftLevel.{u}

theorem suspensionReflection_involutive (X : BasedSpace.{u}) (n : ℕ) :
    Function.Involutive (suspensionReflection X n) := by
  intro z
  induction z using Quot.ind with
  | mk p =>
    rcases p with ⟨t, x⟩
    change suspMk X (parityCoordinate n (parityCoordinate n t)) x = suspMk X t x
    by_cases hn : n % 2 = 0 <;> simp [parityCoordinate, hn, unitInterval.symm_symm]

theorem suspensionShiftLevel_naturality {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    ((forwardShiftFunctor.map f).hom.level n).comp (suspensionShiftLevel E n) =
      (suspensionShiftLevel F n).comp ((suspensionFunctor.map f).hom.level n) := by
  apply BasedMap.ext
  intro z
  induction z using Quot.ind with
  | mk p => exact f.hom.commute n (parityCoordinate n p.1) p.2

section SuspensionComparison

open Set Topology TopologicalSpace

private def rotationLinear (p : I × (ℝ × ℝ)) : ℝ × ℝ :=
  ((1 - (p.1 : ℝ)) * p.2.1 + (p.1 : ℝ) * p.2.2,
   (1 - (p.1 : ℝ)) * p.2.2 - (p.1 : ℝ) * p.2.1)

private theorem continuous_rotationLinear : Continuous rotationLinear := by
  unfold rotationLinear
  fun_prop

private theorem rotationLinear_eq_zero (p : I × (ℝ × ℝ)) :
    rotationLinear p = 0 ↔ p.2 = 0 := by
  constructor
  · intro h
    rcases p with ⟨t, x, y⟩
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (1 - (t : ℝ)) * x + (t : ℝ) * y = 0 at hx
    change (1 - (t : ℝ)) * y - (t : ℝ) * x = 0 at hy
    let det : ℝ := (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2
    have hd : 0 < det := by dsimp [det]; nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]
    have ex : det * x = 0 := by
      dsimp [det]
      linear_combination (1 - (t : ℝ)) * hx - (t : ℝ) * hy
    have ey : det * y = 0 := by
      dsimp [det]
      linear_combination (t : ℝ) * hx + (1 - (t : ℝ)) * hy
    exact Prod.ext ((mul_eq_zero.mp ex).resolve_left hd.ne') ((mul_eq_zero.mp ey).resolve_left hd.ne')
  · rcases p with ⟨t, x, y⟩
    intro h
    have hx : x = 0 := congrArg Prod.fst h
    have hy : y = 0 := congrArg Prod.snd h
    subst x
    subst y
    simp [rotationLinear]

private def radialTurn (p : I × (ℝ × ℝ)) : ℝ × ℝ :=
  (‖p.2‖ / ‖rotationLinear p‖) • rotationLinear p

private theorem radialTurn_norm (p : I × (ℝ × ℝ)) : ‖radialTurn p‖ = ‖p.2‖ := by
  by_cases h : p.2 = 0
  · simp [radialTurn, h]
  · have hn : ‖rotationLinear p‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      exact fun hh => h ((rotationLinear_eq_zero p).1 hh)
    rw [radialTurn, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), div_mul_cancel₀ _ hn]

private theorem continuous_radialTurn : Continuous radialTurn := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hz : p.2 = 0
  · have hp : radialTurn p = 0 := by
      apply norm_eq_zero.mp
      rw [radialTurn_norm, hz, norm_zero]
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun q hq => ?_⟩
    have hq' : dist q.2 p.2 < ε := (le_max_right _ _).trans_lt hq
    simpa only [hp, dist_zero_right, radialTurn_norm, hz] using hq'
  · have hh : ‖rotationLinear p‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (fun h => hz ((rotationLinear_eq_zero p).1 h))
    exact ((continuous_snd.norm.continuousAt.div continuous_rotationLinear.norm.continuousAt hh).smul
      continuous_rotationLinear.continuousAt)

private theorem radialTurn_zero (p : ℝ × ℝ) : radialTurn (0, p) = p := by
  have he : rotationLinear (0, p) = p := by simp [rotationLinear]
  by_cases h : p = 0
  · simp [radialTurn, h]
  · rw [radialTurn, he, div_self (norm_ne_zero_iff.mpr h), one_smul]

private theorem radialTurn_one (p : ℝ × ℝ) : radialTurn (1, p) = (p.2, -p.1) := by
  have he : rotationLinear (1, p) = (p.2, -p.1) := by simp [rotationLinear]
  have hn : ‖rotationLinear (1, p)‖ = ‖p‖ := by
    rw [he, Prod.norm_def, Prod.norm_def, norm_neg, max_comm]
  by_cases h : p = 0
  · subst p
    simp [radialTurn]
    rfl
  · rw [radialTurn, hn, div_self (norm_ne_zero_iff.mpr h), one_smul, he]

private def centeredSquare (p : I × I) : ℝ × ℝ :=
  (2 * (p.1 : ℝ) - 1, 2 * (p.2 : ℝ) - 1)

private theorem continuous_centeredSquare : Continuous centeredSquare := by unfold centeredSquare; fun_prop

private theorem centeredSquare_norm_le (p : I × I) : ‖centeredSquare p‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff]
  change |2 * (p.1 : ℝ) - 1| ≤ 1 ∧ |2 * (p.2 : ℝ) - 1| ≤ 1
  rw [abs_le, abs_le]
  constructor <;> constructor <;>
    linarith [p.1.property.1, p.1.property.2, p.2.property.1, p.2.property.2]

private theorem centeredSquare_norm_eq (p : I × I) :
    ‖centeredSquare p‖ = 1 ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  have he (t : I) : |2 * (t : ℝ) - 1| = 1 ↔ t = 0 ∨ t = 1 := by
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    constructor
    · rintro (h | h)
      · exact Or.inr (Subtype.ext (by change (t : ℝ) = 1; linarith))
      · exact Or.inl (Subtype.ext (by change (t : ℝ) = 0; linarith))
    · rintro (h | h)
      · right; rw [h]; norm_num
      · left; rw [h]; norm_num
  have he₁ := he p.1
  have he₂ := he p.2
  have hb := centeredSquare_norm_le p
  rw [Prod.norm_def, max_le_iff] at hb
  change |2 * (p.1 : ℝ) - 1| ≤ 1 ∧ |2 * (p.2 : ℝ) - 1| ≤ 1 at hb
  change max |2 * (p.1 : ℝ) - 1| |2 * (p.2 : ℝ) - 1| = 1 ↔ _
  constructor
  · intro h
    rcases max_choice |2 * (p.1 : ℝ) - 1| |2 * (p.2 : ℝ) - 1| with hm | hm
    · exact (he₁.1 (hm.symm.trans h)).elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr (he₂.1 (hm.symm.trans h)))
  · rintro (h | h | h | h)
    · rw [he₁.2 (Or.inl h), max_eq_left hb.2]
    · rw [he₁.2 (Or.inr h), max_eq_left hb.2]
    · rw [he₂.2 (Or.inl h), max_eq_right hb.1]
    · rw [he₂.2 (Or.inr h), max_eq_right hb.1]

private def quarterTurn : C(I × (I × I), I × I) := by
  let g := radialTurn ∘ (fun p : I × (I × I) => (p.1, centeredSquare p.2))
  have hg : Continuous g := continuous_radialTurn.comp
    (continuous_fst.prodMk (continuous_centeredSquare.comp continuous_snd))
  have h (p) : ‖g p‖ ≤ 1 := (radialTurn_norm _).trans_le (centeredSquare_norm_le p.2)
  have ht (t : ℝ) (ht : ‖t‖ ≤ 1) : (t + 1) / 2 ∈ I := by
    rw [Real.norm_eq_abs, abs_le] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun p => (⟨((g p).1 + 1) / 2, ht _ (le_max_left _ _ |>.trans (h p))⟩,
    ⟨((g p).2 + 1) / 2, ht _ (le_max_right _ _ |>.trans (h p))⟩), ?_⟩
  exact (((hg.fst.add continuous_const).div_const _).subtype_mk _).prodMk
    (((hg.snd.add continuous_const).div_const _).subtype_mk _)

private theorem centeredSquare_quarterTurn (s : I) (p : I × I) :
    centeredSquare (quarterTurn (s, p)) = radialTurn (s, centeredSquare p) := by
  apply Prod.ext
  · change 2 * (((radialTurn (s, centeredSquare p)).1 + 1) / 2) - 1 = _
    ring
  · change 2 * (((radialTurn (s, centeredSquare p)).2 + 1) / 2) - 1 = _
    ring

private theorem quarterTurn_zero (p : I × I) : quarterTurn (0, p) = p := by
  apply Prod.ext <;> apply Subtype.ext
  · change ((radialTurn (0, centeredSquare p)).1 + 1) / 2 = _
    rw [radialTurn_zero]
    change (2 * (p.1 : ℝ) - 1 + 1) / 2 = _
    ring
  · change ((radialTurn (0, centeredSquare p)).2 + 1) / 2 = _
    rw [radialTurn_zero]
    change (2 * (p.2 : ℝ) - 1 + 1) / 2 = _
    ring

private theorem quarterTurn_one (p : I × I) :
    quarterTurn (1, p) = (p.2, unitInterval.symm p.1) := by
  apply Prod.ext <;> apply Subtype.ext
  · change ((radialTurn (1, centeredSquare p)).1 + 1) / 2 = _
    rw [radialTurn_one]
    change (2 * (p.2 : ℝ) - 1 + 1) / 2 = _
    ring
  · change ((radialTurn (1, centeredSquare p)).2 + 1) / 2 = _
    rw [radialTurn_one, unitInterval.coe_symm_eq]
    change (-(2 * (p.1 : ℝ) - 1) + 1) / 2 = _
    ring

private theorem quarterTurn_boundary (s : I) (p : I × I)
    (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) :
    (quarterTurn (s, p)).1 = 0 ∨ (quarterTurn (s, p)).1 = 1 ∨
    (quarterTurn (s, p)).2 = 0 ∨ (quarterTurn (s, p)).2 = 1 := by
  rw [← centeredSquare_norm_eq, centeredSquare_quarterTurn, radialTurn_norm]
  exact (centeredSquare_norm_eq p).2 h

end SuspensionComparison

private def SquareBoundary (p : I × I) : Prop :=
  p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1

/-- Descend through the inner suspension, keeping time and the outer coordinate. -/
private def descendInner {X Y : BasedSpace.{u}}
    (g : C((I × I) × (I × X), Y))
    (hg : ∀ s t u x, SquareBoundary (t, u) ∨ x = X.point → g ((s, t), (u, x)) = Y.point) :
    C((I × I) × suspension X, Y) :=
  ⟨fun p => Quot.lift (fun a : I × X => g (p.1, a))
      (fun a b hab =>
        (hg p.1.1 p.1.2 a.1 a.2 (by
          rcases hab.1 with h | h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
          · exact Or.inr h)).trans
        (hg p.1.1 p.1.2 b.1 b.2 (by
          rcases hab.2 with h | h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
          · exact Or.inr h)).symm) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right g.continuous⟩

private theorem descendInner_boundary {X Y : BasedSpace.{u}}
    (g : C((I × I) × (I × X), Y))
    (hg : ∀ s t u x, SquareBoundary (t, u) ∨ x = X.point → g ((s, t), (u, x)) = Y.point)
    (s t : I) (z : suspension X) (hz : t = 0 ∨ t = 1 ∨ z = (suspension X).point) :
    descendInner g hg ((s, t), z) = Y.point := by
  rcases hz with h | h | h
  · induction z using Quot.ind with
    | mk p => exact hg s t p.1 p.2 (Or.inl (Or.inl h))
  · induction z using Quot.ind with
    | mk p => exact hg s t p.1 p.2 (Or.inl (Or.inr (Or.inl h)))
  · subst z
    exact hg s t 0 X.point (Or.inr rfl)

/-- Descend through the outer suspension, retaining a continuous time parameter. -/
private def descendDouble {X Y : BasedSpace.{u}}
    (g : C((I × I) × (I × X), Y))
    (hg : ∀ s t u x, SquareBoundary (t, u) ∨ x = X.point → g ((s, t), (u, x)) = Y.point) :
    C(I × suspension (suspension X), Y) :=
  liftInterval
    ⟨fun p : I × (I × suspension X) => descendInner g hg ((p.1, p.2.1), p.2.2),
      (descendInner g hg).continuous.comp
        ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)⟩
    (fun s a b h =>
      (descendInner_boundary g hg s a.1 a.2 h.1).trans
        (descendInner_boundary g hg s b.1 b.2 h.2).symm)

private def squareHomotopy {X Y : BasedSpace.{u}}
    (g : C((I × I) × (I × X), Y))
    (hg : ∀ s t u x, SquareBoundary (t, u) ∨ x = X.point → g ((s, t), (u, x)) = Y.point)
    (f₀ f₁ : BasedMap (suspension (suspension X)) Y)
    (h₀ : ∀ t u x, g ((0, t), (u, x)) = f₀ (suspMk _ t (suspMk _ u x)))
    (h₁ : ∀ t u x, g ((1, t), (u, x)) = f₁ (suspMk _ t (suspMk _ u x))) :
    f₀.hom.HomotopyRel f₁.hom {(suspension (suspension X)).point} where
  toContinuousMap := descendDouble g hg
  map_zero_left z := Quot.inductionOn z fun ⟨t, y⟩ =>
    Quot.inductionOn y fun ⟨u, x⟩ => h₀ t u x
  map_one_left z := Quot.inductionOn z fun ⟨t, y⟩ =>
    Quot.inductionOn y fun ⟨u, x⟩ => h₁ t u x
  prop' s z hz := by
    obtain rfl : z = (suspension (suspension X)).point := hz
    change g ((s, 0), (0, X.point)) = f₀ (suspension (suspension X)).point
    rw [f₀.point_eq]
    exact hg s 0 0 X.point (Or.inr rfl)

private def doubleSuspensionMap {X Y : BasedSpace.{u}} (f : BasedMap (suspension X) Y)
    (q : C(I × (I × I), I × I)) : C((I × I) × (I × X), suspension Y) :=
  let p : C((I × I) × (I × X), I × I) := q.comp
    ⟨fun z => (z.1.1, z.1.2, z.2.1),
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd.fst)⟩
  ⟨fun z => suspMk Y (p z).1 (f (suspMk X (p z).2 z.2.2)),
    (continuous_suspMk Y).comp (p.continuous.fst.prodMk (f.hom.continuous.comp
      ((continuous_suspMk X).comp (p.continuous.snd.prodMk continuous_snd.snd))))⟩

private theorem doubleSuspensionMap_boundary {X Y : BasedSpace.{u}} (f : BasedMap (suspension X) Y)
    (q : C(I × (I × I), I × I))
    (hq : ∀ s p, SquareBoundary p → SquareBoundary (q (s, p)))
    (s t u : I) (x : X) (h : SquareBoundary (t, u) ∨ x = X.point) :
    doubleSuspensionMap f q ((s, t), (u, x)) = (suspension Y).point := by
  change suspMk Y (q (s, t, u)).1 (f (suspMk X (q (s, t, u)).2 x)) = _
  rcases h with h | rfl
  · rcases hq s (t, u) h with h | h | h | h
    · exact suspMk_eq_point (Or.inl h)
    · exact suspMk_eq_point (Or.inr (Or.inl h))
    · rw [suspMk_eq_point (Or.inl h), f.point_eq]
      exact suspMk_eq_point (Or.inr (Or.inr rfl))
    · rw [suspMk_eq_point (Or.inr (Or.inl h)), f.point_eq]
      exact suspMk_eq_point (Or.inr (Or.inr rfl))
  · rw [suspMk_eq_point (Or.inr (Or.inr rfl)), f.point_eq]
    exact suspMk_eq_point (Or.inr (Or.inr rfl))

private theorem swap_boundary {t u : I} (h : SquareBoundary (t, u)) :
    SquareBoundary (u, t) := by
  unfold SquareBoundary at *
  tauto

private theorem paritySwap_boundary (n : ℕ) {t u : I} (h : SquareBoundary (t, u)) :
    SquareBoundary (parityCoordinate n u, t) := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · rcases Specs.parityCoordinate_boundary n (Or.inl h) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases Specs.parityCoordinate_boundary n (Or.inr h) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private def coherenceCoordinates (n : ℕ) : C(I × (I × I), I × I) :=
  quarterTurn.comp ⟨fun p => (p.1, parityCoordinate (n + 1) p.2.2, p.2.1),
    continuous_fst.prodMk (((Specs.continuous_parityCoordinate (n + 1)).comp
      continuous_snd.snd).prodMk continuous_snd.fst)⟩

private theorem coherenceCoordinates_zero (n : ℕ) (t u : I) :
    coherenceCoordinates n (0, t, u) = (parityCoordinate (n + 1) u, t) :=
  quarterTurn_zero _

private theorem coherenceCoordinates_one (n : ℕ) (t u : I) :
    coherenceCoordinates n (1, t, u) = (t, parityCoordinate n u) := by
  change quarterTurn (1, parityCoordinate (n + 1) u, t) = _
  rw [quarterTurn_one]
  by_cases h : n % 2 = 0
  · have hn : (n + 1) % 2 ≠ 0 := by omega
    simp [parityCoordinate, h, hn, unitInterval.symm_symm]
  · have hn : (n + 1) % 2 = 0 := by omega
    simp [parityCoordinate, h, hn]

/-- A specified homotopy filling the level comparison square. -/
def suspensionShiftHomotopy (E : ConvenientSpectrum.{u}) (n : ℕ) :
    (coherenceSource E n).hom.HomotopyRel (coherenceTarget E n).hom
      {(suspension ((suspensionFunctor.obj E).obj.stage n)).point} := by
  let sigma := E.obj.structureMap
  let q := coherenceCoordinates n
  let g := (sigma (n + 1)).hom.comp (doubleSuspensionMap (sigma n) q)
  have hq (s : I) (p : I × I) (h : SquareBoundary p) : SquareBoundary (q (s, p)) :=
    quarterTurn_boundary _ _ (paritySwap_boundary (n + 1) h)
  refine squareHomotopy g ?_ (coherenceSource E n) (coherenceTarget E n) ?_ ?_
  · intro s t u x h
    change sigma (n + 1) (doubleSuspensionMap (sigma n) q ((s, t), (u, x))) = _
    rw [doubleSuspensionMap_boundary (sigma n) q hq s t u x h, BasedMap.point_eq]
  · intro t u x
    change sigma (n + 1) (suspMk _ (q (0, t, u)).1 (sigma n (suspMk _ (q (0, t, u)).2 x))) =
      sigma (n + 1) (suspMk _ (parityCoordinate (n + 1) u) (sigma n (suspMk _ t x)))
    rw [coherenceCoordinates_zero]
  · intro t u x
    change sigma (n + 1) (suspMk _ (q (1, t, u)).1 (sigma n (suspMk _ (q (1, t, u)).2 x))) =
      sigma (n + 1) (suspMk _ t (sigma n (suspMk _ (parityCoordinate n u) x)))
    rw [coherenceCoordinates_one]

theorem suspensionShiftHomotopy_naturality {E F : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (n : ℕ) (s : I) (z : suspension ((suspensionFunctor.obj E).obj.stage n)) :
    (forwardShiftFunctor.map f).hom.level (n + 1) (suspensionShiftHomotopy E n (s, z)) =
      suspensionShiftHomotopy F n (s, suspMap ((suspensionFunctor.map f).hom.level n) z) := by
  induction z using Quot.ind with
  | mk p =>
    rcases p with ⟨t, y⟩
    induction y using Quot.ind with
    | mk w =>
      rcases w with ⟨u, x⟩
      let v := coherenceCoordinates n (s, t, u)
      change f.hom.level (n + 2)
        (E.obj.structureMap (n + 1) (suspMk _ v.1 (E.obj.structureMap n (suspMk _ v.2 x)))) =
        F.obj.structureMap (n + 1)
          (suspMk _ v.1 (F.obj.structureMap n (suspMk _ v.2 (f.hom.level n x))))
      rw [f.hom.commute (n + 1), f.hom.commute n]

theorem suspensionShiftCoherence : Nonempty (SuspensionShiftCoherence.{u}) :=
  ⟨⟨suspensionShiftHomotopy, suspensionShiftHomotopy_naturality⟩⟩

private def transitionCoordinates (n : ℕ) : C(I × (I × I), I × I) :=
  if n % 2 = 0 then
    quarterTurn.comp ⟨fun p => (unitInterval.symm p.1, unitInterval.symm p.2.1, p.2.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((unitInterval.continuous_symm.comp continuous_snd.fst).prodMk continuous_snd.snd)⟩
  else
    quarterTurn.comp ⟨fun p => (p.1, p.2.2, p.2.1),
      continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)⟩

private theorem transitionCoordinates_zero (n : ℕ) (t u : I) :
    transitionCoordinates n (0, t, u) = (u, t) := by
  unfold transitionCoordinates
  split
  · change quarterTurn (unitInterval.symm 0, unitInterval.symm t, u) = _
    rw [unitInterval.symm_zero, quarterTurn_one, unitInterval.symm_symm]
  · exact quarterTurn_zero _

private theorem transitionCoordinates_one (n : ℕ) (t u : I) :
    transitionCoordinates n (1, t, u) = (parityCoordinate (n + 1) t, parityCoordinate n u) := by
  unfold transitionCoordinates
  split
  · rename_i h
    have hn : (n + 1) % 2 ≠ 0 := by omega
    change quarterTurn (unitInterval.symm 1, unitInterval.symm t, u) = _
    rw [unitInterval.symm_one, quarterTurn_zero]
    simp [parityCoordinate, h, hn]
  · rename_i h
    have hn : (n + 1) % 2 = 0 := by omega
    change quarterTurn (1, u, t) = _
    rw [quarterTurn_one]
    simp [parityCoordinate, h, hn]

private theorem transitionCoordinates_boundary (n : ℕ) (s : I) (p : I × I)
    (h : SquareBoundary p) : SquareBoundary (transitionCoordinates n (s, p)) := by
  rcases p with ⟨t, u⟩
  unfold transitionCoordinates
  split
  · rename_i hn
    have he : (n + 1) % 2 ≠ 0 := by omega
    have hb : SquareBoundary (unitInterval.symm t, u) := by
      simpa only [parityCoordinate, ite_eq_right he] using paritySwap_boundary (n + 1) (swap_boundary h)
    exact quarterTurn_boundary _ _ hb
  · exact quarterTurn_boundary _ _ (swap_boundary h)

/-- The based homotopy comparing the tensor transition with the reflected
suspension of the level comparison. -/
def tensorTransition (E : ConvenientSpectrum.{u}) (n : ℕ) : TensorTransitionHomotopy E n := by
  let sigma := E.obj.structureMap n
  let q := transitionCoordinates n
  refine squareHomotopy (doubleSuspensionMap sigma q)
    (doubleSuspensionMap_boundary sigma q (transitionCoordinates_boundary n))
    ((suspensionFunctor.obj E).obj.structureMap n) (transitionTarget E n) ?_ ?_
  · intro t u x
    change suspMk _ (q (0, t, u)).1 (sigma (suspMk _ (q (0, t, u)).2 x)) =
      suspMk _ u (sigma (suspMk _ t x))
    rw [transitionCoordinates_zero]
  · intro t u x
    change suspMk _ (q (1, t, u)).1 (sigma (suspMk _ (q (1, t, u)).2 x)) =
      suspMk _ (parityCoordinate (n + 1) t) (sigma (suspMk _ (parityCoordinate n u) x))
    rw [transitionCoordinates_one]

theorem tensorTransitionHomotopy (E : ConvenientSpectrum.{u}) (n : ℕ) :
    Nonempty (TensorTransitionHomotopy E n) :=
  ⟨tensorTransition E n⟩

end JointGeometry.StableModels.SuspensionGeometry
