import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeExcision_OpenCover
import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeDiskHomotopy
import Batteries.Tactic.OpenPrivate

/-!
Homotopy excision for an open cover by two sets. The grid deformation follows
Munson, HHA 16(1), Lemma 2.3 and Theorem 2.4. After localization, the
coordinate count separates the two forbidden projections, and a cutoff
compresses the representative prism. The final comparison uses the actual
paths of the homotopy fibers.
-/

noncomputable section

open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs
open Set

universe u

namespace JointGeometry.RelativeExcision.OpenCover

def appendTime (n : ℕ) : C((Fin n → I) × I, Fin (n + 1) → I) :=
  ⟨fun z => Fin.snoc z.1 z.2, continuous_pi fun i => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply k).comp continuous_fst
    · simpa only [Fin.snoc_last] using
        (continuous_snd : Continuous (Prod.snd : (Fin n → I) × I → I))⟩

section CubeLocalization

variable {n : ℕ}

private def coordinateGauge (c x : ℝ) : ℝ :=
  max ((c - x) / c) ((x - c) / (1 - c))

private def cubeGauge (c : ℝ) (x : Fin (n + 1) → I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => coordinateGauge c (x i))

private theorem le_cubeGauge (c : ℝ) (x : Fin (n + 1) → I) (i : Fin (n + 1)) :
    coordinateGauge c (x i) ≤ cubeGauge c x :=
  Finset.le_sup' (fun i => coordinateGauge c (x i)) (Finset.mem_univ i)

private theorem cubeGauge_le_one {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (x : Fin (n + 1) → I) : cubeGauge c x ≤ 1 := by
  apply Finset.sup'_le
  intro i _
  unfold coordinateGauge
  apply max_le
  · exact (div_le_iff₀ hc).2 (by linarith [(x i).property.1])
  · exact (div_le_iff₀ (by linarith : 0 < 1 - c)).2 (by linarith [(x i).property.2])

private theorem cubeGauge_eq_one_of_boundary {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    {x : Fin (n + 1) → I} (hx : x ∈ Cube.boundary _) : cubeGauge c x = 1 := by
  refine le_antisymm (cubeGauge_le_one hc hc' x) ?_
  obtain ⟨i, hi | hi⟩ := hx
  · have h := le_cubeGauge c x i
    rw [hi] at h
    exact (show (1 : ℝ) ≤ coordinateGauge c 0 by
      unfold coordinateGauge
      have : (c - 0) / c = 1 := by simp [hc.ne']
      exact this.ge.trans (le_max_left _ _)).trans h
  · have h := le_cubeGauge c x i
    rw [hi] at h
    exact (show (1 : ℝ) ≤ coordinateGauge c 1 by
      unfold coordinateGauge
      have : (1 - c) / (1 - c) = 1 := div_self (by linarith)
      exact this.ge.trans (le_max_right _ _)).trans h

private theorem continuous_cubeGauge (c : ℝ) :
    Continuous (cubeGauge c : (Fin (n + 1) → I) → ℝ) := by
  apply Continuous.finset_sup'_apply
  intro i _
  unfold coordinateGauge
  have hi : Continuous (fun x : Fin (n + 1) → I => (x i : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact ((continuous_const.sub hi).div_const _).max ((hi.sub continuous_const).div_const _)

private def radialScale (c δ : ℝ) (x : Fin (n + 1) → I) : ℝ := max δ (cubeGauge c x)

private theorem radialScale_positive {c δ : ℝ} (hδ : 0 < δ) (x : Fin (n + 1) → I) :
    0 < radialScale c δ x :=
  hδ.trans_le (le_max_left _ _)

private theorem radialScale_le_one {c δ : ℝ} (hc : 0 < c) (hc' : c < 1) (hδ : δ ≤ 1)
    (x : Fin (n + 1) → I) : radialScale c δ x ≤ 1 :=
  max_le hδ (cubeGauge_le_one hc hc' x)

private def expandCube {c δ : ℝ} (hc : 0 < c) (hc' : c < 1) (hδ : 0 < δ) :
    C(Fin (n + 1) → I, Fin (n + 1) → I) where
  toFun x i :=
    ⟨c + ((x i : ℝ) - c) / radialScale c δ x, by
      have hd := radialScale_positive (c := c) hδ x
      have hg : coordinateGauge c (x i) ≤ radialScale c δ x :=
        (le_cubeGauge c x i).trans (le_max_right δ (cubeGauge c x))
      have hl := (div_le_iff₀ hc).1 ((le_max_left _ _).trans hg)
      have hu := (div_le_iff₀ (by linarith : 0 < 1 - c)).1 ((le_max_right _ _).trans hg)
      constructor
      · have hn := (le_div_iff₀ hd).2 (show -c * radialScale c δ x ≤ (x i : ℝ) - c by nlinarith)
        linarith
      · have hn := (div_le_iff₀ hd).2 (show (x i : ℝ) - c ≤ (1 - c) * radialScale c δ x by
          nlinarith)
        linarith⟩
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    have hi : Continuous (fun x : Fin (n + 1) → I => (x i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    exact continuous_const.add ((hi.sub continuous_const).div
      (continuous_const.max (continuous_cubeGauge c))
      (fun x => (radialScale_positive (c := c) hδ x).ne'))

private theorem expandCube_fixes {c δ : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) {x : Fin (n + 1) → I} (hx : x ∈ Cube.boundary _) :
    expandCube hc hc' hδ x = x := by
  have hd : radialScale c δ x = 1 := by
    unfold radialScale
    rw [cubeGauge_eq_one_of_boundary hc hc' hx, max_eq_right hδ']
  funext i
  apply Subtype.ext
  change c + ((x i : ℝ) - c) / radialScale c δ x = x i
  rw [hd, div_one]
  ring

private theorem expandCube_mem_boundary {c δ : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hδ : 0 < δ) {x : Fin (n + 1) → I} (hx : δ ≤ cubeGauge c x) :
    expandCube hc hc' hδ x ∈ Cube.boundary _ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun i : Fin (n + 1) => coordinateGauge c (x i))
  have hd : radialScale c δ x = coordinateGauge c (x i) := (max_eq_right hx).trans hi
  have hp := radialScale_positive (c := c) hδ x
  refine ⟨i, ?_⟩
  rcases le_total (((x i : ℝ) - c) / (1 - c)) ((c - (x i : ℝ)) / c) with hl | hr
  · left
    apply Subtype.ext
    change c + ((x i : ℝ) - c) / radialScale c δ x = 0
    have he : radialScale c δ x = (c - (x i : ℝ)) / c := hd.trans (max_eq_left hl)
    have hmul := (eq_div_iff hc.ne').1 he
    have hdiv : ((x i : ℝ) - c) / radialScale c δ x = -c :=
      (div_eq_iff hp.ne').2 (by linarith)
    rw [hdiv, add_neg_cancel]
  · right
    apply Subtype.ext
    change c + ((x i : ℝ) - c) / radialScale c δ x = 1
    have he : radialScale c δ x = ((x i : ℝ) - c) / (1 - c) := hd.trans (max_eq_right hr)
    have hmul := (eq_div_iff (by linarith : 1 - c ≠ 0)).1 he
    have hdiv : ((x i : ℝ) - c) / radialScale c δ x = 1 - c :=
      (div_eq_iff hp.ne').2 (by linarith)
    rw [hdiv]
    ring

def coordinatesIn {n : ℕ} (c δ : ℝ) (x : Fin (n + 1) → I) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => c - δ * c < (x i : ℝ) ∧ (x i : ℝ) < c + δ * (1 - c))

private theorem coordinatesIn_expandCube_subset {c δ : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (x : Fin (n + 1) → I) :
    coordinatesIn c δ (expandCube hc hc' hδ x) ⊆ coordinatesIn c δ x := by
  intro i hi
  have hd := radialScale_positive (c := c) hδ x
  have hd' := radialScale_le_one hc hc' hδ' x
  simp only [coordinatesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  change c - δ * c < c + ((x i : ℝ) - c) / radialScale c δ x ∧
    c + ((x i : ℝ) - c) / radialScale c δ x < c + δ * (1 - c) at hi
  have hl := (lt_div_iff₀ hd).1 (show -(δ * c) < ((x i : ℝ) - c) / radialScale c δ x by
    linarith [hi.1])
  have hu := (div_lt_iff₀ hd).1 (show ((x i : ℝ) - c) / radialScale c δ x < δ * (1 - c) by
    linarith [hi.2])
  have hp : 0 ≤ δ * c := mul_nonneg hδ.le hc.le
  have hp' : 0 ≤ δ * (1 - c) := mul_nonneg hδ.le (by linarith)
  have hh := mul_le_of_le_one_right hp hd'
  have hh' := mul_le_of_le_one_right hp' hd'
  constructor <;> linarith

private theorem coordinatesIn_eq_univ {c δ : ℝ} (hc : 0 < c) (hc' : c < 1)
    {x : Fin (n + 1) → I} (hx : cubeGauge c x < δ) :
    coordinatesIn c δ x = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  have hl := (le_max_left ((c - (x i : ℝ)) / c) _).trans_lt ((le_cubeGauge c x i).trans_lt hx)
  have hu := (le_max_right _ (((x i : ℝ) - c) / (1 - c))).trans_lt
    ((le_cubeGauge c x i).trans_lt hx)
  have hl' := (div_lt_iff₀ hc).1 hl
  have hu' := (div_lt_iff₀ (by linarith : 0 < 1 - c)).1 hu
  simp only [coordinatesIn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> linarith

/-- Localize the preimage of a set in a cube by a homotopy stationary on the
boundary. The coordinate slab runs from c - δ * c to c + δ * (1 - c). -/
theorem cubeLocalize {Y : Type*} [TopologicalSpace Y] (f : C(Fin (n + 1) → I, Y))
    (S : Set Y) {c δ : ℝ} (hc : 0 < c) (hc' : c < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {p : ℕ} (hp : p ≤ n + 1)
    (hboundary : ∀ x ∈ Cube.boundary (Fin (n + 1)), f x ∈ S → p ≤ (coordinatesIn c δ x).card) :
    ∃ g : C(Fin (n + 1) → I, Y), f.HomotopicRel g (Cube.boundary _) ∧
      ∀ x, g x ∈ S → p ≤ (coordinatesIn c δ x).card := by
  let e := expandCube (n := n) hc hc' hδ
  refine ⟨f.comp e, ?_, ?_⟩
  · let H : C(I × (Fin (n + 1) → I), Fin (n + 1) → I) :=
      ⟨fun z i => Set.Icc.convexComb (z.2 i) (e z.2 i) z.1, by
        apply continuous_pi
        intro i
        exact Set.Icc.continuous_convexComb_prod.comp
          (((continuous_apply i).comp continuous_snd).prodMk
            (((continuous_apply i).comp (e.continuous.comp continuous_snd)).prodMk continuous_fst))⟩
    refine ⟨⟨⟨f.comp H, ?_, ?_⟩, ?_⟩⟩
    · intro x
      exact congrArg f (funext fun i => Set.Icc.convexComb_zero (x i) (e x i))
    · intro x
      exact congrArg f (funext fun i => Set.Icc.convexComb_one (x i) (e x i))
    · intro t x hx
      apply congrArg f
      funext i
      change Set.Icc.convexComb (x i) (e x i) t = x i
      rw [show e x = x from expandCube_fixes hc hc' hδ hδ' hx, Set.Icc.convexComb_eq]
  · intro x hx
    by_cases he : δ ≤ cubeGauge c x
    · exact (hboundary (e x) (expandCube_mem_boundary hc hc' hδ he) hx).trans
        (Finset.card_le_card (coordinatesIn_expandCube_subset hc hc' hδ hδ' x))
    · simpa [coordinatesIn_eq_univ hc hc' (lt_of_not_ge he)] using hp

private theorem exists_boundaryStationaryReparam :
    ∃ R : C(I × (Fin (n + 1) → I), I × (Fin (n + 1) → I)),
      (∀ x, R (0, x) = (0, x)) ∧
      (∀ t x, x ∈ Cube.boundary (Fin (n + 1)) → R (t, x) = (0, x)) ∧
      ∀ x, (R (1, x)).1 = 1 ∨ (R (1, x)).2 ∈ Cube.boundary (Fin (n + 1)) := by
  let c : ℝ := 1 / 2
  have hc : 0 < c := by norm_num [c]
  have hc' : c < 1 := by norm_num [c]
  let δ (t : I) : ℝ := 1 - (t : ℝ) / 2
  have hδ (t : I) : 0 < δ t := by
    dsimp [δ]
    linarith [t.property.2]
  have hδ' (t : I) : δ t ≤ 1 := by
    dsimp [δ]
    linarith [t.property.1]
  let R : C(I × (Fin (n + 1) → I), Fin (n + 1) → I) :=
    ⟨fun z => expandCube hc hc' (hδ z.1) z.2, by
      apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      have hδcont : Continuous (fun z : I × (Fin (n + 1) → I) => δ z.1) :=
        continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const _)
      have hcoord : Continuous (fun z : I × (Fin (n + 1) → I) => (z.2 i : ℝ)) :=
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
      change Continuous (fun z : I × (Fin (n + 1) → I) =>
        c + ((z.2 i : ℝ) - c) / radialScale c (δ z.1) z.2)
      exact continuous_const.add ((hcoord.sub continuous_const).div
        (hδcont.max ((continuous_cubeGauge c).comp continuous_snd))
        (fun z => (radialScale_positive (c := c) (hδ z.1) z.2).ne'))⟩
  let τ : C(I × (Fin (n + 1) → I), I) :=
    ⟨fun z => ⟨min (z.1 : ℝ) (2 * (1 - cubeGauge c z.2)),
      le_min z.1.property.1 (by linarith [cubeGauge_le_one hc hc' z.2]),
      (min_le_left _ _).trans z.1.property.2⟩,
    ((continuous_subtype_val.comp continuous_fst).min (continuous_const.mul
      (continuous_const.sub ((continuous_cubeGauge c).comp continuous_snd)))).subtype_mk _⟩
  have hzero (x : Fin (n + 1) → I) : τ (0, x) = 0 := by
    apply Subtype.ext
    change min 0 (2 * (1 - cubeGauge c x)) = 0
    exact min_eq_left (by linarith [cubeGauge_le_one hc hc' x])
  have hRzero (x : Fin (n + 1) → I) : R (0, x) = x := by
    have hδzero : δ 0 = 1 := by norm_num [δ]
    have he : radialScale c (δ 0) x = 1 := by
      rw [radialScale, hδzero, max_eq_left (cubeGauge_le_one hc hc' x)]
    funext i
    apply Subtype.ext
    change c + ((x i : ℝ) - c) / radialScale c (δ 0) x = (x i : ℝ)
    rw [he, div_one]
    ring
  refine ⟨τ.prodMk R, fun x => Prod.ext (hzero x) (hRzero x), ?_, ?_⟩
  · intro t x hx
    have hτ : τ (t, x) = 0 := by
      apply Subtype.ext
      change min (t : ℝ) (2 * (1 - cubeGauge c x)) = 0
      rw [cubeGauge_eq_one_of_boundary hc hc' hx, sub_self, mul_zero,
        min_eq_right t.property.1]
    have hR : R (t, x) = x := expandCube_fixes hc hc' (hδ t) (hδ' t) hx
    exact Prod.ext hτ hR
  · intro x
    change τ (1, x) = 1 ∨ R (1, x) ∈ Cube.boundary (Fin (n + 1))
    by_cases hx : δ 1 ≤ cubeGauge c x
    · exact Or.inr (expandCube_mem_boundary hc hc' (hδ 1) hx)
    · have hτ : τ (1, x) = 1 := by
        apply Subtype.ext
        change min 1 (2 * (1 - cubeGauge c x)) = 1
        apply min_eq_left
        have he : δ 1 = 1 / 2 := by norm_num [δ]
        rw [he] at hx
        linarith
      exact Or.inl hτ

/-- A deformation through maps of pairs ending in the subspace can also be
performed relative to the cube boundary. A collar records the boundary trace. -/
theorem cubeHomotopicRel_of_boundaryPreserved {Y : Type*} [TopologicalSpace Y]
    {f g : C(Fin (n + 1) → I, Y)} (H : f.Homotopy g) (S : Set Y)
    (hB : ∀ t x, x ∈ Cube.boundary (Fin (n + 1)) → H (t, x) ∈ S)
    (hg : ∀ x, g x ∈ S) :
    ∃ k : C(Fin (n + 1) → I, Y), f.HomotopicRel k (Cube.boundary _) ∧ ∀ x, k x ∈ S := by
  obtain ⟨R, hR₀, hRB, hR₁⟩ := exists_boundaryStationaryReparam (n := n)
  let F := H.toContinuousMap.comp R
  let k := F.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  refine ⟨k, ⟨⟨⟨F, ?_, fun _ => rfl⟩, ?_⟩⟩, ?_⟩
  · intro x
    change H (R (0, x)) = f x
    rw [hR₀, H.apply_zero]
  · intro t x hx
    change H (R (t, x)) = f x
    rw [hRB t x hx, H.apply_zero]
  · intro x
    change H (R (1, x)) ∈ S
    change H ((R (1, x)).1, (R (1, x)).2) ∈ S
    rcases hR₁ x with h | h
    · rw [h, H.apply_one]
      exact hg _
    · exact hB _ _ h

end CubeLocalization

/-- If the parts outside the two open sets project to disjoint sets, move
the bottom face upward above the part outside U. The top face and the
prescribed vertical faces stay fixed, and the bottom face stays in V. -/
theorem compressPrism_of_disjointProjections {D Y : Type*} [TopologicalSpace D]
    [CompactSpace D] [T2Space D] [TopologicalSpace Y]
    (f : C(D × I, Y)) {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    {E : Set D} (hE : IsClosed E)
    (hsep : Disjoint (Prod.fst '' (f ⁻¹' Vᶜ) ∪ E) (Prod.fst '' (f ⁻¹' Uᶜ)))
    (hbottom : ∀ x, f (x, 0) ∈ V) (htop : ∀ x, f (x, 1) ∈ U) :
    ∃ (g : C(D × I, Y)) (H : f.Homotopy g), (∀ z, g z ∈ U) ∧
      (∀ t x, H (t, (x, 0)) ∈ V) ∧ (∀ t x, H (t, (x, 1)) = f (x, 1)) ∧
      ∀ t x v, x ∈ E → H (t, (x, v)) = f (x, v) := by
  let K := Prod.fst '' (f ⁻¹' Uᶜ)
  let L := Prod.fst '' (f ⁻¹' Vᶜ) ∪ E
  have hK : IsClosed K :=
    ((hU.isClosed_compl.preimage f.continuous).isCompact.image continuous_fst).isClosed
  have hL : IsClosed L :=
    ((hV.isClosed_compl.preimage f.continuous).isCompact.image continuous_fst).isClosed.union hE
  obtain ⟨u, hzero, hone, hu⟩ := exists_continuous_zero_one_of_isClosed hL hK hsep
  let a : C(D, I) := ⟨fun x => ⟨u x, hu x⟩, u.continuous.subtype_mk _⟩
  have ha₀ (x : D) (hx : x ∈ L) : a x = 0 := Subtype.ext (hzero hx)
  have ha₁ (x : D) (hx : x ∈ K) : a x = 1 := Subtype.ext (hone hx)
  let R : C(I × (D × I), D × I) :=
    ⟨fun z => (z.2.1, Set.Icc.convexComb (z.1 * a z.2.1) 1 z.2.2), by
      have hp : Continuous (fun z : I × (D × I) => z.1 * a z.2.1) :=
        continuous_fst.mul (a.continuous.comp (continuous_fst.comp continuous_snd))
      exact (continuous_fst.comp continuous_snd).prodMk (Set.Icc.continuous_convexComb_prod.comp
        (hp.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd))))⟩
  let G := f.comp R
  let g : C(D × I, Y) := G.comp (ContinuousMap.prodMk (ContinuousMap.const _ 1) (ContinuousMap.id _))
  let H : f.Homotopy g := {
    toContinuousMap := G
    map_zero_left := by
      rintro ⟨x, t⟩
      change f (x, Set.Icc.convexComb (0 * a x) 1 t) = f (x, t)
      rw [zero_mul, Set.Icc.convexComb_zero_one]
    map_one_left := fun _ => rfl }
  refine ⟨g, H, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩
    change f (x, Set.Icc.convexComb (1 * a x) 1 t) ∈ U
    by_contra hu'
    have hx : x ∈ K := ⟨_, hu', rfl⟩
    rw [ha₁ x hx, one_mul, Set.Icc.convexComb_eq] at hu'
    exact hu' (htop x)
  · intro t x
    change f (x, Set.Icc.convexComb (t * a x) 1 0) ∈ V
    by_contra hv'
    have hx : x ∈ L := Or.inl ⟨_, hv', rfl⟩
    rw [ha₀ x hx, mul_zero, Set.Icc.convexComb_zero] at hv'
    exact hv' (hbottom x)
  · intro t x
    change f (x, Set.Icc.convexComb (t * a x) 1 1) = f (x, 1)
    rw [Set.Icc.convexComb_one]
  · intro t x v hx
    change f (x, Set.Icc.convexComb (t * a x) 1 v) = f (x, v)
    rw [ha₀ x (Or.inr hx), mul_zero, Set.Icc.convexComb_zero_one]


open JointGeometry.RelativeExcision.Specs
open JointGeometry.RelativeExcision.OpenCover.Specs (basedSubset subsetInclusion intoSpace mapFiber inclusionPi)

private def prismEval {D : Type*} [TopologicalSpace D] {A X : BasedSpace.{u}}
    {j : BasedMap A X} (f : C(D, fiber j)) : C(D × I, X) :=
  ⟨fun p => (f p.1).val.2 p.2, continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp (f.continuous.comp continuous_fst))).prodMk
      continuous_snd)⟩

private def restrictPrism {D : Type*} [TopologicalSpace D] {W : BasedSpace.{u}}
    {S T : Set W} {hs : W.point ∈ S} {ht : W.point ∈ T} (hST : S ⊆ T)
    (f : C(D × I, W)) (hS : ∀ x, f (x, 0) ∈ S) (hT : ∀ p, f p ∈ T)
    (htop : ∀ x, f (x, 1) = W.point) :
    C(D, fiber (subsetInclusion (hs := hs) (ht := ht) hST)) := by
  let g : C(D × I, basedSubset W T ht) := ⟨fun p => ⟨f p, hT p⟩,
    f.continuous.subtype_mk _⟩
  exact ⟨fun x => ⟨(⟨f (x, 0), hS x⟩, g.curry x),
      Subtype.ext rfl, Subtype.ext (htop x)⟩,
    (((f.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk hS).prodMk
      g.curry.continuous).subtype_mk _⟩

private def ambientPrism {D : Type*} [TopologicalSpace D] {W : BasedSpace.{u}}
    {S : Set W} {hs : W.point ∈ S}
    (f : C(D × I, W)) (hS : ∀ x, f (x, 0) ∈ S) (htop : ∀ x, f (x, 1) = W.point) :
    C(D, fiber (intoSpace hs)) :=
  ⟨fun x => ⟨(⟨f (x, 0), hS x⟩, f.curry x), rfl, htop x⟩,
    (((f.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk hS).prodMk
      f.curry.continuous).subtype_mk _⟩

/-- Prism deformation with fixed top and vertical sides and with the bottom in `V`. -/
def HasPrismCompression (W : BasedSpace.{u}) (U V : Set W) (m : ℕ) : Prop :=
  ∀ f : C((Fin m → I) × I, W),
    (∀ x, f (x, 0) ∈ V) → (∀ x, f (x, 1) = W.point) →
    (∀ x ∈ Cube.boundary (Fin m), ∀ v, f (x, v) ∈ U) →
    ∃ (g : C((Fin m → I) × I, W)) (H : f.Homotopy g),
      (∀ p, g p ∈ U) ∧ (∀ t x, H (t, (x, 0)) ∈ V) ∧
      (∀ t x, H (t, (x, 1)) = W.point) ∧
      (∀ t x v, x ∈ Cube.boundary (Fin m) → H (t, (x, v)) = f (x, v))

theorem inclusionPi_surjective_of_prismCompression {W : BasedSpace.{u}} {U V : Set W}
    (hU : W.point ∈ U) (hV : W.point ∈ V) (n : ℕ)
    (compress : HasPrismCompression W U V (n + 1)) :
    Function.Surjective (inclusionPi hU hV n) := by
  intro y
  refine Quotient.inductionOn y (fun a => ?_)
  let j := subsetInclusion (W := W) (hs := show W.point ∈ U ∩ V from ⟨hU, hV⟩)
    (ht := hU) inter_subset_left
  let f := prismEval a.val
  have hf₀ (x) : f (x, 0) ∈ V := by
    change (a x).val.2 0 ∈ V
    exact (a x).property.1 ▸ (by exact (a x).val.1.property)
  have hf₁ (x) : f (x, 1) = W.point := (a x).property.2
  have hfB (x) (hx : x ∈ Cube.boundary (Fin (n + 1))) (v) :
      f (x, v) = W.point := by
    change (a x).val.2 v = _
    rw [GenLoop.boundary a x hx]
    rfl
  obtain ⟨g, H, hg, h₀, h₁, hB⟩ := compress f hf₀ hf₁ (fun x hx v => hfB x hx v ▸ hU)
  have hg₀ (x) : g (x, 0) ∈ U ∩ V :=
    ⟨hg _, by simpa only [H.apply_one] using h₀ 1 x⟩
  have hg₁ (x) : g (x, 1) = W.point := by simpa only [H.apply_one] using h₁ 1 x
  let b : CubicalLoop (n+1) (fiber j) :=
    ⟨restrictPrism inter_subset_left g hg₀ hg hg₁, by
      intro x hx
      apply Subtype.ext
      apply Prod.ext
      · exact Subtype.ext ((H.apply_one (x, 0)).symm.trans ((hB 1 x 0 hx).trans (hfB x hx 0)))
      · exact ContinuousMap.ext fun v => Subtype.ext
          ((H.apply_one (x, v)).symm.trans ((hB 1 x v hx).trans (hfB x hx v)))⟩
  refine ⟨⟦b⟧, ?_⟩
  apply Eq.symm
  apply Quotient.sound
  let K : C((I × (Fin (n + 1) → I)) × I, W) :=
    H.toContinuousMap.comp ⟨fun p => (p.1.1, (p.1.2, p.2)),
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨⟨⟨ambientPrism K (fun p => h₀ p.1 p.2) (fun p => h₁ p.1 p.2), ?_, ?_⟩, ?_⟩⟩
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact (H.apply_zero (x, 0)).trans (a x).property.1
    · exact ContinuousMap.ext fun v => H.apply_zero (x, v)
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (H.apply_one (x, 0))
    · exact ContinuousMap.ext fun v => H.apply_one (x, v)
  · intro t x hx
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact (hB t x 0 hx).trans (a x).property.1
    · exact ContinuousMap.ext fun v => hB t x v hx


section Grid

variable {N : ℕ}

/-- The two separated windows in each grid interval. -/
def InGridWindow (N : ℕ) (right : Bool) (x : I) : Prop :=
  ∃ k : Fin N,
    ((k : ℕ) + (if right then (5 : ℝ) / 8 else 1 / 8)) / N < (x : ℝ) ∧
    (x : ℝ) < ((k : ℕ) + (if right then (7 : ℝ) / 8 else 3 / 8)) / N

private theorem gridWindows_disjoint {x : I} (h₁ : InGridWindow N false x)
    (h₂ : InGridWindow N true x) : False := by
  obtain ⟨k, hk₀, hk₁⟩ := h₁
  obtain ⟨l, hl₀, hl₁⟩ := h₂
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  simp only [Bool.false_eq_true, ↓reduceIte] at hk₀ hk₁
  simp only [↓reduceIte] at hl₀ hl₁
  have h₀ := (div_lt_iff₀ hN).mp hk₀
  have h₁ := (lt_div_iff₀ hN).mp hk₁
  have h₂ := (div_lt_iff₀ hN).mp hl₀
  have h₃ := (lt_div_iff₀ hN).mp hl₁
  rcases lt_or_ge l.val k.val with h | h
  · have h' : (l.val : ℝ) + 1 ≤ (k.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · have h' : (k.val : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast h
    linarith

open Classical in
/-- Count coordinates in a selected color's windows over all intervals in the grid. -/
noncomputable def gridCoordinates {m : ℕ} (N : ℕ) (right : Bool) (x : Fin m → I) :
    Finset (Fin m) :=
  Finset.univ.filter (fun i => InGridWindow N right (x i))

private theorem gridCoordinates_appendTime_card_le {n : ℕ} (right : Bool)
    (x : Fin n → I) (t : I) :
    (gridCoordinates N right (appendTime n (x, t))).card ≤
      (gridCoordinates N right x).card + 1 := by
  classical
  let e : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  have hsub : gridCoordinates N right (appendTime n (x, t)) ⊆
      insert (Fin.last n) ((gridCoordinates N right x).map e) := by
    intro i hi
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_map.mpr
      have hk := (Finset.mem_filter.mp hi).2
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa only [appendTime, ContinuousMap.coe_mk, Fin.snoc_castSucc] using hk
    · exact Finset.mem_insert_self _ _
  exact (Finset.card_le_card hsub).trans (by
    simpa using Finset.card_insert_le (a := Fin.last n) (s := (gridCoordinates N right x).map e))

theorem gridSlabs_sum_le {n r s : ℕ} (x : Fin n → I) (t₁ t₂ : I)
    (h₁ : r + 1 ≤ (gridCoordinates N false (appendTime n (x, t₁))).card)
    (h₂ : s + 1 ≤ (gridCoordinates N true (appendTime n (x, t₂))).card) : r + s ≤ n := by
  classical
  let L := gridCoordinates N false x
  let R := gridCoordinates N true x
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun _ hi hj =>
    gridWindows_disjoint (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hcard := Finset.card_le_card (Finset.subset_univ (L ∪ R))
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcard
  exact (Nat.add_le_add
    (Nat.le_of_succ_le_succ (h₁.trans (gridCoordinates_appendTime_card_le _ _ _)))
    (Nat.le_of_succ_le_succ (h₂.trans (gridCoordinates_appendTime_card_le _ _ _)))).trans hcard

/-- Compress a prism whose two forbidden sets already lie in coordinate
windows of the two colors in a common grid. -/
theorem compressPrism_of_gridWindows {n r s : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C((Fin n → I) × I, Y)) {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    {E : Set (Fin n → I)} (hE : IsClosed E) (hface : ∀ x ∈ E, ∀ t, f (x, t) ∈ U)
    (hbottom : ∀ x, f (x, 0) ∈ V) (htop : ∀ x, f (x, 1) ∈ U) (hn : n < r + s)
    (hVwindow : ∀ x t, f (x, t) ∉ V → r + 1 ≤
      (gridCoordinates N false (appendTime n (x, t))).card)
    (hUwindow : ∀ x t, f (x, t) ∉ U → s + 1 ≤
      (gridCoordinates N true (appendTime n (x, t))).card) :
    ∃ (g : C((Fin n → I) × I, Y)) (H : f.Homotopy g), (∀ z, g z ∈ U) ∧
      (∀ t x, H (t, (x, 0)) ∈ V) ∧ (∀ t x, H (t, (x, 1)) = f (x, 1)) ∧
      ∀ t x v, x ∈ E → H (t, (x, v)) = f (x, v) := by
  refine compressPrism_of_disjointProjections f hU hV hE
    (disjoint_union_left.mpr ⟨?_, ?_⟩) hbottom htop
  · apply Set.disjoint_left.mpr
    rintro x ⟨⟨_, v⟩, hv, rfl⟩ ⟨⟨_, t⟩, ht, he⟩
    cases he
    exact hn.not_ge (gridSlabs_sum_le _ _ _ (hVwindow _ _ hv) (hUwindow _ _ ht))
  · apply Set.disjoint_left.mpr
    rintro _ hx ⟨⟨x, t⟩, ht, rfl⟩
    exact ht (hface x hx t)

end Grid


private abbrev intersectionIntoLeft {W : BasedSpace.{u}} {U V : Set W}
    (hU : W.point ∈ U) (hV : W.point ∈ V) :=
  subsetInclusion (W := W) (hs := show W.point ∈ U ∩ V from ⟨hU, hV⟩)
    (ht := hU) inter_subset_left

private abbrev intersectionFiberMap {W : BasedSpace.{u}} {U V : Set W}
    (hU : W.point ∈ U) (hV : W.point ∈ V) :
    BasedMap (fiber (intersectionIntoLeft hU hV)) (fiber (intoSpace hV)) :=
  mapFiber (subsetInclusion inter_subset_right) (intoSpace hU) (fun _ => rfl)

theorem inclusionPi_injective_of_prismCompression {W : BasedSpace.{u}} {U V : Set W}
    (hU : W.point ∈ U) (hV : W.point ∈ V) (n : ℕ)
    (compress : HasPrismCompression W U V ((n + 1) + 1)) :
    Function.Injective (inclusionPi hU hV n) := by
  intro a b
  refine Quotient.inductionOn₂ a b (fun a b hab => ?_)
  have he : GenLoop.Homotopic
      (P202Specs.Topology.cubeMap (pointedMap (intersectionFiberMap hU hV)) a)
      (P202Specs.Topology.cubeMap (pointedMap (intersectionFiberMap hU hV)) b) :=
    Quotient.exact hab
  obtain ⟨H⟩ := he
  let D := Fin (n + 1) → I
  let code : C((Fin ((n + 1) + 1) → I) × I, (I × D) × I) :=
    ⟨fun p => ((p.1 (Fin.last (n + 1)), Fin.init p.1), p.2),
      (((continuous_apply _).comp continuous_fst).prodMk
        ((continuous_init _).comp continuous_fst)).prodMk continuous_snd⟩
  let f := (prismEval H.toContinuousMap).comp code
  have hf₀ (x) : f (x, 0) ∈ V :=
    (H (x (Fin.last (n + 1)), Fin.init x)).property.1 ▸
      (by exact (H (x (Fin.last (n + 1)), Fin.init x)).val.1.property)
  have hf₁ (x) : f (x, 1) = W.point := (H (x (Fin.last (n + 1)), Fin.init x)).property.2
  have hfBoundary (x) (hx : x ∈ Cube.boundary (Fin ((n + 1) + 1))) (v) :
      f (x, v) ∈ U := by
    change (H (x (Fin.last (n + 1)), Fin.init x)).val.2 v ∈ U
    obtain ⟨i, hi⟩ := hx
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · have hk : Fin.init x ∈ Cube.boundary (Fin (n + 1)) := ⟨k, hi⟩
      have h := (H.eq_fst (x (Fin.last (n + 1))) hk).trans
        (GenLoop.boundary (P202Specs.Topology.cubeMap (pointedMap
          (intersectionFiberMap hU hV)) a) _ hk)
      change (H (x (Fin.last (n + 1)), Fin.init x)).val.2 v ∈ U
      exact (congrArg (fun p : fiber (intoSpace hV) => p.val.2 v) h).symm ▸ hU
    · rcases hi with h | h
      · rw [h, H.apply_zero]
        exact ((a (Fin.init x)).val.2 v).property
      · rw [h, H.apply_one]
        exact ((b (Fin.init x)).val.2 v).property
  obtain ⟨g, G, hg, h₀, h₁, hB⟩ := compress f hf₀ hf₁ hfBoundary
  let F : C((I × D) × I, W) :=
    g.comp ⟨fun p => (appendTime (n + 1) (p.1.2, p.1.1), p.2),
      ((appendTime _).continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst))).prodMk
        continuous_snd⟩
  have hF₀ (p : I × D) : F (p, 0) ∈ U ∩ V := by
    refine ⟨hg _, ?_⟩
    change g (appendTime (n + 1) (p.2, p.1), 0) ∈ V
    rw [← G.apply_one]
    exact h₀ 1 _
  have hF₁ (p : I × D) : F (p, 1) = W.point := by
    change g (appendTime (n + 1) (p.2, p.1), 1) = W.point
    rw [← G.apply_one]
    exact h₁ 1 _
  have hF (t : I) (x : D) (v : I)
      (hx : Fin.snoc x t ∈ Cube.boundary (Fin ((n + 1) + 1))) :
      F ((t, x), v) = (H (t, x)).val.2 v := by
    have eq := (G.apply_one (appendTime (n + 1) (x, t), v)).symm.trans
      (hB 1 (appendTime (n + 1) (x, t)) v hx)
    change F ((t, x), v) = (H.toContinuousMap (t, x)).val.2 v
    simpa only [f, code, prismEval, F, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      appendTime, Fin.snoc_last, Fin.init_snoc] using eq
  apply Quotient.sound
  refine ⟨⟨⟨restrictPrism inter_subset_left F hF₀ (fun p => hg _) hF₁, ?_, ?_⟩, ?_⟩⟩
  · intro x
    have he (v) := (hF 0 x v ⟨Fin.last _, Or.inl (by simp)⟩).trans
      (congrArg (fun p : fiber (intoSpace hV) => p.val.2 v) (H.apply_zero x))
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact (he 0).trans (congrArg Subtype.val (a x).property.1)
    · exact ContinuousMap.ext fun v => Subtype.ext (he v)
  · intro x
    have he (v) := (hF 1 x v ⟨Fin.last _, Or.inr (by simp)⟩).trans
      (congrArg (fun p : fiber (intoSpace hV) => p.val.2 v) (H.apply_one x))
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact (he 0).trans (congrArg Subtype.val (b x).property.1)
    · exact ContinuousMap.ext fun v => Subtype.ext (he v)
  · intro t x hx
    obtain ⟨i, hi⟩ := (show ∃ i, x i = 0 ∨ x i = 1 from hx)
    have he (v) := (hF t x v ⟨i.castSucc, by simpa only [Fin.snoc_castSucc] using hi⟩).trans
      (congrArg (fun p : fiber (intoSpace hV) => p.val.2 v)
        ((H.eq_fst t hx).trans (GenLoop.boundary
          (P202Specs.Topology.cubeMap (pointedMap (intersectionFiberMap hU hV)) a) _ hx)))
    refine Eq.trans ?_ (GenLoop.boundary a x hx).symm
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (he 0)
    · exact ContinuousMap.ext fun v => Subtype.ext (he v)


section GridCover

private def gridInterval (N : ℕ) (k : Fin N) (x : I) : Prop :=
  (k.val : ℝ) / N ≤ (x : ℝ) ∧ (x : ℝ) ≤ (k.val + 1 : ℝ) / N

private theorem exists_mem_gridInterval {N : ℕ} (hN : 0 < N) (x : I) :
    ∃ k, gridInterval N k x := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let y : ℝ := (x : ℝ) * N
  have hy₀ : 0 ≤ y := mul_nonneg x.property.1 hN'.le
  have hy₁ : y ≤ N := mul_le_of_le_one_left hN'.le x.property.2
  by_cases h : y = N
  · refine ⟨⟨N - 1, by omega⟩, (div_le_iff₀ hN').mpr ?_, (le_div_iff₀ hN').mpr ?_⟩
    · have h' : (↑(N - 1) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      exact h'.trans_eq h.symm
    · have h' : (↑(N - 1) : ℝ) + 1 = N := by
        exact_mod_cast (show N - 1 + 1 = N by omega)
      exact h.trans_le h'.ge
  · have hk₀ := Nat.floor_le hy₀
    have hk₁ := Nat.lt_floor_add_one y
    have hk : ⌊y⌋₊ < N := by
      exact_mod_cast hk₀.trans_lt (lt_of_le_of_ne hy₁ h)
    exact ⟨⟨⌊y⌋₊, hk⟩, (div_le_iff₀ hN').mpr hk₀, (le_div_iff₀ hN').mpr hk₁.le⟩

/-- The closed full-dimensional boxes of the uniform grid on the unit cube. -/
def gridBox {m N : ℕ} (k : Fin m → Fin N) : Set (Fin m → I) :=
  {x | ∀ i, gridInterval N (k i) (x i)}

theorem isClosed_gridBox {m N : ℕ} (k : Fin m → Fin N) : IsClosed (gridBox k) := by
  have he : gridBox k = ⋂ i, {x : Fin m → I | gridInterval N (k i) (x i)} := by
    ext x
    simp [gridBox]
  rw [he]
  apply isClosed_iInter
  intro i
  have hi : Continuous (fun x : Fin m → I => (x i : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact (isClosed_le continuous_const hi).inter (isClosed_le hi continuous_const)

theorem iUnion_gridBox {m N : ℕ} (hN : 0 < N) :
    (⋃ k : Fin m → Fin N, gridBox k) = univ := by
  apply eq_univ_of_forall
  intro x
  choose k hk using fun i : Fin m => exists_mem_gridInterval hN (x i)
  exact mem_iUnion.mpr ⟨k, hk⟩

private theorem dist_le_of_mem_gridBox {m N : ℕ} {k : Fin m → Fin N} (hN : 0 < N)
    {x y : Fin m → I} (hx : x ∈ gridBox k) (hy : y ∈ gridBox k) :
    dist x y ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  change |(x i : ℝ) - (y i : ℝ)| ≤ 1 / (N : ℝ)
  have hxl := (div_le_iff₀ hN').mp (hx i).1
  have hxu := (le_div_iff₀ hN').mp (hx i).2
  have hyl := (div_le_iff₀ hN').mp (hy i).1
  have hyu := (le_div_iff₀ hN').mp (hy i).2
  rw [abs_le]
  constructor
  · have h : -(1 : ℝ) / N ≤ (x i : ℝ) - (y i : ℝ) :=
      (div_le_iff₀ hN').mpr (by linarith)
    simpa only [neg_div] using h
  · exact (le_div_iff₀ hN').mpr (by linarith)

/-- A sufficiently fine uniform grid is subordinate to any open cover by two sets. -/
theorem exists_subordinateGrid {m : ℕ} {Y : Type*} [TopologicalSpace Y]
    (f : C(Fin m → I, Y)) {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : Fin m → Fin N,
      MapsTo f (gridBox k) U ∨ MapsTo f (gridBox k) V := by
  let cover : Bool → Set (Fin m → I) := fun b => if b then f ⁻¹' V else f ⁻¹' U
  have hopen (b) : IsOpen (cover b) := by
    cases b
    · exact hU.preimage f.continuous
    · exact hV.preimage f.continuous
  have hcov : (univ : Set (Fin m → I)) ⊆ ⋃ b, cover b := by
    intro x _
    have hx : f x ∈ U ∪ V := hcover.symm ▸ mem_univ (f x)
    exact hx.elim (fun h => mem_iUnion.mpr ⟨false, h⟩) (fun h => mem_iUnion.mpr ⟨true, h⟩)
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN' : (0 : ℝ) < N := (one_div_pos.mpr hε).trans hN
  have hN₀ : 0 < N := by exact_mod_cast hN'
  have hsmall : 1 / (N : ℝ) < ε := (div_lt_iff₀ hN').mpr
    (by linarith [(div_lt_iff₀ hε).mp hN])
  refine ⟨N, hN₀, fun k => ?_⟩
  let x : Fin m → I := fun i => ⟨(k i).val / (N : ℝ), (div_nonneg (Nat.cast_nonneg _) hN'.le),
    (div_le_one hN').mpr (by exact_mod_cast (k i).isLt.le)⟩
  have hx : x ∈ gridBox k := fun i =>
    ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hN'.le⟩
  obtain ⟨b, hb⟩ := hball x (mem_univ x)
  have hh (y) (hy : y ∈ gridBox k) : y ∈ cover b :=
    hb (Metric.mem_ball.mpr ((dist_le_of_mem_gridBox hN₀ hy hx).trans_lt hsmall))
  cases b
  · exact Or.inl hh
  · exact Or.inr hh

end GridCover


section LowDimensionalCubes

open private Faces adjoin separate normalizeFaces horn baseFaces mem_baseFaces
  mem_horn prismBoundary mem_faces_cons
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeDiskHomotopy

private theorem null_loop_of_connectedThrough {X : BasedSpace.{u}} {d c : ℕ}
    (hX : ConnectedThrough X c) (hd : d ≤ c) (a : CubicalLoop d X) :
    GenLoop.Homotopic a GenLoop.const := by
  cases d with
  | zero =>
    let := hX.1
    let x₀ : Fin 0 → I := Fin.elim0
    let p := PathConnectedSpace.somePath (a x₀) X.point
    refine ⟨⟨⟨⟨fun z => p z.1, p.continuous.comp continuous_fst⟩, ?_, ?_⟩, ?_⟩⟩
    · intro x
      exact p.source.trans (congrArg a (Subsingleton.elim x₀ x))
    · intro x
      exact p.target
    · rintro t x ⟨i, hi⟩
      exact Fin.elim0 i
  | succ d =>
    exact Quotient.exact (@Subsingleton.elim (HomotopyGroup.Pi (d + 1) X X.point)
      (hX.2 (d + 1) (by omega) hd) ⟦a⟧ ⟦GenLoop.const⟧)

private theorem snoc_mem_boundary {n : ℕ} {x : Fin n → I} {t : I} :
    Fin.snoc x t ∈ Cube.boundary (Fin (n + 1)) ↔
      x ∈ Cube.boundary (Fin n) ∨ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · exact Or.inl ⟨k, by simpa only [Fin.snoc_castSucc] using hi⟩
    · exact Or.inr (by simpa only [Fin.snoc_last] using hi)
  · rintro (⟨k, hk⟩ | ht)
    · exact ⟨k.castSucc, by simpa only [Fin.snoc_castSucc] using hk⟩
    · exact ⟨Fin.last n, by simpa only [Fin.snoc_last] using ht⟩

/-- Compress a cube of dimension at most the connectivity of a subspace
inclusion, while keeping its entire boundary fixed. -/
theorem cubeIntoSubset_of_pairConnected {X : BasedSpace.{u}} {S : Set X}
    (hs : X.point ∈ S) (hS : PathConnectedSpace (basedSubset X S hs)) {r d : ℕ}
    (hconn : PairConnectedThrough (intoSpace hs) r) (hd : d ≤ r)
    (f : C(Fin d → I, X)) (hf : ∀ x ∈ Cube.boundary (Fin d), f x ∈ S) :
    ∃ g : C(Fin d → I, X), f.HomotopicRel g (Cube.boundary _) ∧ ∀ x, g x ∈ S := by
  cases d with
  | zero =>
    let := hconn.1
    let x₀ : Fin 0 → I := Fin.elim0
    let p := PathConnectedSpace.somePath (f x₀) X.point
    refine ⟨ContinuousMap.const _ X.point, ⟨⟨⟨⟨fun z => p z.1,
      p.continuous.comp continuous_fst⟩, ?_, fun _ => p.target⟩, ?_⟩⟩, fun _ => hs⟩
    · intro x
      exact p.source.trans (congrArg f (Subsingleton.elim x₀ x))
    · rintro t x ⟨i, hi⟩
      exact Fin.elim0 i
  | succ n =>
    let : PathConnectedSpace S := hS
    let coord : C((Option (Fin n) → I), Fin (n + 1) → I) := (appendTime n).comp separate
    let inv : C((Fin (n + 1) → I), (Option (Fin n) → I)) :=
      adjoin.comp ⟨fun x => (Fin.init x, x (Fin.last n)), (continuous_init _).prodMk
        (continuous_apply _)⟩
    have hinv (x : Fin (n + 1) → I) : coord (inv x) = x := Fin.snoc_init_self x
    have hb (x : Option (Fin n) → I) :
        x ∈ Faces (prismBoundary n) ↔ coord x ∈ Cube.boundary (Fin (n + 1)) := by
      change x ∈ Faces ((none, _) :: horn (baseFaces n)) ↔ _
      rw [mem_faces_cons, mem_horn, mem_baseFaces]
      change ((x none = 0) ∨ x none = 1 ∨ (separate x).1 ∈ Cube.boundary (Fin n)) ↔
        Fin.snoc (separate x).1 (x none) ∈ Cube.boundary (Fin (n + 1))
      rw [snoc_mem_boundary]
      tauto
    obtain ⟨G, hG₀, hG₁, hGside⟩ := normalizeFaces (baseFaces n) S ⟨X.point, hs⟩
      (f.comp coord) (fun x hx => hf _ ((hb x).mp (mem_faces_cons.mpr (Or.inr hx))))
    have hGs (t : I) (x : Option (Fin n) → I) (hx : x ∈ Faces (prismBoundary n)) :
        G (t, x) ∈ S := hGside _ (fun y hy => hf _ ((hb y).mp hy)) t x hx
    let K : C((Fin n → I) × I, X) :=
      G.comp ⟨fun p => (1, adjoin p), continuous_const.prodMk adjoin.continuous⟩
    have hK₀ (x) : K (x, 0) ∈ S := hGs 1 _ (mem_faces_cons.mpr (Or.inl rfl))
    have hK₁ (x) : K (x, 1) = X.point := hG₁ _ ((mem_horn _ _).mpr (Or.inl rfl))
    let a : CubicalLoop n (fiber (intoSpace hs)) :=
      ⟨ambientPrism K hK₀ hK₁, by
        intro x hx
        have he (t : I) : K (x, t) = X.point :=
          hG₁ _ ((mem_horn _ _).mpr (Or.inr (mem_baseFaces.mpr hx)))
        apply Subtype.ext
        exact Prod.ext (Subtype.ext (he 0)) (ContinuousMap.ext he)⟩
    have hc := hconn.2 (by omega)
    obtain ⟨J⟩ := null_loop_of_connectedThrough hc (by omega) a
    let D : C(Fin (n + 1) → I, X) :=
      K.comp ⟨fun x => (Fin.init x, x (Fin.last n)), (continuous_init _).prodMk
        (continuous_apply _)⟩
    let H : f.Homotopy D :=
      ⟨G.comp ⟨fun p => (p.1, inv p.2), continuous_fst.prodMk
        (inv.continuous.comp continuous_snd)⟩,
        fun x => (hG₀ (inv x)).trans (congrArg f (hinv x)), fun _ => rfl⟩
    let L : D.Homotopy (ContinuousMap.const _ X.point) :=
      ⟨(prismEval J.toContinuousMap).comp ⟨fun p => ((p.1, Fin.init p.2), p.2 (Fin.last n)),
        (continuous_fst.prodMk ((continuous_init _).comp continuous_snd)).prodMk
          ((continuous_apply _).comp continuous_snd)⟩, by
        intro x
        change (J (0, Fin.init x)).val.2 (x (Fin.last n)) = _
        rw [J.apply_zero]
        rfl, by
        intro x
        change (J (1, Fin.init x)).val.2 (x (Fin.last n)) = _
        rw [J.apply_one]
        rfl⟩
    refine cubeHomotopicRel_of_boundaryPreserved (H.trans L) S ?_ (fun _ => hs)
    intro t x hx
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hGs _ _ ((hb (inv x)).mpr (by rw [hinv]; exact hx))
    · have hside : Fin.init x ∈ Cube.boundary (Fin n) ∨
          x (Fin.last n) = 0 ∨ x (Fin.last n) = 1 :=
        snoc_mem_boundary.mp (by rw [Fin.snoc_init_self]; exact hx)
      change (J (_, Fin.init x)).val.2 (x (Fin.last n)) ∈ S
      rcases hside with hb' | h0 | h1
      · rw [J.eq_fst _ hb']
        have he : a (Fin.init x) = (fiber (intoSpace hs)).point :=
          GenLoop.boundary a _ hb'
        exact (congrArg (fun p : fiber (intoSpace hs) => p.val.2 (x (Fin.last n))) he).symm ▸ hs
      · rw [h0, (J (_, Fin.init x)).property.1]
        exact (J (_, Fin.init x)).val.1.property
      · rw [h1, (J (_, Fin.init x)).property.2]
        exact hs

open private extendFaces
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeDiskHomotopy

private theorem extendCubeBoundary {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    (f : C(Fin d → I, Y)) (G : C(I × Cube.boundary (Fin d), Y))
    (hG₀ : ∀ x : Cube.boundary (Fin d), G (0, x) = f x.val) :
    ∃ (g : C(Fin d → I, Y)) (H : f.Homotopy g),
      ∀ t (x : Cube.boundary (Fin d)), H (t, x.val) = G (t, x) := by
  let G' : C(I × Faces (baseFaces d), Y) :=
    G.comp ⟨fun p => (p.1, ⟨p.2.val, mem_baseFaces.mp p.2.property⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  obtain ⟨K, hK₀, hK⟩ := extendFaces (baseFaces d) f G' (fun x => hG₀ ⟨x.val, mem_baseFaces.mp x.property⟩)
  let g := K.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  exact ⟨g, ⟨K, hK₀, fun _ => rfl⟩, fun t x => hK.1 t ⟨x.val, mem_baseFaces.mpr x.property⟩⟩


end LowDimensionalCubes


/-- After localization, only the carrier conditions on the prism faces are
needed. Radial reparametrization on the base cube then fixes the vertical sides. -/
theorem prismCompression_of_gridLocalization {W : BasedSpace.{u}} {U V : Set W}
    (hU : IsOpen U) (hV : IsOpen V) (hpoint : W.point ∈ U) {n r s : ℕ}
    (hn : n + 1 < r + s)
    (localize : ∀ f : C((Fin (n + 1) → I) × I, W),
      (∀ x, f (x, 0) ∈ V) → (∀ x, f (x, 1) = W.point) →
      (∀ x ∈ Cube.boundary (Fin (n + 1)), ∀ v, f (x, v) ∈ U) →
      ∃ (N : ℕ) (g : C((Fin (n + 1) → I) × I, W)) (H : f.Homotopy g),
        (∀ t x, H (t, (x, 0)) ∈ V) ∧ (∀ t x, H (t, (x, 1)) = W.point) ∧
        (∀ t x v, x ∈ Cube.boundary (Fin (n + 1)) → H (t, (x, v)) ∈ U) ∧
        (∀ x t, g (x, t) ∉ V → r + 1 ≤ (gridCoordinates N false (appendTime (n + 1) (x, t))).card) ∧
        (∀ x t, g (x, t) ∉ U → s + 1 ≤ (gridCoordinates N true (appendTime (n + 1) (x, t))).card)) :
    HasPrismCompression W U V (n + 1) := by
  intro f hf₀ hf₁ hfside
  obtain ⟨N, g, H, hH₀, hH₁, hHside, hVwindow, hUwindow⟩ := localize f hf₀ hf₁ hfside
  have hg₀ (x) : g (x, 0) ∈ V := by rw [← H.apply_one]; exact hH₀ 1 x
  have hg₁ (x) : g (x, 1) = W.point := by rw [← H.apply_one]; exact hH₁ 1 x
  have hgside (x) (hx : x ∈ Cube.boundary (Fin (n + 1))) (v) : g (x, v) ∈ U := by
    rw [← H.apply_one]
    exact hHside 1 x v hx
  have hclosed : IsClosed (Cube.boundary (Fin (n + 1))) := by
    have he : Cube.boundary (Fin (n + 1)) =
        ⋃ i : Fin (n + 1), ({x : Fin (n + 1) → I | x i = 0} ∪ {x | x i = 1}) := by
      ext x
      simp [Cube.boundary]
    rw [he]
    exact isClosed_iUnion_of_finite (fun i => (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const))
  obtain ⟨k, K, hk, hK₀, hK₁, hKside⟩ :=
    compressPrism_of_gridWindows g hU hV hclosed hgside hg₀
      (fun x => hg₁ x ▸ hpoint) hn hVwindow hUwindow
  let J := H.trans K
  have hJ₀ (t : I) (x : Fin (n + 1) → I) : J (t, (x, 0)) ∈ V := by
    rw [show J = H.trans K from rfl, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hH₀ _ _
    · exact hK₀ _ _
  have hJ₁ (t : I) (x : Fin (n + 1) → I) : J (t, (x, 1)) = W.point := by
    rw [show J = H.trans K from rfl, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hH₁ _ _
    · exact (hK₁ _ _).trans (hg₁ x)
  have hJside (t : I) (x : Fin (n + 1) → I) (v : I) (hx : x ∈ Cube.boundary (Fin (n + 1))) :
      J (t, (x, v)) ∈ U := by
    rw [show J = H.trans K from rfl, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hHside _ _ _ hx
    · exact hKside _ _ _ hx ▸ hgside x hx v
  obtain ⟨R, hR₀, hRB, hR₁⟩ := exists_boundaryStationaryReparam (n := n)
  let F : C(I × ((Fin (n + 1) → I) × I), W) :=
    J.toContinuousMap.comp ⟨fun p => ((R (p.1, p.2.1)).1, ((R (p.1, p.2.1)).2, p.2.2)),
      (continuous_fst.comp (R.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
        ((continuous_snd.comp (R.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
          (continuous_snd.comp continuous_snd))⟩
  let k' := F.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  refine ⟨k', ⟨F, ?_, fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, v⟩
    change J ((R (0, x)).1, ((R (0, x)).2, v)) = f (x, v)
    rw [hR₀, J.apply_zero]
  · rintro ⟨x, v⟩
    change J ((R (1, x)).1, ((R (1, x)).2, v)) ∈ U
    rcases hR₁ x with h | h
    · rw [h, J.apply_one]
      exact hk _
    · exact hJside _ _ _ h
  · exact fun t x => hJ₀ (R (t, x)).1 (R (t, x)).2
  · exact fun t x => hJ₁ (R (t, x)).1 (R (t, x)).2
  · intro t x v hx
    change J ((R (t, x)).1, ((R (t, x)).2, v)) = f (x, v)
    rw [hRB t x hx, J.apply_zero]


section FinitePasting

variable {J X Y : Type*} [Finite J] [TopologicalSpace X] [TopologicalSpace Y]

/-- Paste a compatible family of maps on a finite closed cover, with
pointwise agreement on each member of the cover. -/
theorem exists_continuousMap_of_closedCover
    (C : J → Set X) (hclosed : ∀ j, IsClosed (C j)) (hcover : ⋃ j, C j = univ)
    (f : ∀ j, C(C j, Y))
    (hagree : ∀ i j x (hi : x ∈ C i) (hj : x ∈ C j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    ∃ g : C(X, Y), ∀ i (x : C i), g x.val = f i x := by
  classical
  have hex (x : X) : ∃ j, x ∈ C j := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  let g (x : X) : Y := f (hex x).choose ⟨x, (hex x).choose_spec⟩
  have he (i : J) (x : C i) : g x.val = f i x :=
    hagree _ _ _ (hex x.val).choose_spec x.property
  have hcont (i : J) : ContinuousOn g (C i) :=
    continuousOn_iff_continuous_domRestrict.mpr (Continuous.congr (f i).continuous (fun x => (he i x).symm))
  exact ⟨⟨g, (locallyFinite_of_finite C).continuous hcover hclosed hcont⟩, he⟩

end FinitePasting


section CellwiseInduction

variable {J X Y : Type*} [Finite J] [TopologicalSpace X] [TopologicalSpace Y]
variable (C : J → Set X)

private abbrev HomotopyOn (i : J) := C(I × C i, Y)

private def AgreeOnOverlap {i j : J} (F : HomotopyOn (Y := Y) C i)
    (G : HomotopyOn (Y := Y) C j) : Prop :=
  ∀ (t : I) x (hi : x ∈ C i) (hj : x ∈ C j), F (t, ⟨x, hi⟩) = G (t, ⟨x, hj⟩)

private def doubleTime : C(I, I) :=
  ⟨fun t => ⟨min (2 * (t : ℝ)) 1, le_min (mul_nonneg (by norm_num) t.property.1) zero_le_one, min_le_right _ _⟩,
    ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _⟩

private def finishDuringFirstHalf {i : J} (F : HomotopyOn (Y := Y) C i) :
    HomotopyOn (Y := Y) C i :=
  F.comp ⟨fun p => (doubleTime p.1, p.2),
    (doubleTime.continuous.comp continuous_fst).prodMk continuous_snd⟩

/-- Assemble cell homotopies across successive skeleta. At each stage, paste
the homotopies already constructed on the lower-dimensional faces. The cell
extension may reparametrize the prescribed boundary homotopy to the first
half of the time interval so it can deform the interior during the second half. -/
private theorem exists_compatibleCellHomotopies [DecidableEq J]
    (B : J → Set X) (dim : J → ℕ) (hclosed : ∀ i, IsClosed (C i))
    (hbelow : ∀ i x, x ∈ B i → ∃ j, dim j < dim i ∧ C j ⊆ B i ∧ x ∈ C j)
    (hoverlap : ∀ i j, i ≠ j → dim j ≤ dim i → C i ∩ C j ⊆ B i)
    (P : ∀ i, HomotopyOn (Y := Y) C i → Prop)
    (hdelay : ∀ i F, P i F → P i (finishDuringFirstHalf C F))
    (hextend : ∀ (i : J) (G : C(I × B i, Y)),
      (∀ (j : J), dim j < dim i → C j ⊆ B i →
        ∃ H : HomotopyOn (Y := Y) C j, P j H ∧
          ∀ t x (hb : x ∈ B i) (hj : x ∈ C j), H (t, ⟨x, hj⟩) = G (t, ⟨x, hb⟩)) →
      ∃ F : HomotopyOn (Y := Y) C i, P i F ∧
        ∀ t x (hc : x ∈ C i) (hb : x ∈ B i), F (t, ⟨x, hc⟩) = G (doubleTime t, ⟨x, hb⟩))
    (m : ℕ) :
    ∃ F : ∀ i : {i : J // dim i < m}, HomotopyOn (Y := Y) C i.val,
      (∀ i, P i.val (F i)) ∧ (∀ i j, AgreeOnOverlap C (F i) (F j)) := by
  classical
  induction m with
  | zero =>
    exact ⟨fun i => (Nat.not_lt_zero _ i.property).elim,
      fun i => (Nat.not_lt_zero _ i.property).elim,
      fun i => (Nat.not_lt_zero _ i.property).elim⟩
  | succ m ih =>
    obtain ⟨F, hP, hAgree⟩ := ih
    have hNew (i : J) (hi : dim i = m) :
        ∃ G : HomotopyOn (Y := Y) C i, P i G ∧
          ∀ (j : {j : J // dim j < m}) t x (hc : x ∈ C i) (hb : x ∈ B i)
            (hj : x ∈ C j.val), G (t, ⟨x, hc⟩) =
              finishDuringFirstHalf C (F j) (t, ⟨x, hj⟩) := by
      let J' := {j : J // dim j < m ∧ C j ⊆ B i}
      let D (j : J') : Set (I × B i) := {p | p.2.val ∈ C j.val}
      have hDclosed (j : J') : IsClosed (D j) :=
        (hclosed j.val).preimage (continuous_subtype_val.comp continuous_snd)
      have hDcover : ⋃ j, D j = univ := by
        apply eq_univ_of_forall
        intro p
        obtain ⟨j, hj, hjB, hjx⟩ := hbelow i p.2.val p.2.property
        exact mem_iUnion.mpr ⟨⟨j, hi ▸ hj, hjB⟩, hjx⟩
      let L (j : J') : C(D j, Y) :=
        (F ⟨j.val, j.property.1⟩).comp
          ⟨fun p => (p.val.1, ⟨p.val.2.val, p.property⟩),
            (continuous_fst.comp continuous_subtype_val).prodMk
              (((continuous_subtype_val.comp continuous_snd).comp
                continuous_subtype_val).subtype_mk _)⟩
      obtain ⟨G, hG⟩ := exists_continuousMap_of_closedCover D hDclosed hDcover L
        (fun j k p hj hk => hAgree ⟨j.val, j.property.1⟩ ⟨k.val, k.property.1⟩ p.1 p.2.val hj hk)
      have hG' (j : {j : J // dim j < m}) t x (hb : x ∈ B i) (hx : x ∈ C j.val) :
          G (t, ⟨x, hb⟩) = F j (t, ⟨x, hx⟩) := by
        obtain ⟨k, hk, hkB, hkx⟩ := hbelow i x hb
        exact (hG ⟨k, hi ▸ hk, hkB⟩ ⟨(t, ⟨x, hb⟩), hkx⟩).trans
          (hAgree ⟨k, hi ▸ hk⟩ j t x hkx hx)
      obtain ⟨K, hKP, hKB⟩ := hextend i G (fun j hj _ =>
        ⟨F ⟨j, hi ▸ hj⟩, hP ⟨j, hi ▸ hj⟩, fun t x hb hx => (hG' ⟨j, hi ▸ hj⟩ t x hb hx).symm⟩)
      exact ⟨K, hKP, fun j t x hc hb hj => (hKB t x hc hb).trans (hG' j (doubleTime t) x hb hj)⟩
    let K (i : {i : J // dim i < m + 1}) : HomotopyOn (Y := Y) C i.val :=
      if hi : dim i.val < m then finishDuringFirstHalf C (F ⟨i.val, hi⟩)
      else (hNew i.val (by have := i.property; omega)).choose
    have hKnew (i : {i : J // dim i < m + 1}) (hi : ¬ dim i.val < m)
        (j : {j : J // dim j < m}) t x (hc : x ∈ C i.val) (hb : x ∈ B i.val)
        (hj : x ∈ C j.val) : K i (t, ⟨x, hc⟩) =
          finishDuringFirstHalf C (F j) (t, ⟨x, hj⟩) := by
      simp only [K, dite_eq_right hi]
      exact (hNew i.val (by have := i.property; omega)).choose_spec.2 j t x hc hb hj
    refine ⟨K, ?_, ?_⟩
    · intro i
      dsimp only [K]
      split_ifs with hi
      · exact hdelay _ _ (hP ⟨i.val, hi⟩)
      · exact (hNew i.val (by have := i.property; omega)).choose_spec.1
    · intro i j t x hix hjx
      by_cases he : i = j
      · subst j
        rfl
      have hij : i.val ≠ j.val := fun h => he (Subtype.ext h)
      by_cases hi : dim i.val < m <;> by_cases hj : dim j.val < m
      · simpa only [K, dite_eq_left hi, dite_eq_left hj, finishDuringFirstHalf, ContinuousMap.comp_apply, ContinuousMap.coe_mk] using
          hAgree ⟨i.val, hi⟩ ⟨j.val, hj⟩ (doubleTime t) x hix hjx
      · have hb := hoverlap j.val i.val hij.symm (by omega) ⟨hjx, hix⟩
        rw [hKnew j hj ⟨i.val, hi⟩ t x hjx hb hix, show K i =
          finishDuringFirstHalf C (F ⟨i.val, hi⟩) from dite_eq_left hi]
      · have hb := hoverlap i.val j.val hij (by omega) ⟨hix, hjx⟩
        rw [hKnew i hi ⟨j.val, hj⟩ t x hix hb hjx, show K j =
          finishDuringFirstHalf C (F ⟨j.val, hj⟩) from dite_eq_left hj]
      · have hxB := hoverlap i.val j.val hij (by have := i.property; have := j.property; omega)
          ⟨hix, hjx⟩
        have hyB := hoverlap j.val i.val hij.symm (by have := i.property; have := j.property; omega)
          ⟨hjx, hix⟩
        obtain ⟨k, hk, _, hkx⟩ := hbelow i.val x hxB
        have hk' : dim k < m := by have := i.property; omega
        exact (hKnew i hi ⟨k, hk'⟩ t x hix hxB hkx).trans
          (hKnew j hj ⟨k, hk'⟩ t x hjx hyB hkx).symm

end CellwiseInduction


section GridFaces

/-- A coordinate of a grid face is a vertex or one elementary grid interval. -/
structure GridAxis (N : ℕ) where
  low : Fin (N + 1)
  high : Fin (N + 1)
  ordered : low ≤ high
  adjacent : high.val ≤ low.val + 1

private theorem GridAxis.ext {N : ℕ} {a b : GridAxis N}
    (hl : a.low = b.low) (hh : a.high = b.high) : a = b := by
  cases a
  cases b
  cases hl
  cases hh
  rfl

instance {N : ℕ} : Finite (GridAxis N) :=
  Finite.of_injective (fun a : GridAxis N => (a.low, a.high))
    (fun _ _ h => GridAxis.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

abbrev GridFace (m N : ℕ) := Fin m → GridAxis N

/-- The closed carrier of a grid face. -/
def gridFaceSet {m N : ℕ} (a : GridFace m N) : Set (Fin m → I) :=
  {x | ∀ i, ((a i).low.val : ℝ) / N ≤ (x i : ℝ) ∧
    (x i : ℝ) ≤ ((a i).high.val : ℝ) / N}

/-- The boundary consists of endpoints in the nonconstant coordinates. -/
def gridFaceBoundary {m N : ℕ} (a : GridFace m N) : Set (Fin m → I) :=
  {x ∈ gridFaceSet a | ∃ i, (a i).low < (a i).high ∧
    ((x i : ℝ) = ((a i).low.val : ℝ) / N ∨ (x i : ℝ) = ((a i).high.val : ℝ) / N)}

open Classical in
/-- The dimension counts the coordinates that vary along the face. -/
noncomputable def gridFaceDim {m N : ℕ} (a : GridFace m N) : ℕ :=
  (Finset.univ.filter (fun i => (a i).low < (a i).high)).card

theorem isClosed_gridFaceSet {m N : ℕ} (a : GridFace m N) : IsClosed (gridFaceSet a) := by
  have he : gridFaceSet a = ⋂ i, {x : Fin m → I |
      ((a i).low.val : ℝ) / N ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ ((a i).high.val : ℝ) / N} := by
    ext x
    simp [gridFaceSet]
  rw [he]
  apply isClosed_iInter
  intro i
  have hi : Continuous (fun x : Fin m → I => (x i : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact (isClosed_le continuous_const hi).inter (isClosed_le hi continuous_const)

theorem gridFaceBoundary_covered {m N : ℕ} {a : GridFace m N} {x : Fin m → I}
    (hx : x ∈ gridFaceBoundary a) :
    ∃ b : GridFace m N, gridFaceDim b < gridFaceDim a ∧
      gridFaceSet b ⊆ gridFaceBoundary a ∧ x ∈ gridFaceSet b := by
  classical
  obtain ⟨hx, j, hj, he⟩ := hx
  have hk : ∃ k : Fin (N + 1), (k = (a j).low ∨ k = (a j).high) ∧
      (x j : ℝ) = (k.val : ℝ) / N := by
    rcases he with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  obtain ⟨k, hk', hk⟩ := hk
  let b := Function.update a j ⟨k, k, le_rfl, Nat.le_succ _⟩
  have hb : b j = ⟨k, k, le_rfl, Nat.le_succ _⟩ := Function.update_self _ _ _
  have ho (i : Fin m) (h : i ≠ j) : b i = a i := Function.update_of_ne h _ _
  refine ⟨b, ?_, ?_, ?_⟩
  · unfold gridFaceDim
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      by_cases e : i = j
      · subst i
        rw [hb] at h
        exact (lt_irrefl _ h).elim
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho i e ▸ h⟩
    · intro eq
      have hj' : j ∈ Finset.univ.filter (fun i => (a i).low < (a i).high) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hh := (Finset.mem_filter.mp (eq.symm ▸ hj')).2
      rw [hb] at hh
      exact lt_irrefl _ hh
  · intro y hy
    have hye : (y j : ℝ) = (k.val : ℝ) / N := by
      have h := hy j
      rw [hb] at h
      exact le_antisymm h.2 h.1
    have hL : ((a j).low.val : ℝ) ≤ (a j).high.val := by exact_mod_cast (a j).ordered
    have hD : ((a j).low.val : ℝ) / N ≤ ((a j).high.val : ℝ) / N :=
      div_le_div_of_nonneg_right hL (Nat.cast_nonneg N)
    refine ⟨?_, j, hj, hk'.elim (fun h => Or.inl (h ▸ hye)) (fun h => Or.inr (h ▸ hye))⟩
    intro i
    by_cases h : i = j
    · subst i
      rcases hk' with h | h
      · rw [h] at hye
        exact ⟨hye.ge, hye.le.trans hD⟩
      · rw [h] at hye
        exact ⟨hD.trans hye.ge, hye.le⟩
    · have eq := hy i
      rw [ho i h] at eq
      exact eq
  · intro i
    by_cases h : i = j
    · subst i
      simp only [hb]
      exact ⟨hk.ge, hk.le⟩
    · rw [ho i h]
      exact hx i

private theorem eq_gridAxis_of_interior {N : ℕ} (hN : 0 < N) {a b : GridAxis N} {x : ℝ}
    (ha₀ : (a.low.val : ℝ) / N < x) (ha₁ : x < (a.high.val : ℝ) / N)
    (hb₀ : (b.low.val : ℝ) / N ≤ x) (hb₁ : x ≤ (b.high.val : ℝ) / N) : a = b := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have ha₀' := (div_lt_iff₀ hp).mp ha₀
  have ha₁' := (lt_div_iff₀ hp).mp ha₁
  have hb₀' := (div_le_iff₀ hp).mp hb₀
  have hb₁' := (le_div_iff₀ hp).mp hb₁
  have ha : a.low.val < a.high.val := by exact_mod_cast ha₀'.trans ha₁'
  have h₁ : b.low.val < a.high.val := by exact_mod_cast hb₀'.trans_lt ha₁'
  have h₂ : a.low.val < b.high.val := by exact_mod_cast ha₀'.trans_le hb₁'
  have ha' := a.adjacent
  have hb' := b.adjacent
  exact GridAxis.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem gridFace_overlap_subset_boundary {m N : ℕ} {a b : GridFace m N} (hN : 0 < N)
    (hne : a ≠ b) (hd : gridFaceDim b ≤ gridFaceDim a) :
    gridFaceSet a ∩ gridFaceSet b ⊆ gridFaceBoundary a := by
  classical
  intro x hx
  by_contra h
  have ha0 (i : Fin m) (hi : (a i).low < (a i).high) :
      ((a i).low.val : ℝ) / N < (x i : ℝ) :=
    lt_of_le_of_ne (hx.1 i).1 (fun he => h ⟨hx.1, i, hi, Or.inl he.symm⟩)
  have ha1 (i : Fin m) (hi : (a i).low < (a i).high) :
      (x i : ℝ) < ((a i).high.val : ℝ) / N :=
    lt_of_le_of_ne (hx.1 i).2 (fun he => h ⟨hx.1, i, hi, Or.inr he⟩)
  have he (i : Fin m) (hi : (a i).low < (a i).high) : a i = b i :=
    eq_gridAxis_of_interior hN (ha0 i hi) (ha1 i hi) (hx.2 i).1 (hx.2 i).2
  have hsub : Finset.univ.filter (fun i => (a i).low < (a i).high) ⊆
      Finset.univ.filter (fun i => (b i).low < (b i).high) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he i hi' ▸ hi'⟩
  have hEq := Finset.eq_of_subset_of_card_le hsub hd
  apply hne
  funext i
  by_cases hi : (a i).low < (a i).high
  · exact he i hi
  · have hbi : ¬ (b i).low < (b i).high := by
      intro ht
      have hb' : i ∈ Finset.univ.filter (fun i => (b i).low < (b i).high) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
      have hmem : i ∈ Finset.univ.filter (fun i => (a i).low < (a i).high) := hEq.symm ▸ hb'
      exact hi (Finset.mem_filter.mp hmem).2
    have hal := le_antisymm (a i).ordered (le_of_not_gt hi)
    have hbl := le_antisymm (b i).ordered (le_of_not_gt hbi)
    have hxa : (x i : ℝ) = ((a i).low.val : ℝ) / N :=
      le_antisymm (by simpa only [← hal] using (hx.1 i).2) (hx.1 i).1
    have hxb : (x i : ℝ) = ((b i).low.val : ℝ) / N :=
      le_antisymm (by simpa only [← hbl] using (hx.2 i).2) (hx.2 i).1
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hval := (div_left_inj' hN').mp (hxa.symm.trans hxb)
    have hlow : (a i).low = (b i).low := Fin.ext (by exact_mod_cast hval)
    exact GridAxis.ext hlow (hal.symm.trans (hlow.trans hbl))

/-- Every grid face is contained in a full-dimensional box of the same grid. -/
theorem gridFace_subset_gridBox {m N : ℕ} (hN : 0 < N) (a : GridFace m N) :
    ∃ k : Fin m → Fin N, gridFaceSet a ⊆ gridBox k := by
  have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  let k : Fin m → Fin N := fun i => ⟨min (a i).low.val (N - 1),
    (min_le_right _ _).trans_lt (by omega)⟩
  refine ⟨k, fun x hx i => ?_⟩
  have hkl : (k i).val ≤ (a i).low.val := min_le_left _ _
  have hkh : (a i).high.val ≤ (k i).val + 1 := by
    have h := (a i).adjacent
    have hm := (a i).high.isLt
    change (a i).high.val ≤ min (a i).low.val (N - 1) + 1
    omega
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hkl) hN').trans (hx i).1,
    (hx i).2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hkh) hN')⟩


private abbrev ActiveAxis {m N : ℕ} (a : GridFace m N) :=
  {i : Fin m // (a i).low < (a i).high}

private theorem gridAxis_high_eq_succ {N : ℕ} {a : GridAxis N} (h : a.low < a.high) :
    a.high.val = a.low.val + 1 :=
  le_antisymm a.adjacent (Nat.succ_le_of_lt h)

private theorem gridAxis_high_eq_low {N : ℕ} {a : GridAxis N} (h : ¬ a.low < a.high) :
    a.high = a.low :=
  le_antisymm (le_of_not_gt h) a.ordered

private noncomputable def gridFaceParam {m N : ℕ} (a : GridFace m N) (i : Fin m)
    (z : ActiveAxis a → I) : ℝ :=
  if h : (a i).low < (a i).high then
    ((a i).low.val + (z ⟨i, h⟩ : ℝ)) / N
  else (a i).low.val / N

private theorem gridFaceParam_bounds {m N : ℕ} (a : GridFace m N) (i : Fin m)
    (z : ActiveAxis a → I) :
    ((a i).low.val : ℝ) / N ≤ gridFaceParam a i z ∧
      gridFaceParam a i z ≤ ((a i).high.val : ℝ) / N := by
  classical
  unfold gridFaceParam
  split_ifs with h
  · have he : ((a i).high.val : ℝ) = (a i).low.val + 1 := by
      exact_mod_cast gridAxis_high_eq_succ h
    exact ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right (z ⟨i, h⟩).property.1)
      (Nat.cast_nonneg N), div_le_div_of_nonneg_right
        (he ▸ add_le_add_right (z ⟨i, h⟩).property.2 _) (Nat.cast_nonneg N)⟩
  · simp only [gridAxis_high_eq_low h, le_refl, and_self]

/-- The face parametrization scales active coordinates and fills fixed ones
with their prescribed vertex. -/
private noncomputable def gridFaceHomeomorph {m N : ℕ} (hN : 0 < N) (a : GridFace m N) :
    (ActiveAxis a → I) ≃ₜ gridFaceSet a := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let F : (ActiveAxis a → I) → gridFaceSet a := fun z =>
    ⟨fun i => ⟨gridFaceParam a i z,
      (div_nonneg (Nat.cast_nonneg _) hN'.le).trans (gridFaceParam_bounds a i z).1,
      (gridFaceParam_bounds a i z).2.trans ((div_le_one hN').mpr
        (by exact_mod_cast Nat.le_of_lt_succ (a i).high.isLt))⟩,
      fun i => gridFaceParam_bounds a i z⟩
  let G : gridFaceSet a → (ActiveAxis a → I) := fun x i =>
    ⟨(x.val i.val : ℝ) * N - (a i.val).low.val, by
      have hl := (div_le_iff₀ hN').mp (x.property i.val).1
      have hu := (le_div_iff₀ hN').mp (x.property i.val).2
      have he : ((a i.val).high.val : ℝ) = (a i.val).low.val + 1 := by
        exact_mod_cast gridAxis_high_eq_succ i.property
      constructor <;> linarith⟩
  refine ⟨⟨F, G, ?_, ?_⟩, ?_, ?_⟩
  · intro z
    funext i
    apply Subtype.ext
    change gridFaceParam a i.val z * N - (a i.val).low.val = (z i : ℝ)
    rw [gridFaceParam, dite_eq_left i.property, div_mul_cancel₀ _ hN'.ne']
    ring
  · intro x
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change gridFaceParam a i (G x) = (x.val i : ℝ)
    rw [gridFaceParam]
    split_ifs with hi
    · change ((a i).low.val + ((x.val i : ℝ) * N - (a i).low.val)) / N = (x.val i : ℝ)
      exact (div_eq_iff hN'.ne').mpr (by ring)
    · exact le_antisymm (x.property i).1 (by
        simpa only [gridAxis_high_eq_low hi] using (x.property i).2)
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    unfold gridFaceParam
    split_ifs
    · exact (continuous_const.add (continuous_subtype_val.comp (continuous_apply _))).div_const _
    · exact continuous_const
  · apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp ((continuous_apply _).comp
      continuous_subtype_val)).mul continuous_const).sub continuous_const

private theorem gridFaceHomeomorph_mem_boundary {m N : ℕ} (hN : 0 < N) (a : GridFace m N)
    (z : ActiveAxis a → I) :
    (gridFaceHomeomorph hN a z).val ∈ gridFaceBoundary a ↔ z ∈ Cube.boundary (ActiveAxis a) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he (i : Fin m) (hi : (a i).low < (a i).high) :
      ((gridFaceHomeomorph hN a z).val i : ℝ) = ((a i).low.val + (z ⟨i, hi⟩ : ℝ)) / N := by
    change gridFaceParam a i z = _
    rw [gridFaceParam, dite_eq_left hi]
  have hends (i : Fin m) (hi : (a i).low < (a i).high) :
      ((gridFaceHomeomorph hN a z).val i : ℝ) = ((a i).low.val : ℝ) / N ∨
      ((gridFaceHomeomorph hN a z).val i : ℝ) = ((a i).high.val : ℝ) / N ↔
      z ⟨i, hi⟩ = 0 ∨ z ⟨i, hi⟩ = 1 := by
    have hh : ((a i).high.val : ℝ) = (a i).low.val + 1 := by
      exact_mod_cast gridAxis_high_eq_succ hi
    rw [he i hi, hh, div_left_inj' hN', div_left_inj' hN']
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext (by change (z ⟨i, hi⟩ : ℝ) = 0; linarith))
      · exact Or.inr (Subtype.ext (by change (z ⟨i, hi⟩ : ℝ) = 1; linarith))
    · rintro (h | h)
      · exact Or.inl (by rw [h]; simp)
      · exact Or.inr (by rw [h]; rfl)
  constructor
  · rintro ⟨_, i, hi, hx⟩
    exact ⟨⟨i, hi⟩, (hends i hi).mp hx⟩
  · rintro ⟨i, hi⟩
    exact ⟨(gridFaceHomeomorph hN a z).property, i.val, i.property, (hends _ _).mpr hi⟩


private def restrictGridCoordinates {m N : ℕ} (r : Bool) (a : GridFace m N)
    (z : ActiveAxis a → I) (i : ActiveAxis a) : Prop :=
  (if r then (5 : ℝ) / 8 else 1 / 8) < (z i : ℝ) ∧
    (z i : ℝ) < (if r then (7 : ℝ) / 8 else 3 / 8)

private theorem gridFaceWindow_iff {m N : ℕ} (hN : 0 < N) (r : Bool)
    (a : GridFace m N) (z : ActiveAxis a → I) (i : Fin m) :
    InGridWindow N r ((gridFaceHomeomorph hN a z).val i) ↔
      ∃ hi : (a i).low < (a i).high, restrictGridCoordinates r a z ⟨i, hi⟩ := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  let x := (gridFaceHomeomorph hN a z).val
  have hx (hi : (a i).low < (a i).high) :
      (x i : ℝ) = ((a i).low.val + (z ⟨i, hi⟩ : ℝ)) / N := by
    change gridFaceParam a i z = _
    rw [gridFaceParam, dite_eq_left hi]
  have hb₀ := (gridFaceHomeomorph hN a z).property i |>.1
  have hb₁ := (gridFaceHomeomorph hN a z).property i |>.2
  change ((a i).low.val : ℝ) / N ≤ (x i : ℝ) at hb₀
  change (x i : ℝ) ≤ ((a i).high.val : ℝ) / N at hb₁
  have hlow : 0 < (if r then (5 : ℝ) / 8 else 1 / 8) := by cases r <;> norm_num
  have hhigh : (if r then (7 : ℝ) / 8 else 3 / 8) < 1 := by cases r <;> norm_num
  constructor
  · rintro ⟨k, hk₀, hk₁⟩
    have hka : (k.val : ℝ) < (a i).high.val := by
      linarith [(div_lt_iff₀ hp).mp hk₀, (le_div_iff₀ hp).mp hb₁]
    have hak : ((a i).low.val : ℝ) < (k.val : ℝ) + 1 := by
      linarith [(lt_div_iff₀ hp).mp hk₁, (div_le_iff₀ hp).mp hb₀]
    have hka' : k.val < (a i).high.val := by exact_mod_cast hka
    have hak' : (a i).low.val < k.val + 1 := by exact_mod_cast hak
    have hadj := (a i).adjacent
    have he : k.val = (a i).low.val := by omega
    have hi : (a i).low < (a i).high := show (a i).low.val < (a i).high.val from by omega
    refine ⟨hi, ?_⟩
    change _ / _ < (x i : ℝ) at hk₀
    change (x i : ℝ) < _ / _ at hk₁
    rw [hx hi, he, div_lt_div_iff_of_pos_right hp] at hk₀ hk₁
    exact ⟨(add_lt_add_iff_left _).mp hk₀, (add_lt_add_iff_left _).mp hk₁⟩
  · rintro ⟨hi, h⟩
    have hh : (a i).high.val = (a i).low.val + 1 := gridAxis_high_eq_succ hi
    have hk : (a i).low.val < N := by
      have := (a i).high.isLt
      omega
    refine ⟨⟨(a i).low.val, hk⟩, ?_, ?_⟩
    · change _ / _ < (x i : ℝ)
      rw [hx hi, div_lt_div_iff_of_pos_right hp]
      exact add_lt_add_right h.1 _
    · change (x i : ℝ) < _ / _
      rw [hx hi, div_lt_div_iff_of_pos_right hp]
      exact add_lt_add_right h.2 _


private theorem card_activeAxis {m N : ℕ} (a : GridFace m N) :
    Fintype.card (ActiveAxis a) = gridFaceDim a := by
  classical
  exact Fintype.card_subtype (fun i => (a i).low < (a i).high)

private noncomputable def activeAxisEquiv {m N : ℕ} (a : GridFace m N) :
    ActiveAxis a ≃ Fin (gridFaceDim a) := by
  classical
  exact (Fintype.equivFin _).trans (finCongr (card_activeAxis a))

private noncomputable def gridFaceFiniteCube {m N : ℕ} (hN : 0 < N) (a : GridFace m N) :
    (Fin (gridFaceDim a) → I) ≃ₜ gridFaceSet a :=
  (Homeomorph.piCongrLeft (Y := fun _ => I) (activeAxisEquiv a)).symm.trans (gridFaceHomeomorph hN a)

private theorem gridFaceFiniteCube_mem_boundary {m N : ℕ} (hN : 0 < N)
    (a : GridFace m N) (z : Fin (gridFaceDim a) → I) :
    (gridFaceFiniteCube hN a z).val ∈ gridFaceBoundary a ↔
      z ∈ Cube.boundary (Fin (gridFaceDim a)) := by
  change (gridFaceHomeomorph hN a (z ∘ activeAxisEquiv a)).val ∈ gridFaceBoundary a ↔ _
  rw [gridFaceHomeomorph_mem_boundary]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨activeAxisEquiv a i, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨(activeAxisEquiv a).symm j, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj⟩

private def slabCenter (r : Bool) : ℝ := if r then 5 / 6 else 1 / 6

private theorem gridCoordinates_gridFaceFiniteCube {m N : ℕ} (hN : 0 < N)
    (r : Bool) (a : GridFace m N) (z : Fin (gridFaceDim a) → I) :
    (gridCoordinates N r (gridFaceFiniteCube hN a z).val).card =
      (Finset.univ.filter (fun j : Fin (gridFaceDim a) =>
        slabCenter r - (1 / 4) * slabCenter r < (z j : ℝ) ∧
        (z j : ℝ) < slabCenter r + (1 / 4) * (1 - slabCenter r))).card := by
  classical
  let e : Fin (gridFaceDim a) ↪ Fin m :=
    ⟨fun j => ((activeAxisEquiv a).symm j).val, fun _ _ h =>
      (activeAxisEquiv a).symm.injective (Subtype.ext h)⟩
  let c := Finset.univ.filter (fun j : Fin (gridFaceDim a) =>
    slabCenter r - (1 / 4) * slabCenter r < (z j : ℝ) ∧
    (z j : ℝ) < slabCenter r + (1 / 4) * (1 - slabCenter r))
  apply Eq.trans _ (Finset.card_map e)
  congr 1
  ext i
  rw [gridCoordinates, Finset.mem_filter, Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  change InGridWindow N r ((gridFaceHomeomorph hN a (z ∘ activeAxisEquiv a)).val i) ↔ _
  rw [gridFaceWindow_iff hN]
  have hslab (x : ℝ) : ((if r then (5 : ℝ) / 8 else 1 / 8) < x ∧
      x < (if r then (7 : ℝ) / 8 else 3 / 8)) ↔
        slabCenter r - (1 / 4) * slabCenter r < x ∧
        x < slabCenter r + (1 / 4) * (1 - slabCenter r) := by
    cases r <;> norm_num [slabCenter]
  constructor
  · rintro ⟨h, hz⟩
    refine ⟨activeAxisEquiv a ⟨i, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslab _ |>.mp hz⟩, ?_⟩
    change ((activeAxisEquiv a).symm (activeAxisEquiv a ⟨i, h⟩)).val = i
    rw [Equiv.symm_apply_apply]
  · rintro ⟨j, hj, hij⟩
    subst i
    refine ⟨((activeAxisEquiv a).symm j).property, ?_⟩
    have hz := (Finset.mem_filter.mp hj).2
    have hh := (hslab _).mpr hz
    change _ < (z (activeAxisEquiv a ((activeAxisEquiv a).symm j)) : ℝ) ∧
      (z (activeAxisEquiv a ((activeAxisEquiv a).symm j)) : ℝ) < _
    rwa [Equiv.apply_symm_apply]


end GridFaces


section ArmConnectivity

private theorem connectedThrough_of_basedHomeomorph {X Y : BasedSpace.{u}}
    (e : X ≃ₜ Y) (he : e X.point = Y.point) {c : ℕ} (hc : ConnectedThrough X c) :
    ConnectedThrough Y c := by
  let := hc.1
  refine ⟨e.pathConnectedSpace, ?_⟩
  intro i hi hle
  cases i with
  | zero => omega
  | succ n =>
    let f : BasedMap X Y := ⟨e, he⟩
    let g : BasedMap Y X := ⟨e.symm, (congrArg e.symm he).symm.trans (e.symm_apply_apply _)⟩
    let f' := KTheoryFoundations.TopologyModelSpec.piSuccMap n (pointedMap f)
    let g' := KTheoryFoundations.TopologyModelSpec.piSuccMap n (pointedMap g)
    have hfg (p : HomotopyGroup.Pi (n + 1) Y Y.point) : f' (g' p) = p := by
      refine Quotient.inductionOn p fun q => ?_
      apply congrArg Quotient.mk'
      exact GenLoop.ext _ _ fun x => e.apply_symm_apply (q x)
    exact ⟨fun a b => (hfg a).symm.trans ((congrArg f' ((hc.2 _ hi hle).elim (g' a) (g' b))).trans
      (hfg b))⟩

private def armSubset {W : BasedSpace.{u}} {U : Set W} (hU : W.point ∈ U) (V : Set W) :
    Set (basedSubset W U hU) := Subtype.val ⁻¹' V

private def armSubsetHomeomorph {W : BasedSpace.{u}} {U V S : Set W}
    (hU : W.point ∈ U) (hV : W.point ∈ V) (hS : W.point ∈ S)
    (hs : ∀ x : W, x ∈ S ↔ x ∈ U ∧ x ∈ V) :
    basedSubset W S hS ≃ₜ basedSubset (basedSubset W U hU) (armSubset hU V) hV where
  toFun x := ⟨⟨x.val, ((hs x.val).mp x.property).1⟩, ((hs x.val).mp x.property).2⟩
  invFun x := ⟨x.val.val, (hs x.val.val).mpr ⟨x.val.property, x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := by
    let X := basedSubset (basedSubset W U hU) (armSubset hU V) hV
    have h : Continuous (fun x : X => x.val) := continuous_subtype_val
    exact (continuous_subtype_val.comp h).subtype_mk _

private def armFiberHomeomorph {W : BasedSpace.{u}} {U V S : Set W}
    (hU : W.point ∈ U) (hV : W.point ∈ V) (hS : W.point ∈ S)
    (hs : ∀ x : W, x ∈ S ↔ x ∈ U ∧ x ∈ V) :
    fiber (subsetInclusion (hs := hS) (ht := hU) (fun _ hx => ((hs _).mp hx).1)) ≃ₜ
      fiber (intoSpace (S := armSubset hU V) hV) := by
  let e := armSubsetHomeomorph hU hV hS hs
  let a : BasedMap (basedSubset W S hS)
      (basedSubset (basedSubset W U hU) (armSubset hU V) hV) := ⟨e, rfl⟩
  let b : BasedMap (basedSubset (basedSubset W U hU) (armSubset hU V) hV)
      (basedSubset W S hS) := ⟨e.symm, rfl⟩
  let j := subsetInclusion (hs := hS) (ht := hU) (fun _ hx => ((hs _).mp hx).1)
  let f := mapFiber (j := j) (k := intoSpace (S := armSubset hU V) hV) a
    (BasedMap.id (basedSubset W U hU)) (fun _ => rfl)
  let g := mapFiber (j := intoSpace (S := armSubset hU V) hV) (k := j) b
    (BasedMap.id (basedSubset W U hU)) (fun _ => rfl)
  refine ⟨⟨f, g, ?_, ?_⟩, f.hom.continuous, g.hom.continuous⟩
  · intro p
    exact Subtype.ext (Prod.ext (e.symm_apply_apply p.val.1) (ContinuousMap.ext (fun _ => rfl)))
  · intro p
    exact Subtype.ext (Prod.ext (e.apply_symm_apply p.val.1) (ContinuousMap.ext (fun _ => rfl)))

private theorem arm_pairConnected {W : BasedSpace.{u}} {U V S : Set W}
    (hU : W.point ∈ U) (hV : W.point ∈ V) (hS : W.point ∈ S)
    (hs : ∀ x : W, x ∈ S ↔ x ∈ U ∧ x ∈ V) {r : ℕ}
    (h : PairConnectedThrough (subsetInclusion (hs := hS) (ht := hU) (fun _ hx => ((hs _).mp hx).1)) r) :
    PairConnectedThrough (intoSpace (S := armSubset hU V) hV) r :=
  ⟨h.1, fun hr => connectedThrough_of_basedHomeomorph (armFiberHomeomorph hU hV hS hs) (by
    exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext (fun _ => rfl)))) (h.2 hr)⟩

end ArmConnectivity


private noncomputable def cubeWindows {d : ℕ} (r : Bool) (z : Fin d → I) : Finset (Fin d) :=
  open Classical in
  Finset.univ.filter (fun j : Fin d =>
    slabCenter r - (1 / 4) * slabCenter r < (z j : ℝ) ∧
    (z j : ℝ) < slabCenter r + (1 / 4) * (1 - slabCenter r))

private theorem cubeDeformToWindows {X : BasedSpace.{u}} {S : Set X} (hs : X.point ∈ S)
    (hS : PathConnectedSpace (basedSubset X S hs)) {r d : ℕ}
    (hconn : PairConnectedThrough (intoSpace hs) r) (color : Bool) (f : C(Fin d → I, X))
    (hb : ∀ x ∈ Cube.boundary (Fin d), f x ∉ S → r + 1 ≤ (cubeWindows color x).card) :
    ∃ g : C(Fin d → I, X), f.HomotopicRel g (Cube.boundary _) ∧
      ∀ x, g x ∉ S → r + 1 ≤ (cubeWindows color x).card := by
  by_cases hd : d ≤ r
  · have hf (x) (hx : x ∈ Cube.boundary (Fin d)) : f x ∈ S := by
      by_contra h
      have hm := (hb x hx h).trans (Finset.card_le_univ _)
      rw [Fintype.card_fin] at hm
      omega
    obtain ⟨g, H, hg⟩ := cubeIntoSubset_of_pairConnected hs hS hconn hd f hf
    exact ⟨g, H, fun x hx => (hx (hg x)).elim⟩
  · cases d with
    | zero => omega
    | succ d =>
      have hc : 0 < slabCenter color := by cases color <;> norm_num [slabCenter]
      have hc' : slabCenter color < 1 := by cases color <;> norm_num [slabCenter]
      exact cubeLocalize f Sᶜ hc hc' (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
        (show r + 1 ≤ d + 1 by omega) hb

private theorem deformGridFace {m N : ℕ} (hN : 0 < N) (a : GridFace m N)
    {X : BasedSpace.{u}} {S : Set X} (hs : X.point ∈ S) (hS : PathConnectedSpace (basedSubset X S hs))
    {r : ℕ} (hc : PairConnectedThrough (intoSpace hs) r) (color : Bool)
    (f : C(gridFaceSet a, X))
    (hb : ∀ x : gridFaceSet a, x.val ∈ gridFaceBoundary a → f x ∉ S →
      r + 1 ≤ (gridCoordinates N color x.val).card) :
    ∃ g : C(gridFaceSet a, X), f.HomotopicRel g (Subtype.val ⁻¹' gridFaceBoundary a) ∧
      ∀ x, g x ∉ S → r + 1 ≤ (gridCoordinates N color x.val).card := by
  let e := gridFaceFiniteCube hN a
  obtain ⟨g, ⟨H⟩, hg⟩ := cubeDeformToWindows hs hS hc color
    (f.comp ⟨e, e.continuous⟩) (fun z hz hf => by
      rw [cubeWindows, ← gridCoordinates_gridFaceFiniteCube hN]
      exact hb (e z) ((gridFaceFiniteCube_mem_boundary hN a z).mpr hz) hf)
  let G : C(gridFaceSet a, X) := g.comp ⟨e.symm, e.symm.continuous⟩
  refine ⟨G, ⟨⟨⟨H.toContinuousMap.comp ⟨fun p => (p.1, e.symm p.2),
    continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩, ?_, ?_⟩, ?_⟩⟩, ?_⟩
  · intro x
    exact (H.apply_zero (e.symm x)).trans (congrArg f (e.apply_symm_apply x))
  · intro x
    exact H.apply_one (e.symm x)
  · intro t x hx
    have he : (e (e.symm x)).val ∈ gridFaceBoundary a := by rw [e.apply_symm_apply]; exact hx
    exact (H.eq_fst t ((gridFaceFiniteCube_mem_boundary hN a (e.symm x)).mp he)).trans
      (congrArg f (e.apply_symm_apply x))
  · intro x hx
    have h := hg (e.symm x) hx
    rw [cubeWindows, ← gridCoordinates_gridFaceFiniteCube hN, e.apply_symm_apply x] at h
    exact h


private theorem extendGridFaceBoundary {m N : ℕ} (hN : 0 < N) (a : GridFace m N)
    {Y : Type*} [TopologicalSpace Y] (f : C(gridFaceSet a, Y))
    (G : C(I × gridFaceBoundary a, Y))
    (hG₀ : ∀ x : gridFaceBoundary a, G (0, x) = f ⟨x.val, x.property.1⟩) :
    ∃ (g : C(gridFaceSet a, Y)) (H : f.Homotopy g),
      ∀ t (x : gridFaceBoundary a), H (t, ⟨x.val, x.property.1⟩) = G (t, x) := by
  let e := gridFaceFiniteCube hN a
  let F := f.comp ⟨e, e.continuous⟩
  let b : C(Cube.boundary (Fin (gridFaceDim a)), gridFaceBoundary a) :=
    ⟨fun x => ⟨(e x.val).val, (gridFaceFiniteCube_mem_boundary hN a x.val).mpr x.property⟩,
      ((continuous_subtype_val.comp e.continuous).comp continuous_subtype_val).subtype_mk _⟩
  let G' : C(I × Cube.boundary (Fin (gridFaceDim a)), Y) :=
    G.comp ⟨fun p => (p.1, b p.2), continuous_fst.prodMk (b.continuous.comp continuous_snd)⟩
  obtain ⟨g, H, hH⟩ := extendCubeBoundary F G' (fun x => hG₀ (b x))
  refine ⟨g.comp ⟨e.symm, e.symm.continuous⟩,
    ⟨H.toContinuousMap.comp ⟨fun p => (p.1, e.symm p.2),
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩,
      fun x => (H.apply_zero _).trans (congrArg f (e.apply_symm_apply x)),
      fun x => H.apply_one _⟩, ?_⟩
  intro t x
  let y : gridFaceSet a := ⟨x.val, x.property.1⟩
  have hy : (e (e.symm y)).val ∈ gridFaceBoundary a := by rw [e.apply_symm_apply]; exact x.property
  let z : Cube.boundary (Fin (gridFaceDim a)) :=
    ⟨e.symm y, (gridFaceFiniteCube_mem_boundary hN a (e.symm y)).mp hy⟩
  have hb : b z = x := by
    apply Subtype.ext
    change (e (e.symm y)).val = y.val
    rw [e.apply_symm_apply]
  exact (hH t z).trans (congrArg (fun v => G (t, v)) hb)

private theorem extendLocalizedGridFace {m N : ℕ} (hN : 0 < N) (a : GridFace m N)
    {X : BasedSpace.{u}} {S : Set X} (hs : X.point ∈ S) (hS : PathConnectedSpace (basedSubset X S hs))
    {r : ℕ} (hc : PairConnectedThrough (intoSpace hs) r) (color : Bool)
    (f : C(gridFaceSet a, X)) (G : C(I × gridFaceBoundary a, X))
    (hG₀ : ∀ x : gridFaceBoundary a, G (0, x) = f ⟨x.val, x.property.1⟩)
    (hG₁ : ∀ x : gridFaceBoundary a, G (1, x) ∉ S → r + 1 ≤ (gridCoordinates N color x.val).card) :
    ∃ (g : C(gridFaceSet a, X)) (H : f.Homotopy g),
      (∀ t (x : gridFaceBoundary a), H (t, ⟨x.val, x.property.1⟩) = G (doubleTime t, x)) ∧
      (∀ x, g x ∉ S → r + 1 ≤ (gridCoordinates N color x.val).card) := by
  obtain ⟨k, K, hK⟩ := extendGridFaceBoundary hN a f G hG₀
  have hend (x : gridFaceSet a) (hx : x.val ∈ gridFaceBoundary a) (hk : k x ∉ S) :
      r + 1 ≤ (gridCoordinates N color x.val).card :=
    hG₁ ⟨x.val, hx⟩ (fun h => hk ((K.apply_one x).symm ▸ ((hK 1 ⟨x.val, hx⟩).symm ▸ h)))
  obtain ⟨g, ⟨L⟩, hg⟩ := deformGridFace hN a hs hS hc color k hend
  refine ⟨g, K.trans L.toHomotopy, ?_, hg⟩
  intro t x
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs with h
  · have he : doubleTime t = ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨t.property.1, h⟩⟩ := Subtype.ext (min_eq_left (by linarith))
    rw [he]
    exact hK _ x
  · have he : doubleTime t = 1 := Subtype.ext (min_eq_right (by linarith [lt_of_not_ge h]))
    rw [he]
    exact (L.eq_fst _ x.property).trans ((K.apply_one _).symm.trans (hK 1 x))


private theorem exists_gridFace_at {m N : ℕ} (hN : 0 < N) (x : Fin m → I) :
    ∃ a : GridFace m N, x ∈ gridFaceSet a ∧
      ∀ y ∈ gridFaceSet a, ∀ i, (x i = 0 ∨ x i = 1) → y i = x i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  choose k hk using fun i => exists_mem_gridInterval hN (x i)
  let a (i : Fin m) : GridAxis N :=
    if x i = 0 then ⟨0, 0, le_rfl, Nat.le_succ _⟩
    else if x i = 1 then ⟨⟨N, Nat.lt_succ_self _⟩, ⟨N, Nat.lt_succ_self _⟩, le_rfl, Nat.le_succ _⟩
    else ⟨⟨(k i).val, Nat.lt_succ_of_lt (k i).isLt⟩, ⟨(k i).val + 1, Nat.succ_lt_succ (k i).isLt⟩,
      Nat.le_succ _, le_rfl⟩
  refine ⟨a, ?_, ?_⟩
  · intro i
    show ((a i).low.val : ℝ) / N ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ ((a i).high.val : ℝ) / N
    by_cases h : x i = 0
    · simp [a, h]
    · by_cases h' : x i = 1
      · simp [a, h', hN'.ne']
      · simpa only [a, ite_eq_right h, ite_eq_right h', Nat.cast_add, Nat.cast_one, gridInterval] using hk i
  · intro y hy i he
    have hb := hy i
    rcases he with h | h
    · apply Subtype.ext
      rw [h]
      exact le_antisymm (by simpa [a, h] using hb.2) (y i).property.1
    · have h0 : x i ≠ 0 := by rw [h]; exact one_ne_zero
      apply Subtype.ext
      rw [h]
      exact le_antisymm (y i).property.2 (by simpa [a, h0, h, hN'.ne'] using hb.1)

private structure LocalizedFaceHomotopy {m N : ℕ} {W : BasedSpace.{u}}
    (f : C(Fin m → I, W)) (U V : Set W) (r s : ℕ) (a : GridFace m N)
    (H : C(I × gridFaceSet a, W)) : Prop where
  start : ∀ x : gridFaceSet a, H (0, x) = f x.val
  keeps : ∀ T : Set W, T = U ∨ T = V → MapsTo f (gridFaceSet a) T →
    ∀ t (x : gridFaceSet a), H (t, x) ∈ T
  fixes : MapsTo f (gridFaceSet a) U → MapsTo f (gridFaceSet a) V →
    ∀ t (x : gridFaceSet a), H (t, x) = f x.val
  windowsU : ∀ x : gridFaceSet a, H (1, x) ∉ V → r + 1 ≤ (gridCoordinates N false x.val).card
  windowsV : ∀ x : gridFaceSet a, H (1, x) ∉ U → s + 1 ≤ (gridCoordinates N true x.val).card

private theorem localizedFaceHomotopy_delay {m N : ℕ} {W : BasedSpace.{u}}
    {f : C(Fin m → I, W)} {U V : Set W} {r s : ℕ} {a : GridFace m N}
    {H : C(I × gridFaceSet a, W)} (h : LocalizedFaceHomotopy f U V r s a H) :
    LocalizedFaceHomotopy f U V r s a
      (finishDuringFirstHalf (fun a : GridFace m N => gridFaceSet a) H) := by
  have h0 : doubleTime 0 = 0 := by apply Subtype.ext; norm_num [doubleTime]
  have h1 : doubleTime 1 = 1 := by apply Subtype.ext; norm_num [doubleTime]
  exact ⟨fun x => by simpa only [finishDuringFirstHalf, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, h0] using h.start x,
    fun T hT hf t x => h.keeps T hT hf (doubleTime t) x,
    fun hU hV t x => h.fixes hU hV (doubleTime t) x,
    fun x => by simpa only [finishDuringFirstHalf, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, h1] using h.windowsU x,
    fun x => by simpa only [finishDuringFirstHalf, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, h1] using h.windowsV x⟩

private theorem gridFaceExtension {m N : ℕ} (hN : 0 < N) {W : BasedSpace.{u}}
    (f : C(Fin m → I, W)) {U V : Set W} (hU : W.point ∈ U) (hV : W.point ∈ V)
    {r s : ℕ}
    (hPath : PathConnectedSpace (basedSubset W (U ∩ V) ⟨hU, hV⟩))
    (hRU : PairConnectedThrough (intersectionIntoLeft hU hV) r)
    (hSV : PairConnectedThrough (subsetInclusion (hs := show W.point ∈ U ∩ V from ⟨hU, hV⟩)
      (ht := hV) inter_subset_right) s)
    (a : GridFace m N) (hcover : MapsTo f (gridFaceSet a) U ∨ MapsTo f (gridFaceSet a) V)
    (G : C(I × gridFaceBoundary a, W))
    (hG : ∀ (b : GridFace m N), gridFaceDim b < gridFaceDim a →
      gridFaceSet b ⊆ gridFaceBoundary a →
      ∃ H : C(I × gridFaceSet b, W), LocalizedFaceHomotopy f U V r s b H ∧
        ∀ t x (ha : x ∈ gridFaceBoundary a) (hb : x ∈ gridFaceSet b),
          H (t, ⟨x, hb⟩) = G (t, ⟨x, ha⟩)) :
    ∃ H : C(I × gridFaceSet a, W), LocalizedFaceHomotopy f U V r s a H ∧
      ∀ t x (ha : x ∈ gridFaceSet a) (hb : x ∈ gridFaceBoundary a),
        H (t, ⟨x, ha⟩) = G (doubleTime t, ⟨x, hb⟩) := by
  have hG₀ (x : gridFaceBoundary a) : G (0, x) = f x.val := by
    obtain ⟨b, hd, hba, hx⟩ := gridFaceBoundary_covered x.property
    obtain ⟨J, hJ, he⟩ := hG b hd hba
    exact (he 0 x.val x.property hx).symm.trans (hJ.start ⟨x.val, hx⟩)
  have hGarm (T : Set W) (hT : T = U ∨ T = V) (hTa : MapsTo f (gridFaceSet a) T)
      (t : I) (x : gridFaceBoundary a) : G (t, x) ∈ T := by
    obtain ⟨b, hd, hba, hx⟩ := gridFaceBoundary_covered x.property
    obtain ⟨J, hJ, he⟩ := hG b hd hba
    rw [← he t x.val x.property hx]
    exact hJ.keeps T hT (fun _ hy => hTa (hba hy).1) t ⟨x.val, hx⟩
  have hGwindows (x : gridFaceBoundary a) :
      (G (1, x) ∉ V → r + 1 ≤ (gridCoordinates N false x.val).card) ∧
      (G (1, x) ∉ U → s + 1 ≤ (gridCoordinates N true x.val).card) := by
    obtain ⟨b, hd, hba, hx⟩ := gridFaceBoundary_covered x.property
    obtain ⟨J, hJ, he⟩ := hG b hd hba
    rw [← he 1 x.val x.property hx]
    exact ⟨hJ.windowsU ⟨x.val, hx⟩, hJ.windowsV ⟨x.val, hx⟩⟩
  have move (T R : Set W) (ht : W.point ∈ T) (hr : W.point ∈ R) (hT : T = U ∨ T = V)
      (hTa : MapsTo f (gridFaceSet a) T) (q : ℕ) (color : Bool)
      (hPath' : PathConnectedSpace (basedSubset (basedSubset W T ht) (armSubset ht R) hr))
      (hconn : PairConnectedThrough (intoSpace (S := armSubset ht R) hr) q)
      (hwin : ∀ x : gridFaceBoundary a, G (1, x) ∉ R →
        q + 1 ≤ (gridCoordinates N color x.val).card) :
      ∃ H : C(I × gridFaceSet a, W),
        (∀ x : gridFaceSet a, H (0, x) = f x.val) ∧
        (∀ t (x : gridFaceSet a), H (t, x) ∈ T) ∧
        (∀ x : gridFaceSet a, H (1, x) ∉ R → q + 1 ≤ (gridCoordinates N color x.val).card) ∧
        ∀ t x (ha : x ∈ gridFaceSet a) (hb : x ∈ gridFaceBoundary a),
          H (t, ⟨x, ha⟩) = G (doubleTime t, ⟨x, hb⟩) := by
    let f' : C(gridFaceSet a, basedSubset W T ht) :=
      ⟨fun x => ⟨f x.val, hTa x.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let G' : C(I × gridFaceBoundary a, basedSubset W T ht) :=
      ⟨fun p => ⟨G p, hGarm T hT hTa p.1 p.2⟩, G.continuous.subtype_mk _⟩
    obtain ⟨g', K, hKb, hKw⟩ := extendLocalizedGridFace hN a (X := basedSubset W T ht) (S := armSubset ht R) hr hPath' hconn color f' G'
      (fun x => Subtype.ext (hG₀ x)) hwin
    exact ⟨(intoSpace ht).hom.comp K.toContinuousMap,
      fun x => congrArg Subtype.val (K.apply_zero x),
      fun t x => (K (t, x)).property,
      fun x hx => hKw x (by
        change (K (1, x)).val ∉ R at hx
        rw [K.apply_one] at hx
        exact hx),
      fun t x _ hb => congrArg Subtype.val (hKb t ⟨x, hb⟩)⟩
  by_cases hUa : MapsTo f (gridFaceSet a) U
  · by_cases hVa : MapsTo f (gridFaceSet a) V
    · let F := f.comp ⟨fun p : I × gridFaceSet a => p.2.val, continuous_subtype_val.comp continuous_snd⟩
      refine ⟨F, ⟨fun _ => rfl, ?_, fun _ _ _ _ => rfl,
        fun x h => (h (hVa x.property)).elim, fun x h => (h (hUa x.property)).elim⟩, ?_⟩
      · rintro T (rfl | rfl) hT t x <;> exact hT x.property
      · intro t x ha hb
        obtain ⟨b, hd, hba, hx⟩ := gridFaceBoundary_covered hb
        obtain ⟨J, hJ, he⟩ := hG b hd hba
        exact (hJ.fixes (fun _ hy => hUa (hba hy).1) (fun _ hy => hVa (hba hy).1)
          (doubleTime t) ⟨x, hx⟩).symm.trans (he _ x hb hx)
    · have hs' (x : W) : x ∈ U ∩ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
      let := hPath
      obtain ⟨F, hF₀, hFarm, hFwin, hFB⟩ := move U V hU hV (Or.inl rfl) hUa r false
        ((armSubsetHomeomorph hU hV (show W.point ∈ U ∩ V from ⟨hU, hV⟩)
          hs').pathConnectedSpace) (arm_pairConnected hU hV _ hs' hRU)
        (fun x => (hGwindows x).1)
      refine ⟨F, ⟨hF₀, ?_, fun _ hv => (hVa hv).elim, hFwin,
        fun x h => (h (hFarm 1 x)).elim⟩, hFB⟩
      rintro T (rfl | rfl) ht
      · exact hFarm
      · exact (hVa ht).elim
  · have hs' (x : W) : x ∈ U ∩ V ↔ x ∈ V ∧ x ∈ U := and_comm
    let := hPath
    obtain ⟨F, hF₀, hFarm, hFwin, hFB⟩ := move V U hV hU (Or.inr rfl)
      (hcover.resolve_left hUa) s true
      ((armSubsetHomeomorph hV hU (show W.point ∈ U ∩ V from ⟨hU, hV⟩)
          hs').pathConnectedSpace) (arm_pairConnected hV hU _ hs' hSV)
      (fun x => (hGwindows x).2)
    refine ⟨F, ⟨hF₀, ?_, fun hu _ => (hUa hu).elim,
      fun x h => (h (hFarm 1 x)).elim, hFwin⟩, hFB⟩
    rintro T (rfl | rfl) ht
    · exact (hUa ht).elim
    · exact hFarm


/-- A subordinate grid retains the carrier of each face. In particular the
bottom and sides keep their required memberships and the constant top is fixed. -/
private theorem localizeOpenCoverPrism {W : BasedSpace.{u}} {U V : Set W}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hpointU : W.point ∈ U) (hpointV : W.point ∈ V) (r s m : ℕ)
    (hPath : PathConnectedSpace (basedSubset W (U ∩ V) ⟨hpointU, hpointV⟩))
    (hRU : PairConnectedThrough (intersectionIntoLeft hpointU hpointV) r)
    (hSV : PairConnectedThrough (subsetInclusion
      (hs := show W.point ∈ U ∩ V from ⟨hpointU, hpointV⟩) (ht := hpointV) inter_subset_right) s)
    (f : C((Fin m → I) × I, W)) (hf₀ : ∀ x, f (x, 0) ∈ V)
    (hf₁ : ∀ x, f (x, 1) = W.point)
    (hfside : ∀ x ∈ Cube.boundary (Fin m), ∀ v, f (x, v) ∈ U) :
    ∃ (N : ℕ) (g : C((Fin m → I) × I, W)) (H : f.Homotopy g),
      (∀ t x, H (t, (x, 0)) ∈ V) ∧ (∀ t x, H (t, (x, 1)) = W.point) ∧
      (∀ t x v, x ∈ Cube.boundary (Fin m) → H (t, (x, v)) ∈ U) ∧
      (∀ x t, g (x, t) ∉ V → r + 1 ≤ (gridCoordinates N false (appendTime m (x, t))).card) ∧
      (∀ x t, g (x, t) ∉ U → s + 1 ≤ (gridCoordinates N true (appendTime m (x, t))).card) := by
  classical
  let split : C((Fin (m + 1) → I), (Fin m → I) × I) :=
    ⟨fun z => (Fin.init z, z (Fin.last m)), (continuous_init m).prodMk (continuous_apply _)⟩
  let f' := f.comp split
  obtain ⟨N, hN, hf'⟩ := exists_subordinateGrid f' hU hV hcover
  have hsub (a : GridFace (m + 1) N) :
      MapsTo f' (gridFaceSet a) U ∨ MapsTo f' (gridFaceSet a) V := by
    obtain ⟨k, hk⟩ := gridFace_subset_gridBox hN a
    exact (hf' k).imp (fun h => h.mono_left hk) (fun h => h.mono_left hk)
  let cells : GridFace (m + 1) N → Set (Fin (m + 1) → I) := gridFaceSet
  have hd (a : GridFace (m + 1) N) : gridFaceDim a < m + 2 := by
    unfold gridFaceDim
    have h := Finset.card_le_univ (Finset.univ.filter (fun i => (a i).low < (a i).high))
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨F, hFP, hFA⟩ := exists_compatibleCellHomotopies cells gridFaceBoundary gridFaceDim
    isClosed_gridFaceSet (fun _ _ => gridFaceBoundary_covered)
    (fun _ _ => gridFace_overlap_subset_boundary hN)
    (LocalizedFaceHomotopy f' U V r s)
    (fun _ _ => localizedFaceHomotopy_delay)
    (fun a => gridFaceExtension hN f' hpointU hpointV hPath hRU hSV a (hsub a)) (m + 2)
  let cylinder (a : GridFace (m + 1) N) : Set (I × (Fin (m + 1) → I)) :=
    {p | p.2 ∈ cells a}
  have hclosed (a : GridFace (m + 1) N) : IsClosed (cylinder a) :=
    (isClosed_gridFaceSet a).preimage continuous_snd
  have hcov : ⋃ a, cylinder a = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨a, ha, _⟩ := exists_gridFace_at hN p.2
    exact mem_iUnion.mpr ⟨a, ha⟩
  let G (a : GridFace (m + 1) N) : C(cylinder a, W) :=
    (F ⟨a, hd a⟩).comp ⟨fun p => (p.val.1, ⟨p.val.2, p.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨K, hK⟩ := exists_continuousMap_of_closedCover cylinder hclosed hcov G
    (fun a b p ha hb => hFA ⟨a, hd a⟩ ⟨b, hd b⟩ p.1 p.2 ha hb)
  have hk (a : GridFace (m + 1) N) (t : I) (z : Fin (m + 1) → I) (hz : z ∈ cells a) :
      K (t, z) = F ⟨a, hd a⟩ (t, ⟨z, hz⟩) := hK a ⟨(t, z), hz⟩
  let L : C(I × ((Fin m → I) × I), W) :=
    K.comp ⟨fun p => (p.1, appendTime m p.2), continuous_fst.prodMk
      ((appendTime m).continuous.comp continuous_snd)⟩
  let g := L.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  have hsplit (x : Fin m → I) (v : I) : f' (appendTime m (x, v)) = f (x, v) := by
    change f (Fin.init (appendTime m (x, v)), appendTime m (x, v) (Fin.last m)) = f (x, v)
    simp only [appendTime, ContinuousMap.coe_mk, Fin.init_snoc, Fin.snoc_last]
  refine ⟨N, g, ⟨L, ?_, fun _ => rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, v⟩
    obtain ⟨a, ha, _⟩ := exists_gridFace_at hN (appendTime m (x, v))
    exact (hk a 0 _ ha).trans ((hFP ⟨a, hd a⟩).start ⟨_, ha⟩) |>.trans (hsplit x v)
  · intro t x
    obtain ⟨a, ha, hface⟩ := exists_gridFace_at hN (appendTime m (x, 0))
    have hVa : MapsTo f' (cells a) V := by
      intro z hz
      have h := hface z hz (Fin.last m) (Or.inl (by simp [appendTime]))
      have hz₀ : z (Fin.last m) = 0 := by simpa only [appendTime, ContinuousMap.coe_mk, Fin.snoc_last] using h
      change f (Fin.init z, z (Fin.last m)) ∈ V
      rw [hz₀]
      exact hf₀ _
    change K (t, appendTime m (x, 0)) ∈ V
    rw [hk a t _ ha]
    exact (hFP ⟨a, hd a⟩).keeps V (Or.inr rfl) hVa t ⟨_, ha⟩
  · intro t x
    obtain ⟨a, ha, hface⟩ := exists_gridFace_at hN (appendTime m (x, 1))
    have htop (z : Fin (m + 1) → I) (hz : z ∈ cells a) : f' z = W.point := by
      have h := hface z hz (Fin.last m) (Or.inr (by simp [appendTime]))
      have hz₁ : z (Fin.last m) = 1 := by simpa only [appendTime, ContinuousMap.coe_mk, Fin.snoc_last] using h
      change f (Fin.init z, z (Fin.last m)) = W.point
      rw [hz₁]
      exact hf₁ _
    change K (t, appendTime m (x, 1)) = W.point
    rw [hk a t _ ha]
    exact ((hFP ⟨a, hd a⟩).fixes (fun _ hz => htop _ hz ▸ hpointU)
      (fun _ hz => htop _ hz ▸ hpointV) t ⟨_, ha⟩).trans ((hsplit x 1).trans (hf₁ x))
  · intro t x v hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨a, ha, hface⟩ := exists_gridFace_at hN (appendTime m (x, v))
    have hUa : MapsTo f' (cells a) U := by
      intro z hz
      have h := hface z hz i.castSucc (by simpa only [appendTime, ContinuousMap.coe_mk,
        Fin.snoc_castSucc] using hi)
      have he : z i.castSucc = x i := by simpa only [appendTime, ContinuousMap.coe_mk, Fin.snoc_castSucc] using h
      have hinit : Fin.init z i = 0 ∨ Fin.init z i = 1 := by
        change z i.castSucc = 0 ∨ z i.castSucc = 1
        rw [he]
        exact hi
      exact hfside (Fin.init z) ⟨i, hinit⟩ (z (Fin.last m))
    change K (t, appendTime m (x, v)) ∈ U
    rw [hk a t _ ha]
    exact (hFP ⟨a, hd a⟩).keeps U (Or.inl rfl) hUa t ⟨_, ha⟩
  · intro x t
    obtain ⟨a, ha, _⟩ := exists_gridFace_at hN (appendTime m (x, t))
    change K (1, appendTime m (x, t)) ∉ V → _
    rw [hk a 1 _ ha]
    exact (hFP ⟨a, hd a⟩).windowsU ⟨_, ha⟩
  · intro x t
    obtain ⟨a, ha, _⟩ := exists_gridFace_at hN (appendTime m (x, t))
    change K (1, appendTime m (x, t)) ∉ U → _
    rw [hk a 1 _ ha]
    exact (hFP ⟨a, hd a⟩).windowsV ⟨_, ha⟩

/-- Homotopy excision for a two-set open cover, on the based path-fiber groups. -/
theorem openCoverExcision : Specs.Expected.openCoverExcision.{u} := by
  intro W U V hU hV r s hoU hoV hcover hPath hr hs hRU hSV
  have hcompress (k : ℕ) (hk : k + 1 < r + s) : HasPrismCompression W U V (k + 1) :=
    prismCompression_of_gridLocalization hoU hoV hU hk
      (localizeOpenCoverPrism hoU hoV hcover hU hV r s (k + 1) hPath hRU hSV)
  refine ⟨fun n hn => ⟨?_, ?_⟩, fun n hn => ?_⟩
  · exact inclusionPi_injective_of_prismCompression hU hV n (hcompress (n + 1) (by omega))
  · exact inclusionPi_surjective_of_prismCompression hU hV n (hcompress n (by omega))
  · exact inclusionPi_surjective_of_prismCompression hU hV n (hcompress n (by omega))

end JointGeometry.RelativeExcision.OpenCover
