import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeSimplexBoundary
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeDiskHomotopy
import Batteries.Tactic.OpenPrivate
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# The alternating simplex boundary in relative homotopy

First fold the side faces of a filled cube into one cap, using the prism cut and
reflection formulas. Then compare the iterated cone parametrization of the
ordered simplex with a homeomorphism of pairs. Deleting a cubical coordinate
gives the ordered affine face map after a cyclic permutation, whose sign gives
the corresponding term of the singular boundary.
-/

noncomputable section

open CategoryTheory Set
open scoped unitInterval Topology

universe u v

namespace KTheoryFoundations.Topology.RelativeSimplexBoundary

open TopologyModelSpec RelativeDiskHomotopySpec
open private diskOfMap diskHomotopy toPrism fromPrism
  fromPrism_toPrism toPrism_fromPrism prismBoundary_iff_cubeBoundary mem_prismBoundary
  continuous_halfInterval clamp continuous_clamp
  clamp_eq_zero clamp_eq_one prismDiskClass_eq_of_represents
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeDiskHomotopy

/-- A cube with its boundary mapped to the specified subspace. -/
private structure Disk (J : Type v) (P : SpacePair.{u}) where
  map : C(I^J, P.space)
  boundary : ∀ x ∈ Cube.boundary J, map x ∈ P.subspace

private abbrev Axis (n : ℕ) := Option (Fin (n + 1))

private def Disk.toPair {n : ℕ} {P : SpacePair.{u}} (f : Disk (Axis n) P) :
    prismPair.{u} (n + 1) ⟶ P :=
  diskOfMap f.map (fun x hx ↦ f.boundary x (prismBoundary_iff_cubeBoundary.mp hx))

private theorem Disk.toPair_apply {n : ℕ} {P : SpacePair.{u}} (f : Disk (Axis n) P)
    (x : I^(Axis n)) : f.toPair.map (toPrism x) = f.map x := by
  change f.map (fromPrism.{u} (toPrism.{u} x)) = f.map x
  rw [fromPrism_toPrism.{u}]

private def Disk.cls {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    (f : Disk (Axis n) P) : RelativePi n a :=
  prismDiskClass a f.toPair

private theorem Disk.ext_map {J : Type v} {P : SpacePair.{u}} {f g : Disk J P}
    (h : ∀ x, f.map x = g.map x) : f = g := by
  cases f
  cases g
  congr
  exact ContinuousMap.ext h

private theorem Disk.cls_homotopy {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) {f g : Disk (Axis n) P} (H : C(I × (I^(Axis n)), P.space))
    (h₀ : ∀ x, H (0, x) = f.map x) (h₁ : ∀ x, H (1, x) = g.map x)
    (hb : ∀ t x, x ∈ Cube.boundary (Axis n) → H (t, x) ∈ P.subspace) :
    f.cls a = g.cls a :=
  RelativeDiskHomotopy.prismDiskClass_homotopy a
    (diskHomotopy H (fun x ↦ (h₀ x).trans (f.toPair_apply x).symm)
      (fun x ↦ (h₁ x).trans (g.toPair_apply x).symm)
      (fun t x hx ↦ hb t x (prismBoundary_iff_cubeBoundary.mp hx)))

private theorem Disk.cls_trivial {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : Disk (Axis n) P) (hf : ∀ x, f.map x ∈ P.subspace) :
    f.cls a = 1 :=
  RelativeDiskHomotopy.prismDiskClass_trivial a f.toPair (fun _ ↦ hf _)

private def Disk.reparametrize {J : Type v} {P : SpacePair.{u}} (f : Disk J P)
    (g : C(I^J, I^J)) (hg : MapsTo g (Cube.boundary J) (Cube.boundary J)) :
    Disk J P := ⟨f.map.comp g, fun x hx ↦ f.boundary (g x) (hg hx)⟩

private def mix (s x y : I) : I :=
  ⟨(1 - (s : ℝ)) * x + (s : ℝ) * y, by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) x.2.1) (mul_nonneg s.2.1 y.2.1)
    · calc
        _ ≤ (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left x.2.2 (sub_nonneg.mpr s.2.2))
            (mul_le_mul_of_nonneg_left y.2.2 s.2.1)
        _ = 1 := by ring⟩

private theorem continuous_mix : Continuous (fun p : I × I × I ↦ mix p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem mix_continuous {X : Type*} [TopologicalSpace X] {s x y : X → I}
    (hs : Continuous s) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p ↦ mix (s p) (x p) (y p)) :=
  continuous_mix.comp (hs.prodMk (hx.prodMk hy))

@[simp] private theorem mix_zero (x y : I) : mix 0 x y = x := by
  apply Subtype.ext
  change (1 - 0) * (x : ℝ) + 0 * (y : ℝ) = x
  ring

@[simp] private theorem mix_one (x y : I) : mix 1 x y = y := by
  apply Subtype.ext
  change (1 - 1) * (x : ℝ) + 1 * (y : ℝ) = y
  ring

@[simp] private theorem mix_self (s x : I) : mix s x x = x := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * (x : ℝ) + (s : ℝ) * (x : ℝ) = x
  ring

private def coordMap {J : Type v} [DecidableEq J] (i : J) (m : C(I, I)) :
    C(I^J, I^J) :=
  ⟨fun x ↦ Function.update x i (m (x i)),
    (continuous_update i).comp (continuous_id.prodMk (m.continuous.comp (continuous_apply i)))⟩

private theorem coordMap_boundary {J : Type v} [DecidableEq J] (i : J) (m : C(I, I))
    (h₀ : m 0 = 0 ∨ m 0 = 1) (h₁ : m 1 = 0 ∨ m 1 = 1) :
    MapsTo (coordMap i m) (Cube.boundary J) (Cube.boundary J) := by
  rintro x ⟨j, hj⟩
  refine ⟨j, ?_⟩
  by_cases hij : j = i
  · subst j
    change Function.update x i (m (x i)) i = 0 ∨ Function.update x i (m (x i)) i = 1
    rw [Function.update_self]
    rcases hj with hx | hx
    · rwa [hx]
    · rwa [hx]
  · simpa [coordMap, Function.update_of_ne hij] using hj

private theorem Disk.cls_coordMap {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : Disk (Axis n) P) (i : Axis n) (m : C(I, I))
    (h₀ : m 0 = 0) (h₁ : m 1 = 1) :
    (f.reparametrize (coordMap i m)
      (coordMap_boundary i m (Or.inl h₀) (Or.inr h₁))).cls a = f.cls a := by
  symm
  let V : C(I × (I^(Axis n)), I^(Axis n)) :=
    ⟨fun p ↦ Function.update p.2 i (mix p.1 (p.2 i) (m (p.2 i))),
      (continuous_update i).comp (continuous_snd.prodMk
        (mix_continuous continuous_fst ((continuous_apply i).comp continuous_snd)
          (m.continuous.comp ((continuous_apply i).comp continuous_snd))))⟩
  apply f.cls_homotopy a (f.map.comp V)
  · intro x
    change f.map (Function.update x i (mix 0 (x i) (m (x i)))) = _
    rw [mix_zero, Function.update_eq_self]
  · intro x
    change f.map (Function.update x i (mix 1 (x i) (m (x i)))) = _
    rw [mix_one]
    rfl
  · intro t x hx
    apply f.boundary
    exact coordMap_boundary i
      ⟨fun s ↦ mix t s (m s), mix_continuous continuous_const continuous_id m.continuous⟩
      (Or.inl (by simp [h₀])) (Or.inr (by simp [h₁])) hx

private def reflection {J : Type v} [DecidableEq J] (i : J) : C(I^J, I^J) :=
  coordMap i ⟨unitInterval.symm, unitInterval.continuous_symm⟩

private theorem reflection_boundary {J : Type v} [DecidableEq J] (i : J) :
    MapsTo (reflection i) (Cube.boundary J) (Cube.boundary J) :=
  coordMap_boundary i _ (Or.inr unitInterval.symm_zero) (Or.inl unitInterval.symm_one)

private theorem Disk.cls_reflect_some {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : Disk (Axis n) P) (i : Fin (n + 1)) :
    (f.reparametrize (reflection (some i)) (reflection_boundary (some i))).cls a = (f.cls a)⁻¹ := by
  obtain ⟨g, hg, he⟩ := RelativeDiskHomotopy.prismDiskClass_reflection a f.toPair i
  have heq : (f.reparametrize (reflection (some i)) (reflection_boundary (some i))).toPair = g := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    ext z
    rw [hg]
    change f.map (reflection (some i) (fromPrism z)) = f.map (fromPrism (reflectedPrism i z))
    congr 1
    funext j
    rcases j with _ | j
    · rfl
    · change Function.update (fromPrism z) (some i) (unitInterval.symm (z.down.1 i)) (some j) =
        Function.update z.down.1 i (unitInterval.symm (z.down.1 i)) j
      have hj : fromPrism z (some j) = z.down.1 j := rfl
      by_cases h : j = i <;> simp [h, hj, Function.update_of_ne]
  exact (congrArg (prismDiskClass a) heq).trans he

private def half {J : Type v} [DecidableEq J] (i : J) (b : Bool) : C(I^J, I^J) :=
  coordMap i ⟨halfInterval b, continuous_halfInterval b⟩

private theorem Disk.cls_cut_some {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : Disk (Axis n) P) (i : Fin (n + 1))
    (hf : ∀ x : I^(Axis n), (x (some i) : ℝ) = 1 / 2 → f.map x ∈ P.subspace) :
    ∃ l r : Disk (Axis n) P,
      l.map = f.map.comp (half (some i) false) ∧
      r.map = f.map.comp (half (some i) true) ∧
      f.cls a = r.cls a * l.cls a := by
  obtain ⟨l, r, hl, hr, he⟩ := RelativeDiskHomotopy.prismDiskClass_cut a f.toPair i (fun z hz ↦
    hf (fromPrism z) hz)
  let ofPair (g : prismPair.{u} (n + 1) ⟶ P) : Disk (Axis n) P :=
    ⟨g.map.hom.comp toPrism, fun x hx ↦ g.mapsTo
      (mem_prismBoundary.mp (prismBoundary_iff_cubeBoundary.mpr hx))⟩
  have ho (g : prismPair.{u} (n + 1) ⟶ P) : (ofPair g).toPair = g := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    ext z
    change g.map (toPrism (fromPrism z)) = g.map z
    rw [toPrism_fromPrism]
  have hh (b : Bool) (g : prismPair.{u} (n + 1) ⟶ P)
      (hg : HalfRestriction f.toPair i b g) :
      (ofPair g).map = f.map.comp (half (some i) b) := by
    ext x
    change g.map (toPrism x) = _
    rw [hg]
    change f.map (fromPrism.{u} (halfPrism i b (toPrism.{u} x))) = f.map (half (some i) b x)
    congr 1
    funext j
    rcases j with _ | j
    · rfl
    · change Function.update (fun k ↦ x (some k)) i (halfInterval b (x (some i))) j =
        Function.update x (some i) (halfInterval b (x (some i))) (some j)
      by_cases h : j = i <;> simp [h, Function.update_of_ne]
  exact ⟨ofPair l, ofPair r, hh false l hl, hh true r hr, by simpa [Disk.cls, ho] using he⟩

/-- A quarter turn in two coordinates, through maps of the square boundary. -/
private def squareTurn (t : I) (x y : I) : I × I :=
  let X : ℝ := 2 * (x : ℝ) - 1
  let Y : ℝ := 2 * (y : ℝ) - 1
  let b : ℝ := t
  let a := 1 - b
  let D := a ^ 2 + b ^ 2
  (clamp (((a * X - b * Y) / D + 1) / 2),
   clamp (((b * X + a * Y) / D + 1) / 2))

private theorem squareTurn_continuous :
    Continuous (fun p : I × I × I ↦ squareTurn p.1 p.2.1 p.2.2) := by
  have hb (t : I) : (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
  unfold squareTurn
  refine (continuous_clamp.comp ?_).prodMk (continuous_clamp.comp ?_)
  · exact (((by fun_prop : Continuous (fun p : I × I × I ↦
      (1 - (p.1 : ℝ)) * (2 * (p.2.1 : ℝ) - 1) - (p.1 : ℝ) * (2 * (p.2.2 : ℝ) - 1)))).div
      (by fun_prop) (fun p ↦ hb p.1) |>.add continuous_const).div_const 2
  · exact (((by fun_prop : Continuous (fun p : I × I × I ↦
      (p.1 : ℝ) * (2 * (p.2.1 : ℝ) - 1) + (1 - (p.1 : ℝ)) * (2 * (p.2.2 : ℝ) - 1)))).div
      (by fun_prop) (fun p ↦ hb p.1) |>.add continuous_const).div_const 2

private theorem clamp_coe (x : I) : clamp (x : ℝ) = x := by
  apply Subtype.ext
  change max 0 (min 1 (x : ℝ)) = _
  rw [min_eq_right x.2.2, max_eq_right x.2.1]

private theorem squareTurn_zero (x y : I) : squareTurn 0 x y = (x, y) := by
  simp [squareTurn, clamp_coe]

private theorem squareTurn_one (x y : I) : squareTurn 1 x y = (unitInterval.symm y, x) := by
  have hy : (1 - 2 * (y : ℝ) + 1) / 2 = ((unitInterval.symm y : I) : ℝ) := by
    change _ = 1 - (y : ℝ)
    ring
  norm_num [squareTurn, clamp_coe]
  simpa [hy] using clamp_coe (unitInterval.symm y)

private theorem squareTurn_boundary (t x y : I)
    (h : (x = 0 ∨ x = 1) ∨ (y = 0 ∨ y = 1)) :
    ((squareTurn t x y).1 = 0 ∨ (squareTurn t x y).1 = 1) ∨
    ((squareTurn t x y).2 = 0 ∨ (squareTurn t x y).2 = 1) := by
  let b : ℝ := t
  let a : ℝ := 1 - b
  let D := a ^ 2 + b ^ 2
  let X : ℝ := 2 * (x : ℝ) - 1
  let Y : ℝ := 2 * (y : ℝ) - 1
  let U := (a * X - b * Y) / D
  let V := (b * X + a * Y) / D
  have hb : 0 ≤ b := t.2.1
  have ha : 0 ≤ a := sub_nonneg.mpr t.2.2
  have hab : a + b = 1 := by dsimp [a]; ring
  have hD : D ≠ 0 := by
    dsimp [D, a]
    nlinarith [sq_nonneg (b - 1 / 2)]
  have hX : X = a * U + b * V := by
    dsimp [U, V]
    field_simp
    ring
  have hY : Y = a * V - b * U := by
    dsimp [U, V]
    field_simp
    ring
  change ((clamp ((U + 1) / 2) = 0 ∨ clamp ((U + 1) / 2) = 1) ∨
    (clamp ((V + 1) / 2) = 0 ∨ clamp ((V + 1) / 2) = 1))
  by_contra! hn
  have hU : |U| < 1 := abs_lt.mpr
    ⟨by by_contra! h'; exact hn.1.1 (clamp_eq_zero (by linarith)),
     by by_contra! h'; exact hn.1.2 (clamp_eq_one (by linarith))⟩
  have hV : |V| < 1 := abs_lt.mpr
    ⟨by by_contra! h'; exact hn.2.1 (clamp_eq_zero (by linarith)),
     by by_contra! h'; exact hn.2.2 (clamp_eq_one (by linarith))⟩
  have hlt {p q : ℝ} (hp : |p| < 1) (hq : |q| < 1) : a * |p| + b * |q| < 1 := by
    calc
      _ ≤ a * max |p| |q| + b * max |p| |q| := by gcongr <;> simp
      _ = max |p| |q| := by rw [← add_mul, hab, one_mul]
      _ < 1 := max_lt hp hq
  have hX' : |X| < 1 := by
    rw [hX]
    apply (abs_add_le _ _).trans_lt
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using hlt hU hV
  have hY' : |Y| < 1 := by
    rw [hY, sub_eq_add_neg]
    apply (abs_add_le _ _).trans_lt
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using hlt hV hU
  rcases h with (rfl | rfl) | (rfl | rfl)
  · norm_num [X] at hX'
  · norm_num [X] at hX'
  · norm_num [Y] at hY'
  · norm_num [Y] at hY'

private def turnAt {J : Type v} [DecidableEq J] (i j : J) (t : I) (x : I^J) : I^J :=
  let p := squareTurn t (x i) (x j)
  Function.update (Function.update x i p.1) j p.2

private theorem turnAt_continuous {J : Type v} [DecidableEq J] (i j : J) :
    Continuous (fun p : I × (I^J) ↦ turnAt i j p.1 p.2) := by
  have h := squareTurn_continuous.comp (continuous_fst.prodMk
    (((continuous_apply i).comp (continuous_snd : Continuous (Prod.snd : I × (I^J) → _))).prodMk
      ((continuous_apply j).comp continuous_snd)))
  exact (continuous_update j).comp
    (((continuous_update i).comp (continuous_snd.prodMk h.fst)).prodMk h.snd)

private theorem turnAt_zero {J : Type v} [DecidableEq J] (i j : J) (x : I^J) :
    turnAt i j 0 x = x := by
  simp [turnAt, squareTurn_zero, Function.update_eq_self]

private theorem turnAt_boundary {J : Type v} [DecidableEq J] {i j : J} (hij : i ≠ j) (t : I) :
    MapsTo (turnAt i j t) (Cube.boundary J) (Cube.boundary J) := by
  rintro x ⟨k, hk⟩
  let p := squareTurn t (x i) (x j)
  have H (h : (x i = 0 ∨ x i = 1) ∨ (x j = 0 ∨ x j = 1)) :
      turnAt i j t x ∈ Cube.boundary J := by
    rcases squareTurn_boundary t (x i) (x j) h with h' | h'
    · exact ⟨i, by simpa [turnAt, Function.update_of_ne hij] using h'⟩
    · exact ⟨j, by simpa [turnAt] using h'⟩
  by_cases hi : k = i
  · exact H (Or.inl (hi ▸ hk))
  by_cases hj : k = j
  · exact H (Or.inr (hj ▸ hk))
  exact ⟨k, by simpa [turnAt, Function.update_of_ne hi, Function.update_of_ne hj] using hk⟩

private def turn {J : Type v} [DecidableEq J] (i j : J) : C(I^J, I^J) :=
  ⟨fun x ↦ turnAt i j 1 x, by
    let h : (I^J) → I × (I^J) := fun x ↦ (1, x)
    have hh : Continuous h := continuous_const.prodMk continuous_id
    exact Continuous.comp (f := h) (g := fun p : I × (I^J) ↦ turnAt i j p.1 p.2)
      (turnAt_continuous i j) hh⟩

private theorem turn_apply {J : Type v} [DecidableEq J] (i j : J) (x : I^J) :
    turn i j x = Function.update (Function.update x i (unitInterval.symm (x j))) j (x i) := by
  simp [turn, turnAt, squareTurn_one]

private theorem Disk.cls_turn {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : Disk (Axis n) P) {i j : Axis n} (hij : i ≠ j) :
    (f.reparametrize (turn i j) (turnAt_boundary hij 1)).cls a = f.cls a := by
  symm
  exact f.cls_homotopy a (f.map.comp ⟨_, turnAt_continuous i j⟩)
    (fun x ↦ congrArg f.map (turnAt_zero i j x)) (fun _ ↦ rfl)
    (fun t x hx ↦ f.boundary _ (turnAt_boundary hij t hx))

private theorem turn_inv {J : Type v} [DecidableEq J] {i j : J} (hij : i ≠ j) (x : I^J) :
    turn i j (turn j i x) = x := by
  rw [turn_apply, turn_apply]
  funext k
  by_cases hk₁ : k = i
  · subst k
    simp [Function.update_of_ne hij, Function.update_of_ne hij.symm, unitInterval.symm_symm]
  by_cases hk₂ : k = j
  · subst k
    simp
  simp [Function.update_of_ne hk₁, Function.update_of_ne hk₂]

private theorem turn_coordMap {J : Type v} [DecidableEq J] {i j : J} (hij : i ≠ j)
    (m : C(I, I)) (x : I^J) :
    turn i j (coordMap i m x) = coordMap j m (turn i j x) := by
  rw [turn_apply, show coordMap j m (turn i j x) =
    Function.update (turn i j x) j (m (turn i j x j)) from rfl, turn_apply]
  funext k
  change Function.update
    (Function.update (Function.update x i (m (x i))) i
      (unitInterval.symm (Function.update x i (m (x i)) j))) j
        (Function.update x i (m (x i)) i) k =
    Function.update (Function.update (Function.update x i (unitInterval.symm (x j))) j (x i))
      j (m (Function.update (Function.update x i (unitInterval.symm (x j))) j (x i) j)) k
  simp [Function.update_of_ne hij.symm]

private theorem Disk.cls_reflect {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : Disk (Axis n) P) (i : Axis n) :
    (f.reparametrize (reflection i) (reflection_boundary i)).cls a = (f.cls a)⁻¹ := by
  cases i with
  | some i => exact f.cls_reflect_some a i
  | none =>
    let j : Axis n := some 0
    have hj : j ≠ none := by simp [j]
    let g := f.reparametrize (turn j none) (turnAt_boundary hj 1)
    have he : g.reparametrize (reflection j) (reflection_boundary j) =
        (f.reparametrize (reflection none) (reflection_boundary none)).reparametrize
          (turn j none) (turnAt_boundary hj 1) :=
      Disk.ext_map (fun x ↦ congrArg f.map (turn_coordMap hj _ x))
    have h := g.cls_reflect_some a (0 : Fin (n + 1))
    change (g.reparametrize (reflection j) (reflection_boundary j)).cls a = (g.cls a)⁻¹ at h
    rw [he, Disk.cls_turn a _ hj, show g.cls a = f.cls a from f.cls_turn a hj] at h
    exact h

private theorem Disk.cls_cut {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : Disk (Axis n) P) (i : Axis n)
    (hf : ∀ x : I^(Axis n), (x i : ℝ) = 1 / 2 → f.map x ∈ P.subspace) :
    ∃ l r : Disk (Axis n) P,
      l.map = f.map.comp (half i false) ∧
      r.map = f.map.comp (half i true) ∧
      f.cls a = r.cls a * l.cls a := by
  cases i with
  | some i => exact f.cls_cut_some a i hf
  | none =>
    let j : Axis n := some 0
    have hj : j ≠ none := by simp [j]
    let g := f.reparametrize (turn j none) (turnAt_boundary hj 1)
    have hg (x : I^(Axis n)) (hx : (x j : ℝ) = 1 / 2) :
        g.map x ∈ P.subspace := by
      apply hf
      rw [turn_apply, Function.update_self]
      exact hx
    obtain ⟨l, r, hl, hr, he⟩ := g.cls_cut_some a 0 hg
    let unturn (d : Disk (Axis n) P) :=
      d.reparametrize (turn none j) (turnAt_boundary hj.symm 1)
    have hmap (b : Bool) (d : Disk (Axis n) P) (hd : d.map = g.map.comp (half j b)) :
        (unturn d).map = f.map.comp (half none b) := by
      ext x
      change d.map (turn none j x) = f.map (half none b x)
      rw [hd]
      change f.map (turn j none (half j b (turn none j x))) = _
      rw [show turn j none (half j b (turn none j x)) =
        half none b (turn j none (turn none j x)) from turn_coordMap hj _ _, turn_inv hj]
    exact ⟨unturn l, unturn r, hmap false l hl, hmap true r hr, by
      rw [show (unturn l).cls a = l.cls a from l.cls_turn a hj.symm,
        show (unturn r).cls a = r.cls a from r.cls_turn a hj.symm,
        ← he, f.cls_turn a hj]⟩

private abbrev End (t : I) : Prop := t = 0 ∨ t = 1

private def lower (t : I) : I := clamp (1 - 2 * (t : ℝ))
private def middle (t : I) : I := clamp (4 * (t : ℝ) - 2)
private def upper (t : I) : I := clamp (4 * (t : ℝ) - 3)
private def bump (t : I) : I := max (lower t) (upper t)

private theorem continuous_lower : Continuous lower := continuous_clamp.comp (by fun_prop)
private theorem continuous_middle : Continuous middle := continuous_clamp.comp (by fun_prop)
private theorem continuous_upper : Continuous upper := continuous_clamp.comp (by fun_prop)

private theorem continuous_bump : Continuous bump := by
  exact continuous_lower.max continuous_upper

@[simp] private theorem middle_zero : middle 0 = 0 := clamp_eq_zero (by norm_num)
@[simp] private theorem middle_one : middle 1 = 1 := clamp_eq_one (by norm_num)
@[simp] private theorem bump_zero : bump 0 = 1 := by
  have hlo : lower 0 = 1 := clamp_eq_one (by norm_num)
  rw [bump, hlo, max_eq_left (show upper 0 ≤ (1 : I) from (upper 0).2.2)]

@[simp] private theorem bump_one : bump 1 = 1 := by
  have hhi : upper 1 = 1 := clamp_eq_one (by norm_num)
  rw [bump, hhi, max_eq_right (show lower 1 ≤ (1 : I) from (lower 1).2.2)]

private theorem middle_or_bump (t : I) : End (middle t) ∨ bump t = 0 := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · exact Or.inl (Or.inl (clamp_eq_zero (by linarith)))
  by_cases h' : 3 / 4 ≤ (t : ℝ)
  · exact Or.inl (Or.inr (clamp_eq_one (by linarith)))
  have hlo : lower t = 0 := clamp_eq_zero (by linarith)
  have hhi : upper t = 0 := clamp_eq_zero (by linarith)
  exact Or.inr (by simp [bump, hlo, hhi])

/-- A cube of one dimension higher whose codimension-two faces lie in the subspace. -/
private structure FilledCube (J : Type v) (P : SpacePair.{u}) where
  map : C((I^J) × I, P.space)
  corners : ∀ (x : I^J) (s : I),
    ((∃ i j : J, i ≠ j ∧ End (x i) ∧ End (x j)) ∨
      (x ∈ Cube.boundary J ∧ End s)) → map (x, s) ∈ P.subspace

private def FilledCube.cap {J : Type v} {P : SpacePair.{u}}
    (f : FilledCube J P) (s : I) (hs : End s) : Disk J P :=
  ⟨f.map.comp ⟨fun x ↦ (x, s), continuous_id.prodMk continuous_const⟩,
    fun x hx ↦ f.corners x s (Or.inr ⟨hx, hs⟩)⟩

private def FilledCube.side {J : Type v} [DecidableEq J] {P : SpacePair.{u}}
    (f : FilledCube J P) (i : J) (t : I) (ht : End t) : Disk J P where
  map := f.map.comp
    ⟨fun x ↦ (Function.update x i t, x i),
      ((continuous_update i).comp (continuous_id.prodMk continuous_const)).prodMk
        (continuous_apply i)⟩
  boundary := by
    rintro x ⟨j, hj⟩
    apply f.corners
    by_cases h : j = i
    · subst j
      exact Or.inr ⟨⟨i, by simpa using ht⟩, hj⟩
    · exact Or.inl ⟨j, i, h, by simpa [Function.update_of_ne h] using hj,
        by simpa using ht⟩

/-- In the square of the selected axis and the filling parameter, the new
lower edge traverses the old left, lower, and right edges in that order.
The two edges perpendicular to the selected axis map to corners. -/
private def foldMap {J : Type v} [DecidableEq J] (i : J) :
    C((I^J) × I, (I^J) × I) :=
  ⟨fun p ↦ (Function.update p.1 i (middle (p.1 i)), max p.2 (bump (p.1 i))), by
    have h : Continuous (fun p : (I^J) × I ↦ p.1 i) := (continuous_apply i).comp continuous_fst
    exact ((continuous_update i).comp (continuous_fst.prodMk (continuous_middle.comp h))).prodMk
      (continuous_snd.max (continuous_bump.comp h))⟩

private theorem fold_at_end {x : I} (h : End x) :
    middle x = x ∧ bump x = 1 := by
  rcases h with rfl | rfl <;> simp

private def FilledCube.fold {J : Type v} [DecidableEq J] {P : SpacePair.{u}}
    (f : FilledCube J P) (i : J) : FilledCube J P where
  map := f.map.comp (foldMap i)
  corners := by
    intro x s hx
    change f.map (Function.update x i (middle (x i)), max s (bump (x i))) ∈ P.subspace
    apply f.corners
    rcases hx with ⟨j, k, hjk, hj, hk⟩ | ⟨⟨j, hj⟩, hs⟩
    · have hp (k : J) (hk : End (x k)) :
          End (Function.update x i (middle (x i)) k) := by
        by_cases h : k = i
        · subst k
          simpa [(fold_at_end hk).1] using hk
        · rwa [Function.update_of_ne h]
      exact Or.inl ⟨j, k, hjk, hp j hj, hp k hk⟩
    · by_cases h : j = i
      · subst j
        exact Or.inr ⟨⟨i, by simpa [(fold_at_end hj).1] using hj⟩, by
          simp [End, (fold_at_end hj).2, max_eq_right (show s ≤ (1 : I) from s.2.2)]⟩
      have hj' : End (Function.update x i (middle (x i)) j) := by
        rwa [Function.update_of_ne h]
      rcases middle_or_bump (x i) with hi | hi
      · exact Or.inl ⟨j, i, h, hj', by simpa using hi⟩
      · exact Or.inr ⟨⟨j, hj'⟩, by simpa [hi, max_eq_left (show (0 : I) ≤ s from s.2.1)] using hs⟩

private theorem FilledCube.fold_side_trivial {J : Type v} [DecidableEq J] {P : SpacePair.{u}}
    (f : FilledCube J P) (i : J) (t : I) (ht : End t) (x : I^J) :
    ((f.fold i).side i t ht).map x ∈ P.subspace := by
  change f.map (Function.update (Function.update x i t) i
    (middle (Function.update x i t i)), max (x i) (bump (Function.update x i t i))) ∈ P.subspace
  rw [Function.update_self, (fold_at_end ht).1, (fold_at_end ht).2,
    Function.update_idem, max_eq_right (show x i ≤ (1 : I) from (x i).2.2)]
  exact f.corners _ _ (Or.inr ⟨⟨i, by simpa using ht⟩, Or.inr rfl⟩)

private theorem FilledCube.fold_cap_one {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : FilledCube (Axis n) P) (i : Axis n) :
    ((f.fold i).cap 1 (Or.inr rfl)).cls a = (f.cap 1 (Or.inr rfl)).cls a := by
  let m : C(I, I) := ⟨middle, continuous_middle⟩
  have he : (f.fold i).cap 1 (Or.inr rfl) =
      (f.cap 1 (Or.inr rfl)).reparametrize (coordMap i m)
        (coordMap_boundary i m (Or.inl middle_zero) (Or.inr middle_one)) := by
    apply Disk.ext_map
    intro x
    change f.map (Function.update x i (middle (x i)), max 1 (bump (x i))) = _
    rw [max_eq_left (show bump (x i) ≤ (1 : I) from (bump (x i)).2.2)]
    rfl
  rw [he, Disk.cls_coordMap a _ i m middle_zero middle_one]

private def foldedSideMap {J : Type v} [DecidableEq J] (i j : J) :
    C(I × (I^J), I^J) :=
  ⟨fun p ↦ Function.update (Function.update p.2 i (middle (p.2 i))) j
    (max (p.2 j) (mix p.1 0 (bump (p.2 i)))), by
    have hi : Continuous (fun p : I × (I^J) ↦ p.2 i) := (continuous_apply i).comp continuous_snd
    have hj : Continuous (fun p : I × (I^J) ↦ p.2 j) := (continuous_apply j).comp continuous_snd
    exact (continuous_update j).comp
      (((continuous_update i).comp (continuous_snd.prodMk (continuous_middle.comp hi))).prodMk
        (hj.max (mix_continuous continuous_fst continuous_const (continuous_bump.comp hi))))⟩

private theorem foldedSideMap_boundary {J : Type v} [DecidableEq J] {i j : J}
    (hij : i ≠ j) (t : I) {x : I^J} (hx : x ∈ Cube.boundary J) :
    foldedSideMap i j (t, x) ∈ Cube.boundary J := by
  obtain ⟨k, hk⟩ := hx
  by_cases hi : k = i
  · subst k
    exact ⟨i, by simpa [foldedSideMap, Function.update_of_ne hij, (fold_at_end hk).1] using hk⟩
  by_cases hj : k = j
  · subst k
    rcases middle_or_bump (x i) with h | h
    · exact ⟨i, by simpa [foldedSideMap, Function.update_of_ne hij] using h⟩
    · have hmax : max (x j) (mix t 0 (bump (x i))) = x j := by
        rw [h, mix_self, max_eq_left (show (0 : I) ≤ x j from (x j).2.1)]
      exact ⟨j, by simpa [foldedSideMap, hmax] using hk⟩
  · exact ⟨k, by simpa [foldedSideMap, Function.update_of_ne hi, Function.update_of_ne hj] using hk⟩

private theorem FilledCube.fold_side_apply {J : Type v} [DecidableEq J] {P : SpacePair.{u}}
    (f : FilledCube J P) {i j : J} (hij : i ≠ j)
    (s : I) (hs : End s) (x : I^J) :
    ((f.fold i).side j s hs).map x = (f.side j s hs).map (foldedSideMap i j (1, x)) := by
  change f.map (Function.update (Function.update x j s) i (middle (Function.update x j s i)),
    max (x j) (bump (Function.update x j s i))) =
    f.map (Function.update
      (Function.update (Function.update x i (middle (x i))) j (max (x j) (mix 1 0 (bump (x i))))) j s,
      Function.update (Function.update x i (middle (x i))) j (max (x j) (mix 1 0 (bump (x i)))) j)
  rw [Function.update_of_ne hij, mix_one, Function.update_self, Function.update_idem,
    Function.update_comm hij.symm]

private theorem FilledCube.fold_side_cls {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : FilledCube (Axis n) P) {i j : Axis n} (hij : i ≠ j) (s : I) (hs : End s) :
    ((f.fold i).side j s hs).cls a = (f.side j s hs).cls a := by
  let d := f.side j s hs
  let m : C(I, I) := ⟨middle, continuous_middle⟩
  let e := d.reparametrize (coordMap i m)
    (coordMap_boundary i m (Or.inl middle_zero) (Or.inr middle_one))
  have h : e.cls a = ((f.fold i).side j s hs).cls a := by
    apply e.cls_homotopy a (d.map.comp (foldedSideMap i j))
    · intro x
      change d.map (Function.update (Function.update x i (middle (x i))) j
        (max (x j) (mix 0 0 (bump (x i))))) = _
      rw [mix_zero, max_eq_left (show (0 : I) ≤ x j from (x j).2.1)]
      have hx : (Function.update x i (middle (x i))) j = x j := Function.update_of_ne hij.symm ..
      rw [← hx, Function.update_eq_self]
      rfl
    · exact fun x ↦ (f.fold_side_apply hij s hs x).symm
    · exact fun t x hx ↦ d.boundary _ (foldedSideMap_boundary hij t hx)
  exact h.symm.trans (d.cls_coordMap a i m middle_zero middle_one)

private theorem halfInterval_val (b : Bool) (x : I) :
    (halfInterval b x : ℝ) = ((x : ℝ) + if b then 1 else 0) / 2 := rfl

private theorem half_apply {J : Type v} [DecidableEq J] (i : J) (b : Bool) (x : I^J) :
    half i b x = Function.update x i (halfInterval b (x i)) := rfl

private theorem bend_left (x : I) :
    middle (halfInterval false x) = 0 ∧ bump (halfInterval false x) = unitInterval.symm x := by
  have hx := x.2
  have hlo : lower (halfInterval false x) = unitInterval.symm x := by
    unfold lower
    rw [halfInterval_val]
    rw [← clamp_coe (unitInterval.symm x)]
    congr 1
    change 1 - 2 * (((x : ℝ) + 0) / 2) = 1 - (x : ℝ)
    ring
  have hhi : upper (halfInterval false x) = 0 := by
    apply clamp_eq_zero
    rw [halfInterval_val]
    norm_num
    linarith [hx.2]
  refine ⟨?_, ?_⟩
  · apply clamp_eq_zero
    rw [halfInterval_val]
    norm_num
    linarith [hx.2]
  · rw [bump, hlo, hhi, max_eq_left (show (0 : I) ≤ unitInterval.symm x from (unitInterval.symm x).2.1)]

private theorem bend_middle (x : I) :
    let t := halfInterval true (halfInterval false x)
    middle t = x ∧ bump t = 0 := by
  have hx := x.2
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold middle
    rw [halfInterval_val, halfInterval_val]
    have h : 4 * ((((x : ℝ) + (if false = true then 1 else 0)) / 2 +
        (if true = true then 1 else 0)) / 2) - 2 = (x : ℝ) := by norm_num; ring
    rw [h, clamp_coe]
  · have hlo : lower (halfInterval true (halfInterval false x)) = 0 := by
      apply clamp_eq_zero
      rw [halfInterval_val, halfInterval_val]
      norm_num
      linarith [hx.1]
    have hhi : upper (halfInterval true (halfInterval false x)) = 0 := by
      apply clamp_eq_zero
      rw [halfInterval_val, halfInterval_val]
      norm_num
      linarith [hx.2]
    rw [bump, hlo, hhi, max_self]

private theorem bend_right (x : I) :
    let t := halfInterval true (halfInterval true x)
    middle t = 1 ∧ bump t = x := by
  have hx := x.2
  dsimp only
  refine ⟨?_, ?_⟩
  · apply clamp_eq_one
    rw [halfInterval_val, halfInterval_val]
    norm_num
    linarith [hx.1]
  · have hlo : lower (halfInterval true (halfInterval true x)) = 0 := by
      apply clamp_eq_zero
      rw [halfInterval_val, halfInterval_val]
      norm_num
      linarith [hx.1]
    have hhi : upper (halfInterval true (halfInterval true x)) = x := by
      unfold upper
      rw [halfInterval_val, halfInterval_val]
      have h : 4 * ((((x : ℝ) + (if true = true then 1 else 0)) / 2 +
          (if true = true then 1 else 0)) / 2) - 3 = (x : ℝ) := by norm_num; ring
      rw [h, clamp_coe]
    rw [bump, hlo, hhi, max_eq_right (show (0 : I) ≤ x from hx.1)]

private theorem bend_at_half {t : I} (h : (t : ℝ) = 1 / 2) :
    middle t = 0 ∧ bump t = 0 := by
  have hlo : lower t = 0 := clamp_eq_zero (by rw [h]; norm_num)
  have hhi : upper t = 0 := clamp_eq_zero (by rw [h]; norm_num)
  exact ⟨clamp_eq_zero (by rw [h]; norm_num), by rw [bump, hlo, hhi, max_self]⟩

private theorem bend_at_three_quarters {t : I} (h : (t : ℝ) = 3 / 4) :
    middle t = 1 ∧ bump t = 0 := by
  have hlo : lower t = 0 := clamp_eq_zero (by rw [h]; norm_num)
  have hhi : upper t = 0 := clamp_eq_zero (by rw [h]; norm_num)
  exact ⟨clamp_eq_one (by rw [h]; norm_num), by rw [bump, hlo, hhi, max_self]⟩

private theorem FilledCube.fold_cap_zero_apply {n : ℕ} {P : SpacePair.{u}}
    (f : FilledCube (Axis n) P) (i : Axis n) (x : I^(Axis n)) :
    ((f.fold i).cap 0 (Or.inl rfl)).map x =
      f.map (Function.update x i (middle (x i)), bump (x i)) := by
  change f.map (Function.update x i (middle (x i)), max 0 (bump (x i))) = _
  rw [max_eq_right (show (0 : I) ≤ bump (x i) from (bump (x i)).2.1)]

private theorem FilledCube.fold_cap_zero {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : FilledCube (Axis n) P) (i : Axis n) :
    ((f.fold i).cap 0 (Or.inl rfl)).cls a =
      ((f.side i 1 (Or.inr rfl)).cls a * (f.cap 0 (Or.inl rfl)).cls a) *
        ((f.side i 0 (Or.inl rfl)).cls a)⁻¹ := by
  let g := (f.fold i).cap 0 (Or.inl rfl)
  have seam₁ (x : I^(Axis n)) (hx : (x i : ℝ) = 1 / 2) :
      g.map x ∈ P.subspace := by
    rw [show g.map x = _ from f.fold_cap_zero_apply i x,
      (bend_at_half hx).1, (bend_at_half hx).2]
    exact f.corners _ _ (Or.inr ⟨⟨i, Or.inl (Function.update_self i 0 x)⟩, Or.inl rfl⟩)
  obtain ⟨l, r, hl, hr, hclass⟩ := g.cls_cut a i seam₁
  have seam₂ (x : I^(Axis n)) (hx : (x i : ℝ) = 1 / 2) : r.map x ∈ P.subspace := by
    have ht : (halfInterval true (x i) : ℝ) = 3 / 4 := by
      rw [halfInterval_val, hx]
      norm_num
    rw [hr]
    change g.map (half i true x) ∈ P.subspace
    rw [show g.map (half i true x) = _ from f.fold_cap_zero_apply i _,
      half_apply, Function.update_self, (bend_at_three_quarters ht).1,
      (bend_at_three_quarters ht).2, Function.update_idem]
    exact f.corners _ _ (Or.inr ⟨⟨i, Or.inr (Function.update_self i 1 x)⟩, Or.inl rfl⟩)
  obtain ⟨m, r', hm, hr', hclass'⟩ := r.cls_cut a i seam₂
  have el : l = (f.side i 0 (Or.inl rfl)).reparametrize (reflection i) (reflection_boundary i) := by
    apply Disk.ext_map
    intro x
    rw [hl]
    change g.map (half i false x) = _
    rw [show g.map (half i false x) = _ from f.fold_cap_zero_apply i _,
      half_apply, Function.update_self, (bend_left (x i)).1, (bend_left (x i)).2,
      Function.update_idem]
    change _ = f.map (Function.update (Function.update x i (unitInterval.symm (x i))) i 0,
      Function.update x i (unitInterval.symm (x i)) i)
    rw [Function.update_idem, Function.update_self]
  have em : m = f.cap 0 (Or.inl rfl) := by
    apply Disk.ext_map
    intro x
    rw [hm, hr]
    change g.map (half i true (half i false x)) = f.map (x, 0)
    rw [show g.map (half i true (half i false x)) = _ from f.fold_cap_zero_apply i _,
      half_apply, half_apply, Function.update_self, Function.update_idem, Function.update_self,
      (bend_middle (x i)).1, (bend_middle (x i)).2, Function.update_idem, Function.update_eq_self]
  have er : r' = f.side i 1 (Or.inr rfl) := by
    apply Disk.ext_map
    intro x
    rw [hr', hr]
    change g.map (half i true (half i true x)) = f.map (Function.update x i 1, x i)
    rw [show g.map (half i true (half i true x)) = _ from f.fold_cap_zero_apply i _,
      half_apply, half_apply, Function.update_self, Function.update_idem, Function.update_self,
      (bend_right (x i)).1, (bend_right (x i)).2, Function.update_idem]
  change g.cls a = _
  rw [hclass, hclass', el, em, er, Disk.cls_reflect]

private abbrev relativeCommGroup (n : ℕ) {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub) :
    CommGroup (RelativePi n a) :=
  { (inferInstance : Group (RelativePi n a)) with
    mul_comm := RelativeDiskHomotopy.relativePi_mul_comm n a }

private def FilledCube.total {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : FilledCube (Axis n) P) : RelativePi n a := by
  letI := relativeCommGroup n a
  exact (f.cap 0 (Or.inl rfl)).cls a * ((f.cap 1 (Or.inr rfl)).cls a)⁻¹ *
    ∏ i : Axis n, (f.side i 1 (Or.inr rfl)).cls a * ((f.side i 0 (Or.inl rfl)).cls a)⁻¹

private theorem FilledCube.fold_total {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : FilledCube (Axis n) P) (i : Axis n) :
    (f.fold i).total a = f.total a := by
  let := relativeCommGroup n a
  unfold FilledCube.total
  rw [f.fold_cap_zero a i, f.fold_cap_one a i]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Disk.cls_trivial a _ (f.fold_side_trivial i 0 (Or.inl rfl)),
    Disk.cls_trivial a _ (f.fold_side_trivial i 1 (Or.inr rfl)), inv_one, one_mul]
  have hprod :
      (∏ j ∈ (Finset.univ.erase i), ((f.fold i).side j 1 (Or.inr rfl)).cls a *
        (((f.fold i).side j 0 (Or.inl rfl)).cls a)⁻¹) =
      ∏ j ∈ (Finset.univ.erase i), (f.side j 1 (Or.inr rfl)).cls a *
        ((f.side j 0 (Or.inl rfl)).cls a)⁻¹ := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [f.fold_side_cls a (Finset.ne_of_mem_erase hj).symm,
      f.fold_side_cls a (Finset.ne_of_mem_erase hj).symm]
  rw [hprod]
  ac_rfl

private theorem FilledCube.kill_sides {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : FilledCube (Axis n) P) (s : Finset (Axis n)) :
    ∃ g : FilledCube (Axis n) P, g.total a = f.total a ∧
      ∀ i ∈ s, ∀ t (ht : End t) x, (g.side i t ht).map x ∈ P.subspace := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f, rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, h, hg⟩ := ih
    refine ⟨g.fold i, (g.fold_total a i).trans h, ?_⟩
    intro j hj t ht x
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact g.fold_side_trivial _ t ht x
    · have hne : i ≠ j := fun e ↦ hi (e.symm ▸ hj')
      rw [g.fold_side_apply hne]
      exact hg j hj' t ht _

private theorem FilledCube.total_one {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : FilledCube (Axis n) P) : f.total a = 1 := by
  let := relativeCommGroup n a
  obtain ⟨g, h, hg⟩ := f.kill_sides a Finset.univ
  rw [← h]
  have hc : (g.cap 0 (Or.inl rfl)).cls a = (g.cap 1 (Or.inr rfl)).cls a := by
    apply Disk.cls_homotopy a (g.map.comp ⟨Prod.swap, continuous_swap⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rintro s x ⟨i, hi⟩
    have hx : Function.update x i s i = s := Function.update_self i s x
    have hv := hg i (Finset.mem_univ i) (x i) hi (Function.update x i s)
    change g.map (Function.update (Function.update x i s) i (x i), Function.update x i s i) ∈ _ at hv
    rwa [Function.update_idem, Function.update_eq_self, hx] at hv
  unfold FilledCube.total
  rw [hc, mul_inv_cancel, one_mul]
  apply Finset.prod_eq_one
  intro i hi
  simp only [Disk.cls_trivial a _ (hg i hi _ _), inv_one, mul_one]

private def reindex {J K : Type*} (e : J → K) : C(I^K, I^J) :=
  ⟨fun x ↦ x ∘ e, continuous_pi (fun i ↦ continuous_apply (e i))⟩

private theorem reindex_boundary {J K : Type*} (e : J ≃ K) :
    MapsTo (reindex e) (Cube.boundary K) (Cube.boundary J) := by
  rintro x ⟨j, hj⟩
  exact ⟨e.symm j, by simpa [reindex] using hj⟩

private theorem Disk.cls_swap {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : Disk (Axis n) P) {i j : Axis n} (hij : i ≠ j) :
    (f.reparametrize (reindex (Equiv.swap i j)) (reindex_boundary (Equiv.swap i j))).cls a =
      (f.cls a)⁻¹ := by
  let g := f.reparametrize (reflection i) (reflection_boundary i)
  have h : g.reparametrize (turn i j) (turnAt_boundary hij 1) =
      f.reparametrize (reindex (Equiv.swap i j)) (reindex_boundary (Equiv.swap i j)) := by
    apply Disk.ext_map
    intro x
    change f.map (reflection i (turn i j x)) = f.map (x ∘ Equiv.swap i j)
    congr 1
    rw [show reflection i (turn i j x) =
      Function.update (turn i j x) i (unitInterval.symm (turn i j x i)) from rfl, turn_apply]
    funext k
    by_cases hi : k = i
    · subst k
      simp [Function.update_of_ne hij]
    by_cases hj : k = j
    · subst k
      simp [Function.update_of_ne hij.symm]
    simp [Function.update_of_ne hi, Function.update_of_ne hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [← h, g.cls_turn a hij]
  exact f.cls_reflect a i

private theorem Disk.cls_perm {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (f : Disk (Axis n) P) (e : Equiv.Perm (Axis n)) :
    (f.reparametrize (reindex e) (reindex_boundary e)).cls a =
      (f.cls a) ^ ((Equiv.Perm.sign e : ℤˣ) : ℤ) := by
  induction e using Equiv.Perm.swap_induction_on generalizing f with
  | one =>
    have h : f.reparametrize (reindex (1 : Equiv.Perm (Axis n))) (reindex_boundary 1) = f :=
      Disk.ext_map (fun _ ↦ rfl)
    rw [h]
    simp
  | swap_mul e i j hij ih =>
    let g := f.reparametrize (reindex e) (reindex_boundary e)
    have h :
        f.reparametrize (reindex (Equiv.swap i j * e)) (reindex_boundary _) =
          g.reparametrize (reindex (Equiv.swap i j)) (reindex_boundary _) :=
      Disk.ext_map (fun _ ↦ rfl)
    rw [h, g.cls_swap a hij, show g.cls a = _ from ih f, map_mul,
      Equiv.Perm.sign_swap hij, Units.val_mul, Units.val_neg, Units.val_one,
      neg_mul, one_mul, zpow_neg]

open P202.Cellular P202Specs.SingularChains
open Convexity

private def prepend {d : ℕ} (t : I) (x : StandardSimplex d) : StandardSimplex (d + 1) where
  weights := Finsupp.equivFunOnFinite.symm
    (Fin.cons (t : ℝ) (fun i ↦ (1 - (t : ℝ)) * x.weights i))
  nonneg := by
    intro i
    induction i using Fin.cases with
    | zero => simpa using t.2.1
    | succ i => simpa using mul_nonneg (sub_nonneg.mpr t.2.2) (x.nonneg i)
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change (∑ i, Fin.cons (t : ℝ) (fun j ↦ (1 - (t : ℝ)) * x.weights j) i) = 1
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, ← Finset.mul_sum, x.total_of_fintype]
    ring

@[simp] private theorem prepend_zero_weight {d : ℕ} (t : I) (x : StandardSimplex d) :
    (prepend t x).weights 0 = (t : ℝ) := by simp [prepend]

@[simp] private theorem prepend_succ_weight {d : ℕ} (t : I) (x : StandardSimplex d)
    (i : Fin (d + 1)) : (prepend t x).weights i.succ = (1 - (t : ℝ)) * x.weights i := by
  simp [prepend]

private theorem simplex_continuous_of_weights {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    {f : Y → StandardSimplex d} (h : ∀ i, Continuous (fun y ↦ (f y).weights i)) :
    Continuous f := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d + 1))).continuous_iff]
  exact continuous_pi h

private theorem continuous_weight {d : ℕ} (i : Fin (d + 1)) :
    Continuous (fun x : StandardSimplex d ↦ x.weights i) := by
  exact (continuous_apply i).comp
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d + 1))).continuous

private def prependMap (d : ℕ) : C(I × StandardSimplex d, StandardSimplex (d + 1)) :=
  ⟨fun p ↦ prepend p.1 p.2, by
    apply simplex_continuous_of_weights
    intro i
    induction i using Fin.cases with
    | zero =>
      simp only [prepend_zero_weight]
      fun_prop
    | succ i =>
      simp only [prepend_succ_weight]
      have h : Continuous (fun p : I × StandardSimplex d ↦ p.2.weights i) :=
        (continuous_weight i).comp' continuous_snd
      fun_prop⟩

/-- The iterated cone parametrization places the new cone vertex first in the
barycentric order. A zero cubical coordinate deletes its vertex. -/
private def stick : (d : ℕ) → C(I^(Fin d), StandardSimplex d)
  | 0 => ContinuousMap.const _ (StdSimplex.single 0)
  | d + 1 => (prependMap d).comp
      ⟨fun x ↦ (x 0, stick d (x ∘ Fin.succ)),
        (continuous_apply 0).prodMk ((stick d).continuous.comp (reindex Fin.succ).continuous)⟩

private theorem stick_succ (d : ℕ) (x : I^(Fin (d + 1))) :
    stick (d + 1) x = prepend (x 0) (stick d (x ∘ Fin.succ)) := rfl

private theorem face_weight_missing {d : ℕ} (i : Fin (d + 2)) (x : StandardSimplex d) :
    (faceInclusion i x).weights i = 0 := by
  rw [P202.SingularChains.faceInclusion_weights]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

private theorem face_weight {d : ℕ} (i : Fin (d + 2)) (x : StandardSimplex d) (j : Fin (d + 1)) :
    (faceInclusion i x).weights (i.succAbove j) = x.weights j := by
  rw [P202.SingularChains.faceInclusion_weights, Finsupp.mapDomain_apply_of_injective
    Fin.succAbove_right_injective]

private theorem prepend_eq_face_zero {d : ℕ} (x : StandardSimplex d) :
    prepend 0 x = faceInclusion 0 x := by
  ext i
  induction i using Fin.cases with
  | zero => rw [prepend_zero_weight, face_weight_missing]; rfl
  | succ i =>
    rw [prepend_succ_weight, ← Fin.zero_succAbove i, face_weight]
    norm_num

private theorem prepend_face {d : ℕ} (i : Fin (d + 2)) (t : I) (x : StandardSimplex d) :
    prepend t (faceInclusion i x) = faceInclusion i.succ (prepend t x) := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i.succ k with rfl | ⟨j, rfl⟩
  · rw [prepend_succ_weight, face_weight_missing, mul_zero, face_weight_missing]
  · rw [face_weight]
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp [face_weight]

private theorem stick_face_zero (d : ℕ) (i : Fin (d + 1))
    (x : I^(Fin (d + 1))) (h : x i = 0) :
    stick (d + 1) x = faceInclusion (Fin.castSucc i) (stick d (x ∘ i.succAbove)) := by
  induction d with
  | zero =>
    have hi : i = 0 := Fin.eq_of_val_eq (by have := i.isLt; omega)
    subst i
    rw [stick_succ, h, prepend_eq_face_zero]
    rfl
  | succ d ih =>
    induction i using Fin.cases with
    | zero =>
      rw [stick_succ, h, prepend_eq_face_zero]
      rfl
    | succ i =>
      rw [stick_succ, ih i (x ∘ Fin.succ) h, prepend_face, stick_succ]
      congr 2
      apply congrArg (stick d)
      funext k
      simp

private theorem prepend_eq_vertex {d : ℕ} (x : StandardSimplex d) :
    prepend 1 x = StdSimplex.single 0 := by
  ext i
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp

private theorem stick_face_last_one (d : ℕ) (x : I^(Fin (d + 1)))
    (h : x (Fin.last d) = 1) :
    stick (d + 1) x = faceInclusion (Fin.last (d + 1)) (stick d (x ∘ Fin.castSucc)) := by
  induction d with
  | zero =>
    change x 0 = 1 at h
    rw [stick_succ, h, prepend_eq_vertex]
    symm
    exact P202.SingularChains.faceInclusion_vertex _ (0 : Fin 1)
  | succ d ih =>
    rw [stick_succ, ih (x ∘ Fin.succ) (by simpa using h), prepend_face, stick_succ]
    rfl

private theorem stick_weight_zero_of_one (d : ℕ) (i : Fin d) (j : Fin (d + 1))
    (hij : i.val < j.val) (x : I^(Fin d)) (h : x i = 1) : (stick d x).weights j = 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [stick_succ]
    induction j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      rw [prepend_succ_weight]
      induction i using Fin.cases with
      | zero => simp [h]
      | succ i =>
        rw [ih i j (by simpa using hij) (x ∘ Fin.succ) h, mul_zero]

private theorem stick_weight_zero_of_zero (d : ℕ) (i : Fin d) (x : I^(Fin d)) (h : x i = 0) :
    (stick d x).weights i.castSucc = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d => rw [stick_face_zero d i x h, face_weight_missing]

private theorem stick_boundary {d : ℕ} {x : I^(Fin d)} (hx : x ∈ Cube.boundary (Fin d)) :
    stick d x ∉ standardSimplexInterior d := by
  rintro hp
  obtain ⟨i, hi | hi⟩ := hx
  · have h := hp i.castSucc
    rw [stick_weight_zero_of_zero d i x hi] at h
    exact (lt_irrefl _) h
  · have h := hp i.succ
    rw [stick_weight_zero_of_one d i i.succ (by simp) x hi] at h
    exact (lt_irrefl _) h

private theorem stick_corners {d : ℕ} {x : I^(Fin d)} {i j : Fin d}
    (hij : i ≠ j) (hi : End (x i)) (hj : End (x j)) :
    RelativeSimplexBoundarySpec.InCodimTwoSkeleton (stick d x) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rcases hi with h₀ | h₁
    · rcases hj with h₂ | h₃
      · exact ⟨i.castSucc, j.castSucc, fun he ↦ hij (Fin.castSucc_inj.mp he),
          stick_weight_zero_of_zero d i x h₀, stick_weight_zero_of_zero d j x h₂⟩
      · exact ⟨i.castSucc, j.succ, by intro he; have hv := congrArg Fin.val he; simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega,
          stick_weight_zero_of_zero d i x h₀,
          stick_weight_zero_of_one d j j.succ (by simp) x h₃⟩
    · exact ⟨j.castSucc, j.succ, by intro he; have := congrArg Fin.val he; simp at this,
        stick_weight_zero_of_one d i j.castSucc h x h₁,
        stick_weight_zero_of_one d i j.succ (by simp; omega) x h₁⟩
  · rcases hj with h₀ | h₁
    · rcases hi with h₂ | h₃
      · exact ⟨j.castSucc, i.castSucc, fun he ↦ hij (Fin.castSucc_inj.mp he).symm,
          stick_weight_zero_of_zero d j x h₀, stick_weight_zero_of_zero d i x h₂⟩
      · exact ⟨j.castSucc, i.succ, by intro he; have hv := congrArg Fin.val he; simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega,
          stick_weight_zero_of_zero d j x h₀,
          stick_weight_zero_of_one d i i.succ (by simp) x h₃⟩
    · exact ⟨i.castSucc, i.succ, by intro he; have := congrArg Fin.val he; simp at this,
        stick_weight_zero_of_one d j i.castSucc h x h₁,
        stick_weight_zero_of_one d j i.succ (by simp; omega) x h₁⟩

private abbrev Coordinates (d : ℕ) := Fin d → ℝ
private abbrev Box (d : ℕ) := {x : Coordinates d // ‖x‖ ≤ 1}
private abbrev Pyramid (d : ℕ) :=
  {p : Coordinates d × I // ‖p.1‖ + (p.2 : ℝ) ≤ 1}

private def centeredCube (d : ℕ) : (I^(Fin d)) ≃ₜ Box d where
  toFun x := ⟨fun i ↦ 2 * (x i : ℝ) - 1, by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(x i).2.1], by linarith [(x i).2.2]⟩⟩
  invFun x := fun i ↦ ⟨(x.val i + 1) / 2, by
    have hi := (pi_norm_le_iff_of_nonneg zero_le_one).1 x.2 i
    rw [Real.norm_eq_abs, abs_le] at hi
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩⟩
  left_inv x := by
    funext i
    apply Subtype.ext
    change (2 * (x i : ℝ) - 1 + 1) / 2 = (x i : ℝ)
    ring
  right_inv x := by
    apply Subtype.ext
    funext i
    change 2 * ((x.val i + 1) / 2) - 1 = x.val i
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    have hi : Continuous (fun x : Box d ↦ x.val i) :=
      (continuous_apply i).comp' continuous_subtype_val
    exact (hi.add continuous_const).div_const _

private theorem centeredCube_boundary {d : ℕ} (x : I^(Fin d)) :
    x ∈ Cube.boundary (Fin d) ↔ ‖(centeredCube d x).val‖ = 1 := by
  have hx : ‖(centeredCube d x).val‖ ≤ 1 := (centeredCube d x).2
  have he : ‖(centeredCube d x).val‖ = 1 ↔ ¬ ‖(centeredCube d x).val‖ < 1 :=
    ⟨fun h ↦ by rw [h]; exact lt_irrefl _, fun h ↦ le_antisymm hx (le_of_not_gt h)⟩
  rw [he, pi_norm_lt_iff zero_lt_one]
  push Not
  constructor
  · rintro ⟨i, h | h⟩ <;> refine ⟨i, ?_⟩ <;>
      change 1 ≤ ‖(2 * (x i : ℝ) - 1 : ℝ)‖ <;> rw [h] <;> norm_num
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change 1 ≤ ‖(2 * (x i : ℝ) - 1 : ℝ)‖ at hi
    rw [Real.norm_eq_abs, le_abs] at hi
    rcases hi with hi | hi
    · exact Or.inr (Subtype.ext (by change (x i : ℝ) = 1; linarith [(x i).2.2]))
    · exact Or.inl (Subtype.ext (by change (x i : ℝ) = 0; linarith [(x i).2.1]))

private instance boxCompact (d : ℕ) : CompactSpace (Box d) :=
  (centeredCube d).compactSpace

private abbrev Rim {d : ℕ} (p : Pyramid d) : Prop :=
  p.val.2 = 0 ∨ ‖p.val.1‖ + (p.val.2 : ℝ) = 1

private def coneProjection {d : ℕ} (p : Box d × I) : Pyramid d :=
  ⟨((1 - (p.2 : ℝ)) • p.1.val, p.2), by
    change ‖(1 - (p.2 : ℝ)) • p.1.val‖ + (p.2 : ℝ) ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.2.2.2)]
    have h := mul_le_mul_of_nonneg_left p.1.2 (sub_nonneg.mpr p.2.2.2)
    linarith⟩

private theorem coneProjection_continuous {d : ℕ} :
    Continuous (coneProjection (d := d)) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem coneProjection_surjective {d : ℕ} :
    Function.Surjective (coneProjection (d := d)) := by
  intro p
  let t : I := p.val.2
  let y : Coordinates d := p.val.1
  have hy : ‖y‖ + (t : ℝ) ≤ 1 := p.2
  by_cases ht : t = 1
  · have h : y = 0 := norm_le_zero_iff.mp (by simpa [ht] using hy)
    refine ⟨(⟨0, by simp⟩, 1), Subtype.ext (Prod.ext ?_ ht.symm)⟩
    change (1 - (1 : ℝ)) • (0 : Coordinates d) = y
    simp [h]
  · have hs : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 (fun he ↦ ht (Subtype.ext he)))
    let x : Box d := ⟨(1 - (t : ℝ))⁻¹ • y, by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
      linarith⟩
    refine ⟨(x, t), Subtype.ext (Prod.ext ?_ rfl)⟩
    change (1 - (t : ℝ)) • ((1 - (t : ℝ))⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- The diagonal cut of the radius-height square maps it onto the radius-height triangle. -/
private def pyramidScale (r t : ℝ) : ℝ := 1 - min r t / (2 * r)

private theorem pyramidScale_bounds {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 / 2 ≤ pyramidScale r t ∧ pyramidScale r t ≤ 1 := by
  have h : 0 ≤ min r t := le_min hr ht
  by_cases h₀ : r = 0
  · simp [pyramidScale, h₀]; norm_num
  · have hpos : 0 < 2 * r := by positivity
    have hle : min r t / (2 * r) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos]
      calc
        _ ≤ r := min_le_left _ _
        _ = _ := by ring
    exact ⟨by unfold pyramidScale; linarith, sub_le_self _ (div_nonneg h hpos.le)⟩

private theorem pyramidScale_mul {r t : ℝ} (_hr : 0 ≤ r) (ht : 0 ≤ t) :
    pyramidScale r t * r = r - min r t / 2 := by
  by_cases h₀ : r = 0
  · simp [h₀, min_eq_left ht]
  · unfold pyramidScale
    field_simp

private def prismToPyramid {d : ℕ} (p : Box d × I) : Pyramid d :=
  let r := ‖p.1.val‖
  let t : ℝ := p.2
  let m := min r t / 2
  ⟨(pyramidScale r t • p.1.val,
    ⟨t - m, by
      have h₀ := min_le_right r t
      have ht₀ : 0 ≤ t := p.2.2.1
      have ht₁ : t ≤ 1 := p.2.2.2
      have h₁ : 0 ≤ min r t := le_min (norm_nonneg p.1.val) ht₀
      dsimp only [m]
      exact ⟨by linarith, by linarith⟩⟩), by
    change ‖pyramidScale r t • p.1.val‖ + (t - m) ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (le_trans (by norm_num) (pyramidScale_bounds (norm_nonneg p.1.val) p.2.2.1).1),
      pyramidScale_mul (norm_nonneg p.1.val) p.2.2.1]
    dsimp [m]
    rw [show r - min r t / 2 + (t - min r t / 2) = max r t by
      have h := min_add_max r t
      linarith]
    exact max_le p.1.2 p.2.2.2⟩

private theorem prismToPyramid_height {d : ℕ} (p : Box d × I) :
    ((prismToPyramid p).val.2 : ℝ) = (p.2 : ℝ) - min ‖p.1.val‖ (p.2 : ℝ) / 2 := rfl

private theorem prismToPyramid_radius {d : ℕ} (p : Box d × I) :
    ‖(prismToPyramid p).val.1‖ = ‖p.1.val‖ - min ‖p.1.val‖ (p.2 : ℝ) / 2 := by
  change ‖pyramidScale ‖p.1.val‖ (p.2 : ℝ) • p.1.val‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (le_trans (by norm_num) (pyramidScale_bounds (norm_nonneg p.1.val) p.2.2.1).1)]
  exact pyramidScale_mul (norm_nonneg p.1.val) p.2.2.1

private theorem prismToPyramid_continuous {d : ℕ} :
    Continuous (prismToPyramid (d := d)) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · change Continuous (fun p : Box d × I ↦ pyramidScale ‖p.1.val‖ (p.2 : ℝ) • p.1.val)
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.1.val = 0
    · have hlim : Filter.Tendsto (fun q : Box d × I ↦ ‖q.1.val‖) (𝓝 p) (𝓝 0) := by
        have hcont : Continuous (fun q : Box d × I ↦ ‖q.1.val‖) := by fun_prop
        simpa [ContinuousAt, hp] using hcont.continuousAt (x := p)
      have hbound (q : Box d × I) :
          ‖pyramidScale ‖q.1.val‖ (q.2 : ℝ) • q.1.val‖ ≤ ‖q.1.val‖ := by
        obtain ⟨h₀, h₁⟩ := pyramidScale_bounds (norm_nonneg q.1.val) q.2.2.1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_of_le_one_left (norm_nonneg _) h₁
      simpa [ContinuousAt, hp] using squeeze_zero_norm hbound hlim
    · unfold pyramidScale
      have hn : (2 : ℝ) * ‖p.1.val‖ ≠ 0 := by positivity
      fun_prop
  · apply Continuous.subtype_mk
    change Continuous (fun p : Box d × I ↦ (p.2 : ℝ) - min ‖p.1.val‖ (p.2 : ℝ) / 2)
    fun_prop

private theorem prismToPyramid_recover {d : ℕ} (p : Box d × I) :
    let q := prismToPyramid p
    let m := min ‖q.val.1‖ (q.val.2 : ℝ)
    ‖p.1.val‖ = ‖q.val.1‖ + m ∧ (p.2 : ℝ) = (q.val.2 : ℝ) + m := by
  dsimp only
  rw [prismToPyramid_radius, prismToPyramid_height]
  rw [min_sub_sub_right]
  constructor <;> ring

private theorem prismToPyramid_injective {d : ℕ} :
    Function.Injective (prismToPyramid (d := d)) := by
  intro p q h
  obtain ⟨hp, hp'⟩ := prismToPyramid_recover p
  obtain ⟨hq, hq'⟩ := prismToPyramid_recover q
  simp only [h] at hp hp'
  have ht := hp'.trans hq'.symm
  have hr := hp.trans hq.symm
  apply Prod.ext
  · apply Subtype.ext
    have hy := congrArg (fun z : Pyramid d ↦ z.val.1) h
    change pyramidScale ‖p.1.val‖ (p.2 : ℝ) • p.1.val =
      pyramidScale ‖q.1.val‖ (q.2 : ℝ) • q.1.val at hy
    rw [hr, ht] at hy
    exact smul_right_injective _ (by
      have := (pyramidScale_bounds (norm_nonneg q.1.val) q.2.2.1).1
      linarith : pyramidScale ‖q.1.val‖ (q.2 : ℝ) ≠ 0) hy
  · exact Subtype.ext ht

private theorem prismToPyramid_surjective {d : ℕ} :
    Function.Surjective (prismToPyramid (d := d)) := by
  intro p
  let y : Coordinates d := p.val.1
  let R : ℝ := ‖y‖
  let T : ℝ := p.val.2
  let M := min R T
  let r := R + M
  let t := T + M
  have hRT : R + T ≤ 1 := p.2
  have hR : 0 ≤ R := norm_nonneg _
  have hT : 0 ≤ T := p.val.2.2.1
  have hM : 0 ≤ M := le_min hR hT
  have hr₀ : 0 ≤ r := add_nonneg hR hM
  have ht₀ : 0 ≤ t := add_nonneg hT hM
  have hr₁ : r ≤ 1 := by dsimp [r, M]; linarith [min_le_right R T]
  have ht₁ : t ≤ 1 := by dsimp [t, M]; linarith [min_le_left R T]
  have key : min r t / 2 = M := by
    dsimp only [r, t]
    rw [min_add_add_right]
    change (M + M) / 2 = M
    ring
  let x : Coordinates d := (r / R) • y
  have hx : ‖x‖ = r := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr₀ hR)]
    change r / R * R = r
    by_cases h : R = 0
    · simp [r, M, h, min_eq_left hT]
    · exact div_mul_cancel₀ _ h
  refine ⟨(⟨x, hx.symm ▸ hr₁⟩, ⟨t, ht₀, ht₁⟩), Subtype.ext (Prod.ext ?_ ?_)⟩
  · change pyramidScale ‖x‖ t • x = y
    rw [hx]
    have hh : pyramidScale r t * r = R := by
      rw [pyramidScale_mul hr₀ ht₀, key]
      dsimp [r]
      ring
    by_cases h : R = 0
    · have hy : y = 0 := norm_eq_zero.mp h
      simp [x, hy]
    · dsimp only [x]
      rw [smul_smul, ← mul_div_assoc, hh, div_self h, one_smul]
  · apply Subtype.ext
    change t - min ‖x‖ t / 2 = T
    rw [hx, key]
    dsimp [t]
    ring

private def prismPyramid (d : ℕ) : Box d × I ≃ₜ Pyramid d :=
  prismToPyramid_continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨prismToPyramid_injective, prismToPyramid_surjective⟩)

private theorem prismPyramid_boundary {d : ℕ} (p : Box d × I) :
    Rim (prismPyramid d p) ↔ p.2 = 0 ∨ p.2 = 1 ∨ ‖p.1.val‖ = 1 := by
  change ((prismToPyramid p).val.2 = 0 ∨
    ‖(prismToPyramid p).val.1‖ + ((prismToPyramid p).val.2 : ℝ) = 1) ↔ _
  have h₀ : (prismToPyramid p).val.2 = 0 ↔ p.2 = 0 := by
    simp only [Subtype.ext_iff]
    change ((prismToPyramid p).val.2 : ℝ) = 0 ↔ (p.2 : ℝ) = 0
    rw [prismToPyramid_height]
    constructor
    · intro hh
      have := min_le_right ‖p.1.val‖ (p.2 : ℝ)
      linarith [p.2.2.1]
    · intro hh
      rw [hh, min_eq_right (norm_nonneg _)]
      norm_num
  have h₁ : ‖(prismToPyramid p).val.1‖ + ((prismToPyramid p).val.2 : ℝ) =
      max ‖p.1.val‖ (p.2 : ℝ) := by
    rw [prismToPyramid_radius, prismToPyramid_height]
    linarith [min_add_max ‖p.1.val‖ (p.2 : ℝ)]
  rw [h₀, h₁]
  have ht (h : (p.2 : ℝ) = 1) : p.2 = 1 := Subtype.ext h
  rcases le_total ‖p.1.val‖ (p.2 : ℝ) with h | h
  · rw [max_eq_right h]
    exact or_congr Iff.rfl ⟨fun hh ↦ Or.inl (ht hh), by
      rintro (hh | hh)
      · exact congrArg Subtype.val hh
      · exact le_antisymm p.2.2.2 (hh ▸ h)⟩
  · rw [max_eq_left h]
    exact or_congr Iff.rfl ⟨Or.inr, by
      rintro (hh | hh)
      · exact le_antisymm p.1.2 (by simpa [hh] using h)
      · exact hh⟩

private theorem prepend_surjective (d : ℕ) : Function.Surjective (prependMap d) := by
  intro z
  let t : I := ⟨z.weights 0, z.nonneg 0, by
    have h := Finset.single_le_sum (f := fun i : Fin (d + 2) ↦ z.weights i)
      (fun i _ ↦ z.nonneg i) (Finset.mem_univ 0)
    rwa [z.total_of_fintype] at h⟩
  have htotal := z.total_of_fintype
  rw [Fin.sum_univ_succ] at htotal
  by_cases ht : t = 1
  · have hz : (∑ i : Fin (d + 1), z.weights i.succ) = 0 := by
      have h : z.weights 0 = 1 := congrArg Subtype.val ht
      linarith
    have hh (i : Fin (d + 1)) : z.weights i.succ = 0 := by
      apply le_antisymm _ (z.nonneg _)
      have h := Finset.single_le_sum (f := fun i : Fin (d + 1) ↦ z.weights i.succ)
        (fun j _ ↦ z.nonneg j.succ) (Finset.mem_univ i)
      rwa [hz] at h
    refine ⟨(t, StdSimplex.single 0), ?_⟩
    change prepend t _ = z
    ext i
    induction i using Fin.cases with
    | zero => simp [t]
    | succ i => simp [ht, hh]
  · have hpos : 0 < 1 - (t : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne t.2.2 (fun h ↦ ht (Subtype.ext h)))
    let x : StandardSimplex d :=
      ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ z.weights i.succ / (1 - (t : ℝ))),
        fun i ↦ div_nonneg (z.nonneg _) hpos.le, by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          change (∑ i : Fin (d + 1), z.weights i.succ / (1 - (t : ℝ))) = 1
          rw [← Finset.sum_div, div_eq_iff hpos.ne']
          change _ = 1 * (1 - z.weights 0)
          linarith⟩
    refine ⟨(t, x), ?_⟩
    change prepend t x = z
    ext i
    induction i using Fin.cases with
    | zero => simp [t]
    | succ i =>
      rw [prepend_succ_weight]
      change (1 - (t : ℝ)) * (z.weights i.succ / (1 - (t : ℝ))) = _
      field_simp

private def coneLift {d : ℕ} (e : Box d ≃ₜ StandardSimplex d) (p : Pyramid d) :
    StandardSimplex (d + 1) :=
  if h : p.val.2 = 1 then StdSimplex.single 0 else
    prepend p.val.2 (e ⟨(1 - (p.val.2 : ℝ))⁻¹ • p.val.1, by
      have hs : 0 < 1 - (p.val.2 : ℝ) :=
        sub_pos.mpr (lt_of_le_of_ne p.val.2.2.2 (fun he ↦ h (Subtype.ext he)))
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
      have := p.2
      linarith⟩)

private theorem coneLift_projection {d : ℕ} (e : Box d ≃ₜ StandardSimplex d) (x : Box d) (t : I) :
    coneLift e (coneProjection (x, t)) = prepend t (e x) := by
  have ht : (coneProjection (x, t)).val.2 = t := rfl
  unfold coneLift
  split_ifs with h
  · rw [ht] at h
    rw [h, prepend_eq_vertex]
  · rw [ht] at h
    have hs : 1 - (t : ℝ) ≠ 0 := by
      intro he
      exact h (Subtype.ext (by change (t : ℝ) = 1; linarith))
    congr 2
    apply Subtype.ext
    change (1 - (t : ℝ))⁻¹ • ((1 - (t : ℝ)) • x.val) = x.val
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul]

private theorem coneLift_continuous {d : ℕ} (e : Box d ≃ₜ StandardSimplex d) :
    Continuous (coneLift e) := by
  have hq := Topology.IsQuotientMap.of_surjective_continuous
    (coneProjection_surjective (d := d)) coneProjection_continuous
  rw [hq.continuous_iff]
  have heq : coneLift e ∘ coneProjection = fun p : Box d × I ↦ prepend p.2 (e p.1) :=
    funext (fun p ↦ coneLift_projection e p.1 p.2)
  rw [heq]
  exact (prependMap d).continuous.comp
    (continuous_snd.prodMk (e.continuous.comp continuous_fst))

private theorem coneLift_bijective {d : ℕ} (e : Box d ≃ₜ StandardSimplex d) :
    Function.Bijective (coneLift e) := by
  constructor
  · intro p q hpq
    obtain ⟨⟨x, t⟩, rfl⟩ := coneProjection_surjective p
    obtain ⟨⟨y, s⟩, rfl⟩ := coneProjection_surjective q
    rw [coneLift_projection, coneLift_projection] at hpq
    have hts : t = s := by
      apply Subtype.ext
      simpa only [prepend_zero_weight] using congrArg (fun z : StandardSimplex (d + 1) ↦
        z.weights 0) hpq
    subst s
    by_cases ht : t = 1
    · subst t
      apply Subtype.ext
      change ((1 - (1 : ℝ)) • x.val, (1 : I)) = ((1 - (1 : ℝ)) • y.val, (1 : I))
      norm_num
    · have hs : 1 - (t : ℝ) ≠ 0 := by
        intro he
        exact ht (Subtype.ext (by change (t : ℝ) = 1; linarith))
      have hxy : e x = e y := by
        ext i
        have hh := congrArg (fun z : StandardSimplex (d + 1) ↦ z.weights i.succ) hpq
        simp only [prepend_succ_weight] at hh
        exact (mul_right_injective₀ hs) hh
      rw [e.injective hxy]
  · intro z
    obtain ⟨⟨t, x⟩, hx⟩ := prepend_surjective d z
    exact ⟨coneProjection (e.symm x, t), by
      rw [coneLift_projection, e.apply_symm_apply]
      exact hx⟩

private def pyramidSimplex {d : ℕ} (e : Box d ≃ₜ StandardSimplex d) :
    Pyramid d ≃ₜ StandardSimplex (d + 1) := by
  letI : CompactSpace (Pyramid d) :=
    isCompact_univ_iff.mp (by
      have h := isCompact_range (coneProjection_continuous (d := d))
      rwa [coneProjection_surjective.range_eq] at h)
  letI : T2Space (StandardSimplex (d + 1)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d + 2))).t2Space
  exact (coneLift_continuous e).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (coneLift_bijective e))

private theorem pyramidSimplex_boundary {d : ℕ} (e : Box d ≃ₜ StandardSimplex d)
    (he : ∀ x, e x ∉ standardSimplexInterior d ↔ ‖x.val‖ = 1) (p : Pyramid d) :
    pyramidSimplex e p ∉ standardSimplexInterior (d + 1) ↔ Rim p := by
  obtain ⟨⟨x, t⟩, rfl⟩ := coneProjection_surjective p
  change coneLift e (coneProjection (x, t)) ∉ standardSimplexInterior (d + 1) ↔ _
  rw [coneLift_projection]
  have hy : ‖(coneProjection (x, t)).val.1‖ + ((coneProjection (x, t)).val.2 : ℝ) =
      (1 - (t : ℝ)) * ‖x.val‖ + (t : ℝ) := by
    change ‖(1 - (t : ℝ)) • x.val‖ + (t : ℝ) = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  change (¬ ∀ i, 0 < (prepend t (e x)).weights i) ↔
    (t = 0 ∨ ‖(coneProjection (x, t)).val.1‖ + ((coneProjection (x, t)).val.2 : ℝ) = 1)
  rw [hy]
  by_cases ht : t = 1
  · subst t
    constructor
    · intro _
      right
      norm_num
    · intro _ h
      have h' := h (Fin.succ (0 : Fin (d + 1)))
      rw [prepend_succ_weight] at h'
      change 0 < (1 - (1 : ℝ)) * _ at h'
      norm_num at h'
  · have hs : 0 < 1 - (t : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne t.2.2 (fun eq ↦ ht (Subtype.ext eq)))
    have hR : (1 - (t : ℝ)) * ‖x.val‖ + (t : ℝ) = 1 ↔ ‖x.val‖ = 1 := by
      constructor
      · intro h
        apply mul_right_injective₀ hs.ne'
        linarith
      · intro h
        rw [h]
        ring
    rw [hR, ← he]
    change (¬ ∀ i, 0 < (prepend t (e x)).weights i) ↔
      (t = 0 ∨ ¬ ∀ i, 0 < (e x).weights i)
    have hpos : (∀ i, 0 < (prepend t (e x)).weights i) ↔
        (t ≠ 0 ∧ ∀ i, 0 < (e x).weights i) := by
      constructor
      · intro hp
        refine ⟨fun eq ↦ ?_, fun i ↦ ?_⟩
        · have h := hp (0 : Fin (d + 2))
          simp [eq] at h
        · have h := hp i.succ
          rw [prepend_succ_weight] at h
          exact pos_of_mul_pos_right h hs.le
      · rintro ⟨hne, hp⟩ i
        induction i using Fin.cases with
        | zero =>
          rw [prepend_zero_weight]
          exact lt_of_le_of_ne t.2.1 (fun eq ↦ hne (Subtype.ext eq.symm))
        | succ i => exact mul_pos hs (hp i)
    rw [hpos]
    tauto

/-- The cone projection and the prism-to-pyramid chart have collinear
horizontal coordinates. Their straight-line interpolation preserves the rim on
the prism boundary. -/
private def pyramidMotion {d : ℕ} (u : I) (p : Box d × I) : Pyramid d :=
  let a := coneProjection p
  let b := prismToPyramid p
  ⟨((1 - (u : ℝ)) • a.val.1 + (u : ℝ) • b.val.1, mix u a.val.2 b.val.2), by
    have hu := sub_nonneg.mpr u.2.2
    change ‖(1 - (u : ℝ)) • a.val.1 + (u : ℝ) • b.val.1‖ +
      ((1 - (u : ℝ)) * a.val.2 + (u : ℝ) * b.val.2) ≤ 1
    calc
      _ ≤ (1 - (u : ℝ)) * (‖a.val.1‖ + a.val.2) + (u : ℝ) * (‖b.val.1‖ + b.val.2) := by
        have h := norm_add_le ((1 - (u : ℝ)) • a.val.1) ((u : ℝ) • b.val.1)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hu, abs_of_nonneg u.2.1] at h
        linarith
      _ ≤ (1 - (u : ℝ)) * 1 + (u : ℝ) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left a.2 hu) (mul_le_mul_of_nonneg_left b.2 u.2.1)
      _ = 1 := by ring⟩

private theorem pyramidMotion_continuous {d : ℕ} :
    Continuous (fun p : I × (Box d × I) ↦ pyramidMotion p.1 p.2) := by
  apply Continuous.subtype_mk
  have ha : Continuous (fun p : I × (Box d × I) ↦ (coneProjection p.2).val) :=
    continuous_subtype_val.comp' (coneProjection_continuous.comp' continuous_snd)
  have hb : Continuous (fun p : I × (Box d × I) ↦ (prismToPyramid p.2).val) :=
    continuous_subtype_val.comp' (prismToPyramid_continuous.comp' continuous_snd)
  exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul ha.fst).add
    ((continuous_subtype_val.comp continuous_fst).smul hb.fst)).prodMk
      (mix_continuous continuous_fst ha.snd hb.snd)

private theorem pyramidMotion_zero {d : ℕ} (p : Box d × I) :
    pyramidMotion 0 p = coneProjection p := by
  apply Subtype.ext
  apply Prod.ext
  · change (1 - (0 : ℝ)) • (coneProjection p).val.1 + (0 : ℝ) • (prismToPyramid p).val.1 = _
    simp
  · exact mix_zero _ _

private theorem pyramidMotion_one {d : ℕ} (p : Box d × I) :
    pyramidMotion 1 p = prismPyramid d p := by
  apply Subtype.ext
  apply Prod.ext
  · change (1 - (1 : ℝ)) • (coneProjection p).val.1 + (1 : ℝ) • (prismToPyramid p).val.1 = _
    simp
    rfl
  · exact mix_one _ _

private theorem pyramidMotion_boundary {d : ℕ} (u : I) (p : Box d × I)
    (hp : p.2 = 0 ∨ p.2 = 1 ∨ ‖p.1.val‖ = 1) : Rim (pyramidMotion u p) := by
  let a := coneProjection p
  let b := prismToPyramid p
  have hat : a.val.2 = p.2 := rfl
  rcases hp with h | h
  · left
    have hbt : b.val.2 = 0 := by
      apply Subtype.ext
      change ((prismToPyramid p).val.2 : ℝ) = 0
      rw [prismToPyramid_height, h]
      norm_num [min_eq_right (norm_nonneg p.1.val)]
    change mix u a.val.2 b.val.2 = 0
    rw [hat, h, hbt, mix_self]
  · right
    have hax : ‖a.val.1‖ = (1 - (p.2 : ℝ)) * ‖p.1.val‖ := by
      change ‖(1 - (p.2 : ℝ)) • p.1.val‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.2.2.2)]
    have ha₁ : ‖a.val.1‖ + (a.val.2 : ℝ) = 1 := by
      rw [hax, hat]
      rcases h with h | h <;> rw [h] <;> norm_num
    have hb₁ : ‖b.val.1‖ + (b.val.2 : ℝ) = 1 := by
      dsimp only [b]
      rw [prismToPyramid_radius, prismToPyramid_height]
      have heq := min_add_max ‖p.1.val‖ (p.2 : ℝ)
      have hmax : max ‖p.1.val‖ (p.2 : ℝ) = 1 := by
        rcases h with h | h
        · rw [h]
          exact max_eq_right p.1.2
        · rw [h]
          exact max_eq_left p.2.2.2
      linarith
    have hs := (pyramidScale_bounds (norm_nonneg p.1.val) p.2.2.1).1
    have hu := sub_nonneg.mpr u.2.2
    have hsum : 0 ≤ (1 - (u : ℝ)) * (1 - (p.2 : ℝ)) +
        (u : ℝ) * pyramidScale ‖p.1.val‖ (p.2 : ℝ) :=
      add_nonneg (mul_nonneg hu (sub_nonneg.mpr p.2.2.2)) (mul_nonneg u.2.1 (by linarith))
    change ‖(1 - (u : ℝ)) • a.val.1 + (u : ℝ) • b.val.1‖ +
        ((1 - (u : ℝ)) * a.val.2 + (u : ℝ) * b.val.2) = 1
    have hx : ‖(1 - (u : ℝ)) • a.val.1 + (u : ℝ) • b.val.1‖ =
        (1 - (u : ℝ)) * ‖a.val.1‖ + (u : ℝ) * ‖b.val.1‖ := by
      change ‖(1 - (u : ℝ)) • ((1 - (p.2 : ℝ)) • p.1.val) +
          (u : ℝ) • (pyramidScale ‖p.1.val‖ (p.2 : ℝ) • p.1.val)‖ =
        (1 - (u : ℝ)) * ‖(1 - (p.2 : ℝ)) • p.1.val‖ +
          (u : ℝ) * ‖pyramidScale ‖p.1.val‖ (p.2 : ℝ) • p.1.val‖
      rw [smul_smul, smul_smul, ← add_smul, norm_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsum,
        abs_of_nonneg (sub_nonneg.mpr p.2.2.2), abs_of_nonneg (by linarith : 0 ≤ pyramidScale _ _)]
      ring
    rw [hx]
    linear_combination (1 - (u : ℝ)) * ha₁ + (u : ℝ) * hb₁

private def cubeHead (d : ℕ) : (I^(Fin (d + 1))) ≃ₜ (Box d × I) where
  toFun x := (centeredCube d (x ∘ Fin.succ), x 0)
  invFun p := Fin.cons p.2 ((centeredCube d).symm p.1)
  left_inv x := by
    change Fin.cons (x 0) ((centeredCube d).symm (centeredCube d (x ∘ Fin.succ))) = x
    rw [Homeomorph.symm_apply_apply]
    exact Fin.cons_self_tail x
  right_inv p := by
    apply Prod.ext
    · change centeredCube d (Fin.cons p.2 ((centeredCube d).symm p.1) ∘ Fin.succ) = p.1
      simp [Function.comp_def]
    · rfl
  continuous_toFun :=
    ((centeredCube d).continuous.comp (reindex Fin.succ).continuous).prodMk (continuous_apply 0)
  continuous_invFun := Continuous.finCons continuous_snd
    ((centeredCube d).symm.continuous.comp continuous_fst)

private theorem cubeHead_boundary {d : ℕ} (x : I^(Fin (d + 1))) :
    x ∈ Cube.boundary (Fin (d + 1)) ↔
      (cubeHead d x).2 = 0 ∨ (cubeHead d x).2 = 1 ∨ ‖(cubeHead d x).1.val‖ = 1 := by
  change (∃ i : Fin (d + 1), x i = 0 ∨ x i = 1) ↔
    x 0 = 0 ∨ x 0 = 1 ∨ ‖(centeredCube d (x ∘ Fin.succ)).val‖ = 1
  rw [← centeredCube_boundary]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => tauto
    | succ i => exact Or.inr (Or.inr ⟨i, hi⟩)
  · rintro (h | h | ⟨i, h⟩)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨i.succ, h⟩

private theorem simplex_zero_eq_vertex (x : StandardSimplex 0) : x = StdSimplex.single 0 := by
  ext i
  have hi : i = 0 := by omega
  subst i
  change x.weights 0 = (Finsupp.single 0 1 : Fin 1 →₀ ℝ) 0
  rw [Finsupp.single_eq_same]
  exact (Fin.sum_univ_one (fun i : Fin 1 ↦ x.weights i)).symm.trans x.total_of_fintype

private def cubeSimplex : (d : ℕ) → (I^(Fin d)) ≃ₜ StandardSimplex d
  | 0 =>
    { toFun := fun _ ↦ StdSimplex.single 0
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun _ ↦ funext (fun i ↦ Fin.elim0 i)
      right_inv := fun x ↦ (simplex_zero_eq_vertex x).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  | d + 1 => (cubeHead d).trans ((prismPyramid d).trans
      (pyramidSimplex ((centeredCube d).symm.trans (cubeSimplex d))))

private theorem cubeSimplex_boundary {d : ℕ} (x : I^(Fin d)) :
    cubeSimplex d x ∉ standardSimplexInterior d ↔ x ∈ Cube.boundary (Fin d) := by
  induction d with
  | zero =>
    have he : cubeSimplex 0 x = StdSimplex.single 0 := rfl
    rw [he]
    simp [standardSimplexInterior, Cube.boundary]
  | succ d ih =>
    rw [cubeSimplex, Homeomorph.trans_apply, Homeomorph.trans_apply, pyramidSimplex_boundary]
    · exact (prismPyramid_boundary _).trans (cubeHead_boundary x).symm
    · intro y
      rw [Homeomorph.trans_apply, ih]
      simpa using centeredCube_boundary ((centeredCube d).symm y)

private theorem prepend_boundary {d : ℕ} (t : I) (x : StandardSimplex d)
    (h : t = 0 ∨ t = 1 ∨ x ∉ standardSimplexInterior d) :
    prepend t x ∉ standardSimplexInterior (d + 1) := by
  intro hp
  rcases h with rfl | rfl | h
  · have h0 := hp 0
    rw [prepend_zero_weight] at h0
    exact (lt_irrefl (0 : ℝ)) h0
  · have h1 := hp (Fin.succ (0 : Fin (d + 1)))
    rw [prepend_succ_weight] at h1
    change 0 < (1 - (1 : ℝ)) * _ at h1
    norm_num at h1
  · apply h
    intro i
    have hi := hp i.succ
    rw [prepend_succ_weight] at hi
    exact pos_of_mul_pos_right hi (sub_nonneg.mpr t.2.2)

private def homeoMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

private theorem stick_homotopy (d : ℕ) :
    ∃ H : (stick d).Homotopy (homeoMap (cubeSimplex d)),
      ∀ u x, x ∈ Cube.boundary (Fin d) → H (u, x) ∉ standardSimplexInterior d := by
  induction d with
  | zero =>
    have h : stick 0 = homeoMap (cubeSimplex 0) := rfl
    exact ⟨h ▸ ContinuousMap.Homotopy.refl (stick 0), fun _ _ hx ↦ by
      obtain ⟨i, -⟩ := hx
      exact Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨H, hH⟩ := ih
    let e := (centeredCube d).symm.trans (cubeSimplex d)
    let m : C(I^(Fin (d + 1)), StandardSimplex (d + 1)) :=
      (prependMap d).comp ⟨fun x ↦ (x 0, cubeSimplex d (x ∘ Fin.succ)),
        (continuous_apply 0).prodMk ((cubeSimplex d).continuous.comp (reindex Fin.succ).continuous)⟩
    let F : (stick (d + 1)).Homotopy m :=
      ⟨(prependMap d).comp ⟨fun p ↦ (p.2 0, H (p.1, p.2 ∘ Fin.succ)), by
          have hc : Continuous (fun p : I × (I^(Fin (d + 1))) ↦ (p.1, p.2 ∘ Fin.succ)) :=
            continuous_fst.prodMk ((reindex Fin.succ).continuous.comp continuous_snd)
          exact ((continuous_apply 0).comp continuous_snd).prodMk (H.continuous.comp hc)⟩,
        fun x ↦ congrArg (prepend (x 0)) (H.apply_zero (x ∘ Fin.succ)),
        fun x ↦ congrArg (prepend (x 0)) (H.apply_one (x ∘ Fin.succ))⟩
    let G : m.Homotopy (homeoMap (cubeSimplex (d + 1))) :=
      ⟨(homeoMap (pyramidSimplex e)).comp ⟨fun p ↦ pyramidMotion p.1 (cubeHead d p.2),
          pyramidMotion_continuous.comp'
            (continuous_fst.prodMk ((cubeHead d).continuous.comp continuous_snd))⟩,
        fun x ↦ by
          change coneLift e (pyramidMotion 0 (cubeHead d x)) =
            prepend (x 0) (cubeSimplex d (x ∘ Fin.succ))
          rw [pyramidMotion_zero]
          change coneLift e (coneProjection (centeredCube d (x ∘ Fin.succ), x 0)) = _
          rw [coneLift_projection]
          simp [e],
        fun x ↦ by
          change pyramidSimplex e (pyramidMotion 1 (cubeHead d x)) =
            pyramidSimplex e (prismPyramid d (cubeHead d x))
          rw [pyramidMotion_one]⟩
    refine ⟨F.trans G, ?_⟩
    intro u x hx
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · change prepend (x 0) (H (_, x ∘ Fin.succ)) ∉ _
      obtain ⟨i, hi⟩ := hx
      apply prepend_boundary
      induction i using Fin.cases with
      | zero => tauto
      | succ i => exact Or.inr (Or.inr (hH _ _ ⟨i, hi⟩))
    · apply (pyramidSimplex_boundary e (fun y ↦ ?_) _).2
        (pyramidMotion_boundary _ _ ((cubeHead_boundary x).mp hx))
      change cubeSimplex d ((centeredCube d).symm y) ∉ standardSimplexInterior d ↔ _
      rw [cubeSimplex_boundary, centeredCube_boundary, Homeomorph.apply_symm_apply]

private abbrev axisOrder (n : ℕ) : Fin (n + 2) ≃ Axis n := finSuccEquivLast

private def orderedCube (n : ℕ) : (prismPair.{u} (n + 1)).space ≃ₜ (I^(Fin (n + 2))) where
  toFun p := reindex (axisOrder n) (fromPrism p)
  invFun x := toPrism (reindex (axisOrder n).symm x)
  left_inv p := by
    change toPrism ((fromPrism p ∘ axisOrder n) ∘ (axisOrder n).symm) = p
    simp [Function.comp_def, toPrism_fromPrism]
  right_inv x := by
    change fromPrism.{u} (toPrism.{u} (x ∘ (axisOrder n).symm)) ∘ axisOrder n = x
    simp [Function.comp_def, fromPrism_toPrism]
  continuous_toFun := (reindex (axisOrder n)).continuous.comp fromPrism.continuous
  continuous_invFun := toPrism.continuous.comp (reindex (axisOrder n).symm).continuous

private theorem orderedCube_boundary {n : ℕ} (z : (prismPair.{u} (n + 1)).space) :
    orderedCube n z ∈ Cube.boundary (Fin (n + 2)) ↔ z ∈ (prismPair.{u} (n + 1)).subspace := by
  have h : fromPrism z ∈ Cube.boundary (Axis n) ↔ z ∈ (prismPair.{u} (n + 1)).subspace := by
    rw [← prismBoundary_iff_cubeBoundary, mem_prismBoundary, toPrism_fromPrism]
  rw [← h]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨axisOrder n i, hi⟩
  · exact fun hz ↦ reindex_boundary (axisOrder n) hz

open RelativeSimplexBoundarySpec

/-- The ordered prism chart used for all target pairs and face maps. -/
def simplexBoundaryChart : ChartFamily.{u} := fun n ↦ by
  let e : (prismPair.{u} (n + 1)).space ≃ₜ (simplexPair.{u} (n + 2)).space :=
    (orderedCube n).trans ((cubeSimplex (n + 2)).trans Homeomorph.ulift.symm)
  have hb (z : (prismPair.{u} (n + 1)).space) :
      e z ∈ (simplexPair.{u} (n + 2)).subspace ↔ z ∈ (prismPair.{u} (n + 1)).subspace :=
    (cubeSimplex_boundary (orderedCube n z)).trans (orderedCube_boundary z)
  let E := TopCat.isoOfHomeo e
  exact
    { hom := ⟨E.hom, fun z hz ↦ (hb z).2 hz⟩
      inv := ⟨E.inv, fun z hz ↦ (hb (e.symm z)).1 (by rwa [e.apply_symm_apply])⟩
      hom_inv_id := P202Specs.RelativeSingularChains.PairMap.ext _ _ E.hom_inv_id
      inv_hom_id := P202Specs.RelativeSingularChains.PairMap.ext _ _ E.inv_hom_id }


private def facetDisk {n : ℕ} {P : SpacePair.{u}}
    (f : C(StandardSimplex (n + 3), P.space))
    (hf : ∀ x, InCodimTwoSkeleton x → f x ∈ P.subspace) (i : Fin (n + 4)) :
    Disk (Axis n) P where
  map := ((f.comp (faceInclusion i)).comp (stick (n + 2))).comp (reindex (axisOrder n))
  boundary := by
    intro x hx
    apply (facetMap f hf i).mapsTo (x := ULift.up (stick (n + 2) (x ∘ axisOrder n)))
    exact stick_boundary (reindex_boundary (axisOrder n) hx)

private theorem facetDisk_class {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    (f : C(StandardSimplex (n + 3), P.space))
    (hf : ∀ x, InCodimTwoSkeleton x → f x ∈ P.subspace) (i : Fin (n + 4))
    {q : RelativePi n a} (hq : Represents ((simplexBoundaryChart n).hom ≫ facetMap f hf i) q) :
    (facetDisk f hf i).cls a = q := by
  obtain ⟨H, hH⟩ := stick_homotopy (n + 2)
  let B : C(I × (I^(Axis n)), P.space) := (f.comp (faceInclusion i)).comp
    ⟨fun p ↦ H (p.1, p.2 ∘ axisOrder n),
      H.continuous.comp (continuous_fst.prodMk
        ((reindex (axisOrder n)).continuous.comp continuous_snd))⟩
  refine (RelativeDiskHomotopy.prismDiskClass_homotopy a
    (diskHomotopy (f := (facetDisk f hf i).toPair)
      (g := (simplexBoundaryChart n).hom ≫ facetMap f hf i)
      B ?_ ?_ ?_)).trans (prismDiskClass_eq_of_represents hq)
  · intro x
    rw [(facetDisk f hf i).toPair_apply]
    exact congrArg (f ∘ faceInclusion i) (H.apply_zero (x ∘ axisOrder n))
  · intro x
    change f (faceInclusion i (H (1, x ∘ axisOrder n))) =
      f (faceInclusion i (cubeSimplex (n + 2) (fromPrism.{u} (toPrism.{u} x) ∘ axisOrder n)))
    rw [fromPrism_toPrism]
    exact congrArg (f ∘ faceInclusion i) (H.apply_one (x ∘ axisOrder n))
  · intro t x hx
    exact (facetMap f hf i).mapsTo
      (x := ULift.up (H (t, x ∘ axisOrder n)))
      (hH t _ (reindex_boundary (axisOrder n) (prismBoundary_iff_cubeBoundary.mp hx)))

private def appendCoord {d : ℕ} (x : I^(Fin d)) (t : I) : I^(Fin (d + 1)) :=
  @Fin.snoc d (fun _ ↦ I) x t

@[simp] private theorem appendCoord_castSucc {d : ℕ} (x : I^(Fin d)) (t : I) (i : Fin d) :
    appendCoord x t i.castSucc = x i := @Fin.snoc_castSucc d (fun _ ↦ I) t x i

@[simp] private theorem appendCoord_last {d : ℕ} (x : I^(Fin d)) (t : I) :
    appendCoord x t (Fin.last d) = t := @Fin.snoc_last d (fun _ ↦ I) t x

@[simp] private theorem appendCoord_comp_castSucc {d : ℕ} (x : I^(Fin d)) (t : I) :
    appendCoord x t ∘ Fin.castSucc = x := funext (appendCoord_castSucc x t)

private def simplexCube {n : ℕ} {P : SpacePair.{u}}
    (f : C(StandardSimplex (n + 3), P.space))
    (hf : ∀ x, InCodimTwoSkeleton x → f x ∈ P.subspace) :
    FilledCube (Axis n) P where
  map := (f.comp (stick (n + 3))).comp
    ⟨fun p ↦ appendCoord (p.1 ∘ axisOrder n) p.2, by
      unfold appendCoord
      apply Continuous.finSnoc
      · exact (reindex (axisOrder n)).continuous.comp continuous_fst
      · exact continuous_snd⟩
  corners := by
    intro x t h
    apply hf
    let y := appendCoord (x ∘ axisOrder n) t
    change InCodimTwoSkeleton (stick (n + 3) y)
    rcases h with ⟨i, j, hij, hi, hj⟩ | ⟨⟨i, hi⟩, ht⟩
    · apply stick_corners (i := ((axisOrder n).symm i).castSucc)
        (j := ((axisOrder n).symm j).castSucc)
      · exact fun h ↦ hij ((axisOrder n).symm.injective (Fin.castSucc_inj.mp h))
      · simpa [y, appendCoord_castSucc] using hi
      · simpa [y, appendCoord_castSucc] using hj
    · apply stick_corners (i := ((axisOrder n).symm i).castSucc) (j := Fin.last (n + 2))
      · intro h
        have hh := congrArg Fin.val h
        simp at hh
        exact Nat.ne_of_lt ((axisOrder n).symm i).isLt hh
      · simpa [y, appendCoord_castSucc] using hi
      · simpa [y, appendCoord_last] using ht

private theorem simplexCube_cap_zero {n : ℕ} {P : SpacePair.{u}}
    (f : C(StandardSimplex (n + 3), P.space)) (hf) :
    (simplexCube f hf).cap 0 (Or.inl rfl) =
      facetDisk f hf (Fin.last (n + 2)).castSucc := by
  apply Disk.ext_map
  intro x
  let y := appendCoord (x ∘ axisOrder n) (0 : I)
  change f (stick (n + 3) y) = f (faceInclusion _ (stick (n + 2) (x ∘ axisOrder n)))
  rw [stick_face_zero (n + 2) (Fin.last (n + 2)) y (appendCoord_last _ _)]
  simp [y, Fin.succAbove_last, appendCoord_comp_castSucc]

private theorem simplexCube_cap_one {n : ℕ} {P : SpacePair.{u}}
    (f : C(StandardSimplex (n + 3), P.space)) (hf) :
    (simplexCube f hf).cap 1 (Or.inr rfl) = facetDisk f hf (Fin.last (n + 3)) := by
  apply Disk.ext_map
  intro x
  let y := appendCoord (x ∘ axisOrder n) (1 : I)
  change f (stick (n + 3) y) = f (faceInclusion _ (stick (n + 2) (x ∘ axisOrder n)))
  rw [stick_face_last_one (n + 2) y (appendCoord_last _ _)]
  simp [y, appendCoord_comp_castSucc]

private theorem simplexCube_side_one {n : ℕ} {P : SpacePair.{u}}
    (f : C(StandardSimplex (n + 3), P.space)) (hf) (j : Fin (n + 2))
    (x : I^(Axis n)) :
    ((simplexCube f hf).side (axisOrder n j) 1 (Or.inr rfl)).map x ∈ P.subspace := by
  let y := appendCoord (Function.update x (axisOrder n j) 1 ∘ axisOrder n) (x (axisOrder n j))
  change f (stick (n + 3) y) ∈ P.subspace
  apply hf
  have hj : y j.castSucc = 1 := by simp [y, appendCoord_castSucc]
  let i := Fin.last (n + 2)
  have hji : j.val < i.val := j.isLt
  exact ⟨i.castSucc, i.succ, by
      intro h
      have hh := congrArg Fin.val h
      simp at hh,
    stick_weight_zero_of_one (n + 3) j.castSucc i.castSucc hji y hj,
    stick_weight_zero_of_one (n + 3) j.castSucc i.succ (Nat.lt_succ_of_lt hji) y hj⟩

/-- Move the filling parameter from the deleted coordinate's position to the
end in the ordering of the remaining coordinates. -/
private def facePermutation {n : ℕ} (j : Fin (n + 2)) : Equiv.Perm (Axis n) :=
  (axisOrder n).permCongr (Fin.cycleIcc j (Fin.last (n + 1)))

private theorem facePermutation_sign {n : ℕ} (j : Fin (n + 2)) :
    (Equiv.Perm.sign (facePermutation j) : ℤ) = (-1 : ℤ) ^ (n + 1 - j.val) := by
  rw [facePermutation, Equiv.Perm.sign_permCongr, Fin.sign_cycleIcc_of_le (Fin.le_last j)]
  simp

private theorem snoc_remove {n : ℕ} (j : Fin (n + 2)) (t : I) (x : I^(Axis n)) :
    let y := appendCoord (Function.update x (axisOrder n j) t ∘ axisOrder n) (x (axisOrder n j))
    y ∘ j.castSucc.succAbove = (x ∘ facePermutation j) ∘ axisOrder n := by
  dsimp only
  funext k
  simp only [Function.comp_apply, facePermutation, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  induction k using Fin.lastCases with
  | last =>
    have h : j.castSucc.succAbove (Fin.last (n + 1)) = Fin.last (n + 2) :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
    rw [h, appendCoord_last, Fin.cycleIcc_of_last (Fin.le_last j)]
  | cast k =>
    rw [Fin.castSucc_succAbove_castSucc, appendCoord_castSucc]
    have hcycle : Fin.cycleIcc j (Fin.last (n + 1)) k.castSucc = j.succAbove k := by
      have h := congrFun (Fin.cycleIcc_comp_succAbove j (Fin.last (n + 1)) (Fin.le_last j)) k
      simpa only [Function.comp_apply, Fin.succAbove_last] using h
    rw [hcycle]
    exact Function.update_of_ne ((axisOrder n).injective.ne (Fin.succAbove_ne j k)) _ _

private theorem simplexCube_side_zero {n : ℕ} {P : SpacePair.{u}}
    (f : C(StandardSimplex (n + 3), P.space)) (hf) (j : Fin (n + 2)) :
    (simplexCube f hf).side (axisOrder n j) 0 (Or.inl rfl) =
      (facetDisk f hf j.castSucc.castSucc).reparametrize
        (reindex (facePermutation j)) (reindex_boundary (facePermutation j)) := by
  apply Disk.ext_map
  intro x
  let y := appendCoord (Function.update x (axisOrder n j) 0 ∘ axisOrder n) (x (axisOrder n j))
  have hj : y j.castSucc = 0 := by simp [y, appendCoord_castSucc]
  change f (stick (n + 3) y) =
    f (faceInclusion j.castSucc.castSucc (stick (n + 2) ((x ∘ facePermutation j) ∘ axisOrder n)))
  rw [stick_face_zero (n + 2) j.castSucc y hj, snoc_remove]

private theorem exponent_face {d j : ℕ} (h : j < d) :
    -((-1 : ℤ) ^ (d - 1 - j)) * (-1) ^ d = (-1) ^ j := by
  calc
    _ = (-1 : ℤ) ^ ((1 + (d - 1 - j)) + d) := by
      rw [pow_add, pow_add, pow_one, neg_one_mul]
    _ = (-1 : ℤ) ^ (2 * (d - j) + j) := by congr 1; omega
    _ = _ := by rw [pow_add, pow_mul]; norm_num

private theorem alternating_product {G : Type u} [CommGroup G] (d : ℕ) (q : Fin (d + 2) → G)
    (h : q (Fin.last d).castSucc * (q (Fin.last (d + 1)))⁻¹ *
      (∏ i : Fin d, (q i.castSucc.castSucc ^ ((-1 : ℤ) ^ (d - 1 - i.val)))⁻¹) = 1) :
    (List.ofFn fun i : Fin (d + 2) ↦ if Even i.val then q i else (q i)⁻¹).prod = 1 := by
  have he (i : Fin (d + 2)) :
      (if Even i.val then q i else (q i)⁻¹) = q i ^ ((-1 : ℤ) ^ i.val) := by
    rw [neg_one_pow_eq_ite]
    split_ifs <;> simp
  have hlast :
      ((q (Fin.last (d + 1)))⁻¹) ^ ((-1 : ℤ) ^ d) =
        q (Fin.last (d + 1)) ^ ((-1 : ℤ) ^ (d + 1)) := by
    rw [inv_zpow, ← zpow_neg, pow_succ]
    congr 1
    ring
  have ht := congrArg (fun x : G ↦ x ^ ((-1 : ℤ) ^ d)) h
  simp only [mul_zpow, one_zpow, hlast, ← Finset.prod_zpow, ← zpow_neg, ← zpow_mul] at ht
  have hprod : (∏ i : Fin d, q i.castSucc.castSucc ^ (-((-1 : ℤ) ^ (d - 1 - i.val)) * (-1) ^ d)) =
      ∏ i : Fin d, q i.castSucc.castSucc ^ ((-1 : ℤ) ^ i.val) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [exponent_face i.isLt]
  rw [hprod] at ht
  simp only [List.prod_ofFn, he]
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  refine Eq.trans ?_ ht
  change (∏ i : Fin d, q i.castSucc.castSucc ^ ((-1 : ℤ) ^ i.val)) *
      q (Fin.last d).castSucc ^ ((-1 : ℤ) ^ d) *
      q (Fin.last (d + 1)) ^ ((-1 : ℤ) ^ (d + 1)) = _
  rw [mul_assoc]
  exact mul_comm _ _

/-- The classes of the ordered facets of a filled simplex have alternating product one. -/
theorem relativeSimplexBoundary_withChart : BoundaryRelation simplexBoundaryChart.{u} := by
  intro n P _ a f hf q hq
  let := relativeCommGroup n a
  let F : FilledCube (Axis n) P := simplexCube f hf
  have hclass (i : Fin (n + 4)) : (facetDisk f hf i).cls a = q i :=
    facetDisk_class a f hf i (hq i)
  have hc₀ : (F.cap 0 (Or.inl rfl)).cls a = q (Fin.last (n + 2)).castSucc :=
    (congrArg (Disk.cls a) (simplexCube_cap_zero f hf)).trans (hclass _)
  have hc₁ : (F.cap 1 (Or.inr rfl)).cls a = q (Fin.last (n + 3)) :=
    (congrArg (Disk.cls a) (simplexCube_cap_one f hf)).trans (hclass _)
  have hs₀ (j : Fin (n + 2)) :
      (F.side (axisOrder n j) 0 (Or.inl rfl)).cls a =
        q j.castSucc.castSucc ^ ((-1 : ℤ) ^ (n + 1 - j.val)) := by
    change ((simplexCube f hf).side (axisOrder n j) 0 (Or.inl rfl)).cls a = _
    rw [simplexCube_side_zero, Disk.cls_perm, hclass, facePermutation_sign]
  have hs₁ (j : Fin (n + 2)) :
      (F.side (axisOrder n j) 1 (Or.inr rfl)).cls a = 1 :=
    Disk.cls_trivial a _ (simplexCube_side_one f hf j)
  have h := F.total_one a
  unfold FilledCube.total at h
  rw [hc₀, hc₁] at h
  have hp :
      (∏ i : Axis n, (F.side i 1 (Or.inr rfl)).cls a * ((F.side i 0 (Or.inl rfl)).cls a)⁻¹) =
      ∏ j : Fin (n + 2), (q j.castSucc.castSucc ^ ((-1 : ℤ) ^ (n + 1 - j.val)))⁻¹ := by
    rw [← (axisOrder n).prod_comp]
    apply Finset.prod_congr rfl
    intro j _
    rw [hs₁, hs₀, one_mul]
  rw [hp] at h
  exact alternating_product (n + 2) q h

theorem relativeSimplexBoundary : RelativeSimplexBoundarySpec.relativeSimplexBoundary.{u} :=
  ⟨simplexBoundaryChart, relativeSimplexBoundary_withChart⟩

end KTheoryFoundations.Topology.RelativeSimplexBoundary
