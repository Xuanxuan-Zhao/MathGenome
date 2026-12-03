import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeDiskHomotopy

/-! Normalization of cubical relative disks and its compatibility with
concatenation and reflection in the based path-fiber model. -/

noncomputable section

open CategoryTheory Set
open scoped unitInterval Topology

universe u v
namespace KTheoryFoundations.Topology.RelativeDiskHomotopy

open TopologyModelSpec P202Specs.PrismHomotopy

abbrev prismPair := RelativeDiskHomotopySpec.prismPair
abbrev RelativePi := @RelativeDiskHomotopySpec.RelativePi
abbrev RelativeLoop := @RelativeDiskHomotopySpec.RelativeLoop
abbrev relativeDisk := @RelativeDiskHomotopySpec.relativeDisk
abbrev Represents := @RelativeDiskHomotopySpec.Represents
abbrev prismDiskClass := @RelativeDiskHomotopySpec.prismDiskClass

open RelativeDiskHomotopySpec (relativeBasepoint pointedInclusion RelativeFiber
  halfInterval halfPrism HalfRestriction reflectedPrism)

/-- The three distinguished coordinate values used for the boundary and cut. -/
private inductive Level
  | zero | middle | one
  deriving DecidableEq

private def Level.point : Level → I
  | .zero => 0
  | .middle => halfInterval true 0
  | .one => 1

private def ramp (s x : ℝ) : ℝ := min (1 / 2) (max 0 (x + s * (8 * x - 2)))

/-- Expand each half interval about its center, clamping at the two endpoints. -/
private def expand (s : ℝ) (x : I) : I :=
  ⟨ramp s x + ramp s ((x : ℝ) - 1 / 2), by
    have h₀ (y : ℝ) : 0 ≤ ramp s y := le_min (by norm_num) (le_max_left ..)
    have h₁ (y : ℝ) : ramp s y ≤ 1 / 2 := min_le_left ..
    exact ⟨by linarith [h₀ x, h₀ (x - 1 / 2)], by linarith [h₁ x, h₁ (x - 1 / 2)]⟩⟩

private theorem continuous_expand : Continuous (fun p : ℝ × I ↦ expand p.1 p.2) := by
  apply Continuous.subtype_mk
  dsimp only [expand, ramp]
  fun_prop

private theorem ramp_zero_of_nonpos {s x : ℝ} (hs : 0 ≤ s) (hx : x ≤ 0) :
    ramp s x = 0 := by
  have h : s * (8 * x - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs (by linarith)
  rw [ramp, max_eq_left (by linarith), min_eq_right (by norm_num)]

private theorem ramp_half_of_half_le {s x : ℝ} (hs : 0 ≤ s) (hx : 1 / 2 ≤ x) :
    ramp s x = 1 / 2 := by
  have h : 0 ≤ s * (8 * x - 2) := mul_nonneg hs (by linarith)
  exact min_eq_left ((show 1 / 2 ≤ x + s * (8 * x - 2) by linarith).trans (le_max_right ..))

private theorem expand_zero_time (x : I) : expand 0 x = x := by
  apply Subtype.ext
  change ramp 0 x + ramp 0 ((x : ℝ) - 1 / 2) = (x : ℝ)
  have h₀ := x.property.1
  have h₁ := x.property.2
  by_cases h : (x : ℝ) ≤ 1 / 2
  · rw [ramp_zero_of_nonpos (x := (x : ℝ) - 1 / 2) le_rfl (by linarith), add_zero, ramp]
    rw [zero_mul, add_zero, max_eq_right h₀, min_eq_right h]
  · rw [ramp_half_of_half_le le_rfl (by linarith), ramp]
    have h' : 0 ≤ (x : ℝ) - 1 / 2 := by linarith
    have h'' : (x : ℝ) - 1 / 2 ≤ 1 / 2 := by linarith
    rw [zero_mul, add_zero, max_eq_right h', min_eq_right h'']
    ring

private theorem ramp_zero_of_near_zero {s x : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 8) (hx : x ≤ s) : ramp s x = 0 := by
  have h := mul_nonpos_of_nonneg_of_nonpos hs (show 8 * x - 1 ≤ 0 by linarith)
  rw [ramp, max_eq_left (by linarith), min_eq_right (by norm_num)]

private theorem ramp_half_of_near_half {s x : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 8) (hx : 1 / 2 - s ≤ x) : ramp s x = 1 / 2 := by
  have h := mul_nonneg hs (show 0 ≤ 8 * x - 3 by linarith)
  exact min_eq_left ((show 1 / 2 ≤ x + s * (8 * x - 2) by linarith).trans (le_max_right ..))

private theorem expand_snap (a : Level) {s : ℝ} {x : I}
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 8) (hx : |(x : ℝ) - (a.point : ℝ)| ≤ s) :
    expand s x = a.point := by
  apply Subtype.ext
  change ramp s x + ramp s ((x : ℝ) - 1 / 2) = (a.point : ℝ)
  have h := abs_le.mp hx
  cases a with
  | zero =>
    change -s ≤ (x : ℝ) - 0 ∧ (x : ℝ) - 0 ≤ s at h
    rw [ramp_zero_of_near_zero hs hs' (by linarith [h.2]),
      ramp_zero_of_nonpos hs (by linarith [h.2])]
    exact zero_add _
  | middle =>
    have hm : ((Level.middle.point : I) : ℝ) = 1 / 2 := by norm_num [Level.point, halfInterval]
    rw [hm] at h ⊢
    rw [ramp_half_of_near_half hs hs' (by linarith [h.1]),
      ramp_zero_of_near_zero hs hs' h.2, add_zero]
  | one =>
    change -s ≤ (x : ℝ) - 1 ∧ (x : ℝ) - 1 ≤ s at h
    rw [ramp_half_of_half_le hs (by linarith [h.1]),
      ramp_half_of_near_half hs hs' (by linarith [h.1])]
    change (1 / 2 : ℝ) + 1 / 2 = 1
    norm_num

private theorem expand_level (a : Level) {s : ℝ} (hs : 0 ≤ s) :
    expand s a.point = a.point := by
  apply Subtype.ext
  change ramp s a.point + ramp s ((a.point : ℝ) - 1 / 2) = (a.point : ℝ)
  cases a with
  | zero =>
    change ramp s 0 + ramp s (0 - 1 / 2) = 0
    rw [ramp_zero_of_nonpos hs le_rfl, ramp_zero_of_nonpos hs (by norm_num), add_zero]
  | middle =>
    have hm : ((Level.middle.point : I) : ℝ) = 1 / 2 := by norm_num [Level.point, halfInterval]
    rw [hm, ramp_half_of_half_le hs le_rfl, ramp_zero_of_nonpos hs (by linarith), add_zero]
  | one =>
    change ramp s 1 + ramp s (1 - 1 / 2) = 1
    rw [ramp_half_of_half_le hs (by norm_num), ramp_half_of_half_le hs (by norm_num)]
    norm_num

section Faces

variable {ι : Type v}

/-- The union of the listed coordinate faces. -/
private def Faces (l : List (ι × Level)) : Set (I^ι) :=
  {x | ∃ a ∈ l, x a.1 = a.2.point}

private def faceDist (l : List (ι × Level)) (x : I^ι) : ℝ :=
  l.foldr (fun a r ↦ min |(x a.1 : ℝ) - (a.2.point : ℝ)| r) 1

private theorem continuous_faceDist (l : List (ι × Level)) : Continuous (faceDist l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    change Continuous (fun x : I^ι ↦ min |(x a.1 : ℝ) - (a.2.point : ℝ)| (faceDist l x))
    exact ((continuous_subtype_val.comp (continuous_apply a.1)).sub continuous_const).abs.min ih

private theorem faceDist_nonneg (l : List (ι × Level)) (x : I^ι) : 0 ≤ faceDist l x := by
  induction l with
  | nil => exact zero_le_one
  | cons a l ih => exact le_min (abs_nonneg _) ih

private theorem faceDist_zero (l : List (ι × Level)) {x : I^ι} (hx : x ∈ Faces l) :
    faceDist l x = 0 := by
  induction l with
  | nil => obtain ⟨a, ha, _⟩ := hx; simp at ha
  | cons a l ih =>
    obtain ⟨b, hb, he⟩ := hx
    rcases List.mem_cons.mp hb with rfl | hb
    · change min |(x b.1 : ℝ) - (b.2.point : ℝ)| (faceDist l x) = 0
      rw [he, sub_self, abs_zero, min_eq_left (faceDist_nonneg ..)]
    · change min |(x a.1 : ℝ) - (a.2.point : ℝ)| (faceDist l x) = 0
      rw [ih ⟨b, hb, he⟩, min_eq_right (abs_nonneg _)]

private theorem faceDist_attained (l : List (ι × Level)) (x : I^ι) (h : faceDist l x < 1) :
    ∃ a ∈ l, |(x a.1 : ℝ) - (a.2.point : ℝ)| = faceDist l x := by
  induction l with
  | nil => exact (lt_irrefl 1 h).elim
  | cons a l ih =>
    change min |(x a.1 : ℝ) - (a.2.point : ℝ)| (faceDist l x) < 1 at h
    by_cases ha : |(x a.1 : ℝ) - (a.2.point : ℝ)| ≤ faceDist l x
    · exact ⟨a, List.mem_cons_self, (min_eq_left ha).symm⟩
    · have he : faceDist (a :: l) x = faceDist l x := min_eq_right (le_of_not_ge ha)
      obtain ⟨b, hb, hb'⟩ := ih (by simpa [min_eq_right (le_of_not_ge ha)] using h)
      exact ⟨b, List.mem_cons_of_mem a hb, hb'.trans he.symm⟩

private theorem isClosed_faces (l : List (ι × Level)) : IsClosed (Faces l) := by
  induction l with
  | nil => simp [Faces]
  | cons a l ih =>
    have he : Faces (a :: l) = {x | x a.1 = a.2.point} ∪ Faces l := by
      ext x
      simp only [Faces, mem_ofPred_eq, mem_union, List.mem_cons]
      constructor
      · rintro ⟨b, rfl | hb, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨b, hb, h⟩
      · rintro (h | ⟨b, hb, h⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr hb, h⟩
    rw [he]
    exact (isClosed_eq (continuous_apply a.1) continuous_const).union ih

private def advance (l : List (ι × Level)) (p : I × (I^ι)) : ℝ :=
  min ((p.1 : ℝ) / 8) (faceDist l p.2)

private theorem continuous_advance (l : List (ι × Level)) : Continuous (advance l) :=
  ((continuous_subtype_val.comp continuous_fst).div_const _).min
    ((continuous_faceDist l).comp continuous_snd)

private theorem advance_nonneg (l : List (ι × Level)) (p : I × (I^ι)) : 0 ≤ advance l p :=
  le_min (by linarith [p.1.property.1]) (faceDist_nonneg ..)

private def rewind (l : List (ι × Level)) (p : I × (I^ι)) : I :=
  ⟨(p.1 : ℝ) - 8 * advance l p, by
    have ha : advance l p ≤ (p.1 : ℝ) / 8 := min_le_left ..
    exact ⟨by linarith, by linarith [advance_nonneg l p, p.1.property.2]⟩⟩

private def push (l : List (ι × Level)) (p : I × (I^ι)) : I^ι :=
  fun j ↦ expand (advance l p) (p.2 j)

private theorem retract_hits (l : List (ι × Level)) (p : I × (I^ι)) :
    rewind l p = 0 ∨ push l p ∈ Faces l := by
  by_cases h : (p.1 : ℝ) / 8 ≤ faceDist l p.2
  · left
    apply Subtype.ext
    change (p.1 : ℝ) - 8 * advance l p = 0
    rw [advance, min_eq_left h]
    ring
  · right
    have ha : advance l p = faceDist l p.2 := min_eq_right (le_of_not_ge h)
    have hb : advance l p ≤ 1 / 8 :=
      (min_le_left ..).trans (by linarith [p.1.property.2])
    obtain ⟨a, ha', he⟩ := faceDist_attained l p.2 (by linarith)
    exact ⟨a, ha', expand_snap a.2 (advance_nonneg ..) hb (by rw [he, ha])⟩

private theorem retract_fixed (l : List (ι × Level)) (p : I × (I^ι))
    (hp : p.1 = 0 ∨ p.2 ∈ Faces l) : (rewind l p, push l p) = p := by
  have ha : advance l p = 0 := by
    rcases hp with h | h
    · change min ((p.1 : ℝ) / 8) (faceDist l p.2) = 0
      rw [h]
      change min ((0 : ℝ) / 8) (faceDist l p.2) = 0
      rw [zero_div, min_eq_left (faceDist_nonneg ..)]
    · exact (min_eq_right (by rw [faceDist_zero _ h]; linarith [p.1.property.1])).trans
        (faceDist_zero _ h)
  apply Prod.ext
  · apply Subtype.ext
    change (p.1 : ℝ) - 8 * advance l p = (p.1 : ℝ)
    rw [ha]; ring
  · funext j
    exact (congrArg (fun s ↦ expand s (p.2 j)) ha).trans (expand_zero_time _)

private theorem push_mem_faces (l K : List (ι × Level)) {p : I × (I^ι)}
    (hp : p.2 ∈ Faces K) : push l p ∈ Faces K := by
  obtain ⟨a, ha, he⟩ := hp
  exact ⟨a, ha, by change expand _ (p.2 a.1) = _; rw [he, expand_level _ (advance_nonneg ..)]⟩

private theorem continuous_rewind (l : List (ι × Level)) : Continuous (rewind l) :=
  ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_const.mul (continuous_advance l))).subtype_mk _

private theorem continuous_push (l : List (ι × Level)) : Continuous (push l) :=
  continuous_pi fun j ↦ continuous_expand.comp ((continuous_advance l).prodMk
    ((continuous_apply j).comp continuous_snd))

end Faces

section Extension

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

open Classical in
private def paste {s t : Set X} (hs : IsClosed s) (ht : IsClosed t)
    (f : C(s, Y)) (g : C(t, Y))
    (h : ∀ x (hx : x ∈ s) (hy : x ∈ t), f ⟨x, hx⟩ = g ⟨x, hy⟩) :
    C(↥(s ∪ t), Y) := by
  let m : (s ∪ t : Set X) → Y := fun x ↦
    if hx : x.val ∈ s then f ⟨x.val, hx⟩ else g ⟨x.val, x.property.resolve_left hx⟩
  have h₁ : IsClosed {x : (s ∪ t : Set X) | x.val ∈ s} := hs.preimage continuous_subtype_val
  have h₂ : IsClosed {x : (s ∪ t : Set X) | x.val ∈ t} := ht.preimage continuous_subtype_val
  refine ⟨m, ?_⟩
  rw [← continuousOn_univ]
  have hu : ({x : (s ∪ t : Set X) | x.val ∈ s} ∪ {x | x.val ∈ t}) = univ :=
    eq_univ_of_forall fun x ↦ x.property
  rw [← hu, continuousOn_union_iff_of_isClosed h₁ h₂]
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun x : {x : (s ∪ t : Set X) | x.val ∈ s} ↦
        f ⟨x.val.val, x.property⟩) :=
      f.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    convert hc using 1
    ext x
    exact dite_eq_left x.property
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun x : {x : (s ∪ t : Set X) | x.val ∈ t} ↦
        g ⟨x.val.val, x.property⟩) :=
      g.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    convert hc using 1
    ext x
    change (if hx : x.val.val ∈ s then f ⟨x.val.val, hx⟩ else _) = _
    split_ifs with hx
    · exact h _ hx x.property
    · rfl

private theorem paste_left {s t : Set X} {hs : IsClosed s} {ht : IsClosed t}
    {f : C(s, Y)} {g : C(t, Y)}
    {h : ∀ x (hx : x ∈ s) (hy : x ∈ t), f ⟨x, hx⟩ = g ⟨x, hy⟩}
    {x : (s ∪ t : Set X)} (hx : x.val ∈ s) :
    paste hs ht f g h x = f ⟨x.val, hx⟩ := by
  classical
  simp [paste, hx]

private theorem paste_right {s t : Set X} {hs : IsClosed s} {ht : IsClosed t}
    {f : C(s, Y)} {g : C(t, Y)}
    {h : ∀ x (hx : x ∈ s) (hy : x ∈ t), f ⟨x, hx⟩ = g ⟨x, hy⟩}
    {x : (s ∪ t : Set X)} (hx : x.val ∈ t) :
    paste hs ht f g h x = g ⟨x.val, hx⟩ := by
  classical
  by_cases hx' : x.val ∈ s
  · exact (paste_left hx').trans (h _ hx' hx)
  · simp [paste, hx']

variable {ι : Type v}

/-- Retract the homotopy cylinder onto the initial cube and the prescribed
faces. The retraction keeps every distinguished coordinate level fixed, so
the extended homotopy preserves any additional face constraints. -/
private theorem extendFaces (l : List (ι × Level)) (f : C(I^ι, Y))
    (h : C(I × Faces l, Y)) (h₀ : ∀ x : Faces l, h (0, x) = f x.val) :
    ∃ F : C(I × (I^ι), Y), (∀ x, F (0, x) = f x) ∧
      (∀ t (x : Faces l), F (t, x.val) = h (t, x)) ∧
      (∀ (K : List (ι × Level)) (B : Set Y),
        (∀ x ∈ Faces K, f x ∈ B) →
        (∀ t (x : Faces l), x.val ∈ Faces K → h (t, x) ∈ B) →
        ∀ t x, x ∈ Faces K → F (t, x) ∈ B) := by
  let s : Set (I × (I^ι)) := {p | p.1 = 0}
  let t : Set (I × (I^ι)) := {p | p.2 ∈ Faces l}
  let R : C(I × (I^ι), ↥(s ∪ t)) :=
    ⟨fun p ↦ ⟨(rewind l p, push l p), retract_hits l p⟩,
      ((continuous_rewind l).prodMk (continuous_push l)).subtype_mk _⟩
  let f' : C(s, Y) := ⟨fun p ↦ f p.val.2, f.continuous.comp
    (continuous_snd.comp continuous_subtype_val)⟩
  let h' : C(t, Y) := ⟨fun p ↦ h (p.val.1, ⟨p.val.2, p.property⟩),
    h.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))⟩
  have hs : IsClosed s := isClosed_eq continuous_fst continuous_const
  have ht : IsClosed t := (isClosed_faces l).preimage continuous_snd
  have hc : ∀ x (hx : x ∈ s) (hy : x ∈ t), f' ⟨x, hx⟩ = h' ⟨x, hy⟩ := by
    intro x hx hy
    change x.1 = 0 at hx
    change f x.2 = h (x.1, ⟨x.2, hy⟩)
    rw [hx, h₀]
  let G := paste hs ht f' h' hc
  refine ⟨G.comp R, ?_, ?_, ?_⟩
  · intro x
    have hR := retract_fixed l (0, x) (Or.inl rfl)
    have hm : (R (0, x)).val ∈ s := congrArg Prod.fst hR
    have he : G (R (0, x)) = f (push l (0, x)) := paste_left hm
    exact he.trans (congrArg f (congrArg Prod.snd hR))
  · intro τ x
    have hR := retract_fixed l (τ, x.val) (Or.inr x.property)
    have hm : (R (τ, x.val)).val ∈ t := by
      change push l (τ, x.val) ∈ Faces l
      have he : push l (τ, x.val) = x.val := congrArg Prod.snd hR
      rw [he]
      exact x.property
    have he : (⟨push l (τ, x.val), hm⟩ : Faces l) = x := Subtype.ext (congrArg Prod.snd hR)
    have hG : G (R (τ, x.val)) = h (rewind l (τ, x.val), ⟨push l (τ, x.val), hm⟩) :=
      paste_right hm
    have hτ : rewind l (τ, x.val) = τ := congrArg Prod.fst hR
    exact hG.trans (congrArg h (Prod.ext hτ he))
  · intro K B hf hh τ x hx
    have hp := push_mem_faces l K hx (p := (τ, x))
    rcases (R (τ, x)).property with hleft | hright
    · have he : (G.comp R) (τ, x) = f (push l (τ, x)) := paste_left (h := hc) (hs := hs) (ht := ht) hleft
      rw [he]
      exact hf _ hp
    · have he : (G.comp R) (τ, x) =
          h (rewind l (τ, x), ⟨push l (τ, x), hright⟩) := paste_right (h := hc) (hs := hs) (ht := ht) hright
      rw [he]
      exact hh _ _ hp

end Extension

section Cubes

variable {ι : Type v}

private def adjoin : C((I^ι) × I, I^(Option ι)) :=
  ⟨fun p j ↦ j.elim p.2 p.1, continuous_pi (fun j ↦ by
    cases j with
    | none => exact continuous_snd
    | some j => exact (continuous_apply j).comp continuous_fst)⟩

private def separate : C(I^(Option ι), (I^ι) × I) :=
  ⟨fun x ↦ (fun j ↦ x (some j), x none), (continuous_pi fun j ↦
    continuous_apply (some j)).prodMk (continuous_apply none)⟩

private theorem adjoin_separate (x : I^(Option ι)) : adjoin (separate x) = x := by
  funext j
  cases j <;> rfl

private theorem separate_adjoin (p : (I^ι) × I) : separate (adjoin p) = p := rfl

private def liftFaces (l : List (ι × Level)) : List (Option ι × Level) :=
  l.map fun a ↦ (some a.1, a.2)

private theorem mem_liftFaces (l : List (ι × Level)) (x : I^(Option ι)) :
    x ∈ Faces (liftFaces l) ↔ (separate x).1 ∈ Faces l := by
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨b, hb, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨(some a.1, a.2), List.mem_map_of_mem ha, he⟩

private theorem mem_faces_cons {l : List (ι × Level)} {a : ι × Level} {x : I^ι} :
    x ∈ Faces (a :: l) ↔ x a.1 = a.2.point ∨ x ∈ Faces l := by
  constructor
  · rintro ⟨b, hb, he⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inl he
    · exact Or.inr ⟨b, hb, he⟩
  · rintro (h | ⟨b, hb, h⟩)
    · exact ⟨a, List.mem_cons_self, h⟩
    · exact ⟨b, List.mem_cons_of_mem a hb, h⟩

private theorem mem_faces_append {l r : List (ι × Level)} {x : I^ι} :
    x ∈ Faces (l ++ r) ↔ x ∈ Faces l ∨ x ∈ Faces r := by
  simp only [Faces, mem_ofPred_eq, List.mem_append, or_and_right, exists_or]

private def baseFaces (k : ℕ) : List (Fin k × Level) :=
  (List.finRange k).flatMap fun j ↦ [(j, .zero), (j, .one)]

private theorem mem_baseFaces {k : ℕ} {x : I^(Fin k)} :
    x ∈ Faces (baseFaces k) ↔ x ∈ Cube.boundary (Fin k) := by
  constructor
  · rintro ⟨b, hb, he⟩
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨j, Or.inl he⟩
    · exact ⟨j, Or.inr he⟩
  · rintro ⟨j, he | he⟩
    · exact ⟨(j, .zero), List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩, he⟩
    · exact ⟨(j, .one), List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩, he⟩

private def horn {ι : Type v} (l : List (ι × Level)) : List (Option ι × Level) :=
  (none, .one) :: liftFaces l

private theorem mem_horn (l : List (ι × Level)) (x : I^(Option ι)) :
    x ∈ Faces (horn l) ↔ x none = 1 ∨ (separate x).1 ∈ Faces l :=
  mem_faces_cons.trans (or_congr Iff.rfl (mem_liftFaces l x))

private def prismBoundary (k : ℕ) : List (Option (Fin k) × Level) :=
  (none, .zero) :: horn (baseFaces k)

private def toPrism {k : ℕ} : C(I^(Option (Fin k)), (prismPair.{u} k).space) :=
  ⟨fun x ↦ ULift.up (separate x), Homeomorph.ulift.symm.continuous.comp separate.continuous⟩

private def fromPrism {k : ℕ} : C((prismPair.{u} k).space, I^(Option (Fin k))) :=
  adjoin.comp ⟨ULift.down, Homeomorph.ulift.continuous⟩

@[simp] private theorem fromPrism_toPrism {k : ℕ} (x : I^(Option (Fin k))) :
    fromPrism (toPrism.{u} x) = x := adjoin_separate x

@[simp] private theorem toPrism_fromPrism {k : ℕ} (z : (prismPair.{u} k).space) :
    toPrism (fromPrism z) = z := by cases z; rfl

private theorem mem_prismBoundary {k : ℕ} {x : I^(Option (Fin k))} :
    x ∈ Faces (prismBoundary k) ↔ toPrism.{u} x ∈ (prismPair.{u} k).subspace := by
  change x ∈ Faces (prismBoundary k) ↔ (separate x).1 ∈ Cube.boundary (Fin k) ∨
    x none = 0 ∨ x none = 1
  rw [prismBoundary, mem_faces_cons, mem_horn, mem_baseFaces]
  change (x none = 0 ∨ x none = 1 ∨ _) ↔ _
  tauto

private theorem fromPrism_boundary {k : ℕ} {z : (prismPair.{u} k).space}
    (hz : z ∈ (prismPair.{u} k).subspace) : fromPrism z ∈ Faces (prismBoundary k) :=
  mem_prismBoundary.{u}.mpr ((toPrism_fromPrism z).symm ▸ hz)

private def clamp (x : ℝ) : I := projIcc 0 1 zero_le_one x

private theorem continuous_clamp : Continuous clamp := continuous_projIcc (h := zero_le_one)

private theorem clamp_zero : clamp 0 = 0 := by
  apply Subtype.ext
  change max 0 (min 1 (0 : ℝ)) = 0
  norm_num

private theorem clamp_one : clamp 1 = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (1 : ℝ)) = 1
  norm_num

private theorem clamp_eq_zero {s : ℝ} (h : s ≤ 0) : clamp s = 0 := by
  apply Subtype.ext
  change max 0 (min 1 s) = 0
  rw [max_eq_left ((min_le_right ..).trans h)]

private theorem clamp_eq_one {s : ℝ} (h : 1 ≤ s) : clamp s = 1 := by
  apply Subtype.ext
  change max 0 (min 1 s) = 1
  rw [min_eq_left h, max_eq_right zero_le_one]

/-- First raise the last coordinate to one, then move the other coordinates
to one while remaining on the top face. -/
private def hornMotion : C(I × (I^(Option ι)), I^(Option ι)) :=
  ⟨fun p j ↦ j.elim (max (p.2 none) (clamp (2 * (p.1 : ℝ))))
      (fun i ↦ max (p.2 (some i)) (clamp (2 * (p.1 : ℝ) - 1))),
    continuous_pi (fun j : Option ι ↦ by
      have he := (continuous_const (y := (2 : ℝ))).mul (continuous_subtype_val.comp
        (continuous_fst : Continuous (Prod.fst : I × (I^(Option ι)) → I)))
      cases j with
      | none =>
        exact ((continuous_apply (none : Option ι)).comp continuous_snd).max
          (continuous_clamp.comp he)
      | some i =>
        exact ((continuous_apply (some i)).comp continuous_snd).max
          (continuous_clamp.comp (he.sub continuous_const)))⟩

private theorem hornMotion_zero (x : I^(Option ι)) : hornMotion (0, x) = x := by
  funext j
  cases j with
  | none =>
    change max (x none) (clamp (2 * 0)) = _
    rw [mul_zero, clamp_zero, max_eq_left (show (0 : I) ≤ x none from (x none).property.1)]
  | some i =>
    change max (x (some i)) (clamp (2 * 0 - 1)) = _
    rw [clamp_eq_zero (by norm_num), max_eq_left (show (0 : I) ≤ x (some i) from (x (some i)).property.1)]

private theorem hornMotion_one (x : I^(Option ι)) : hornMotion (1, x) = fun _ ↦ 1 := by
  funext j
  cases j with
  | none =>
    change max (x none) (clamp (2 * 1)) = 1
    rw [clamp_eq_one (by norm_num), max_eq_right (show x none ≤ (1 : I) from (x none).property.2)]
  | some i =>
    change max (x (some i)) (clamp (2 * 1 - 1)) = 1
    rw [clamp_eq_one (by norm_num), max_eq_right (show x (some i) ≤ (1 : I) from (x (some i)).property.2)]

private theorem hornMotion_preserves (l : List (ι × Level))
    (s : I) {x : I^(Option ι)} (hx : x ∈ Faces (horn l)) :
    hornMotion (s, x) ∈ Faces (horn l) := by
  rw [mem_horn] at hx ⊢
  have htop : x none = 1 → hornMotion (s, x) none = 1 := by
    intro h
    change max (x none) (clamp (2 * (s : ℝ))) = 1
    rw [h, max_eq_left (show clamp _ ≤ (1 : I) from (clamp _).property.2)]
  rcases hx with h | h
  · exact Or.inl (htop h)
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · right
    have he : (separate (hornMotion (s, x))).1 = (separate x).1 := by
      funext j
      change max (x (some j)) (clamp (2 * (s : ℝ) - 1)) = x (some j)
      rw [clamp_eq_zero (by linarith), max_eq_left (show (0 : I) ≤ x (some j) from (x (some j)).property.1)]
    rwa [he]
  · left
    change max (x none) (clamp (2 * (s : ℝ))) = 1
    rw [clamp_eq_one (by linarith), max_eq_right (show x none ≤ (1 : I) from (x none).property.2)]

private def contractHorn (l : List (ι × Level)) :
    C(I × Faces (horn l), Faces (horn l)) :=
  ⟨fun p ↦ ⟨hornMotion (p.1, p.2.val), hornMotion_preserves l p.1 p.2.property⟩,
    (hornMotion.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

private def hornVertex (l : List (ι × Level)) : Faces (horn l) :=
  ⟨fun _ ↦ 1, (mem_horn l _).mpr (Or.inl rfl)⟩

end Cubes

section Normalization

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

private theorem normalizeFaces (l : List (ι × Level)) (A : Set X)
    [PathConnectedSpace A] (a : A) (f : C(I^(Option ι), X))
    (hf : ∀ x ∈ Faces (horn l), f x ∈ A) :
    ∃ F : C(I × (I^(Option ι)), X), (∀ x, F (0, x) = f x) ∧
      (∀ x ∈ Faces (horn l), F (1, x) = a.val) ∧
      (∀ (K : List (Option ι × Level)), (∀ x ∈ Faces K, f x ∈ A) →
        ∀ t x, x ∈ Faces K → F (t, x) ∈ A) := by
  let b : C(Faces (horn l), A) :=
    ⟨fun x ↦ ⟨f x, hf x x.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let p : Path (b (hornVertex l)) a := PathConnectedSpace.somePath _ _
  let H : b.Homotopy (ContinuousMap.const _ (b (hornVertex l))) :=
    { toFun := fun q ↦ b (contractHorn l q)
      continuous_toFun := b.continuous.comp (contractHorn l).continuous
      map_zero_left := fun x ↦ congrArg b (Subtype.ext (hornMotion_zero x.val))
      map_one_left := fun x ↦ congrArg b (Subtype.ext (hornMotion_one x.val)) }
  let J : (ContinuousMap.const (Faces (horn l)) (b (hornVertex l))).Homotopy
      (ContinuousMap.const _ a) :=
    { toFun := fun q ↦ p q.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun _ ↦ p.source
      map_one_left := fun _ ↦ p.target }
  let h : C(I × Faces (horn l), X) :=
    ⟨fun q ↦ (H.trans J q).val, continuous_subtype_val.comp (H.trans J).continuous⟩
  obtain ⟨F, hF₀, hFside, hF⟩ := extendFaces (horn l) f h
    (fun x ↦ congrArg Subtype.val ((H.trans J).apply_zero x))
  refine ⟨F, hF₀, ?_, ?_⟩
  · intro x hx
    exact (hFside 1 ⟨x, hx⟩).trans (congrArg Subtype.val ((H.trans J).apply_one ⟨x, hx⟩))
  · intro K hK t x hx
    exact hF K A hK (fun t y _ ↦ (H.trans J (t, y)).property) t x hx

open P202Specs.RelativeSingularChains (PairMap)

private def diskOfMap {k : ℕ} {P : SpacePair.{u}} (f : C(I^(Option (Fin k)), P.space))
    (hf : ∀ x ∈ Faces (prismBoundary k), f x ∈ P.subspace) :
    prismPair.{u} k ⟶ P :=
  ⟨TopCat.ofHom (f.comp fromPrism), fun _ hx ↦ hf _ (fromPrism_boundary hx)⟩

private def diskHomotopy {k : ℕ} {P : SpacePair.{u}} {f g : prismPair.{u} k ⟶ P}
    (F : C(I × (I^(Option (Fin k))), P.space))
    (h₀ : ∀ x, F (0, x) = f.map (toPrism x))
    (h₁ : ∀ x, F (1, x) = g.map (toPrism x))
    (hb : ∀ t x, x ∈ Faces (prismBoundary k) → F (t, x) ∈ P.subspace) :
    PairHomotopy f g where
  homotopy :=
    { toFun := fun p ↦ F (p.1, fromPrism p.2)
      continuous_toFun := F.continuous.comp (continuous_fst.prodMk
        (fromPrism.continuous.comp continuous_snd))
      map_zero_left := fun x ↦ (h₀ (fromPrism x)).trans (congrArg f.map (toPrism_fromPrism x))
      map_one_left := fun x ↦ (h₁ (fromPrism x)).trans (congrArg g.map (toPrism_fromPrism x)) }
  preserves := fun t x ↦ hb t (fromPrism x.val)
    (fromPrism_boundary x.property)

private def curryDisk {n : ℕ} {P : SpacePair.{u}} (a : P.sub)
    (f : prismPair.{u} (n + 1) ⟶ P)
    (hf : ∀ x ∈ Faces (horn (baseFaces (n + 1))), f.map (toPrism x) = a.val) :
    RelativeLoop n a := by
  let b : C(I^(Fin (n + 1)), P.sub) :=
    ⟨fun x ↦ ⟨f.map (ULift.up (x, 0)), f.mapsTo (Or.inr (Or.inl rfl))⟩,
      (f.map.hom.continuous.comp (Homeomorph.ulift.symm.continuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  let J : C(I^(Fin (n + 1)), C(I, P.space)) :=
    (f.map.hom.comp ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩).curry
  refine ⟨⟨fun x ↦ ⟨(b x, J x), rfl, ?_⟩,
    (b.continuous.prodMk J.continuous).subtype_mk _⟩, ?_⟩
  · exact hf (adjoin (x, 1)) ((mem_horn _ _).mpr (Or.inl rfl))
  · intro x hx
    have he : ∀ t, f.map (ULift.up (x, t)) = a.val :=
      fun t ↦ hf (adjoin (x, t)) ((mem_horn _ _).mpr (Or.inr (mem_baseFaces.mpr hx)))
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (he 0)
    · exact ContinuousMap.ext he

private theorem relativeDisk_curryDisk {n : ℕ} {P : SpacePair.{u}} (a : P.sub)
    (f : prismPair.{u} (n + 1) ⟶ P) (hf) :
    relativeDisk (curryDisk a f hf) = f := by
  apply PairMap.ext
  apply TopCat.hom_ext
  ext z
  rfl

private theorem relativeDisk_horn {n : ℕ} {P : SpacePair.{u}} {a : P.sub}
    (g : RelativeLoop n a) {x : I^(Option (Fin (n + 1)))}
    (hx : x ∈ Faces (horn (baseFaces (n + 1)))) :
    (relativeDisk g).map (toPrism x) = a.val := by
  change (g (separate x).1).val.2 (x none) = a.val
  rcases (mem_horn _ _).mp hx with h | h
  · rw [h]
    exact (g (separate x).1).property.2
  · rw [GenLoop.boundary g _ (mem_baseFaces.mp h)]
    rfl

private theorem normalizeDiskWith {n : ℕ} {P : SpacePair.{u}} [PathConnectedSpace P.sub]
    (a : P.sub) (f : prismPair.{u} (n + 1) ⟶ P)
    (extra : List (Fin (n + 1) × Level))
    (hf : ∀ x ∈ Faces (liftFaces extra), f.map (toPrism x) ∈ P.subspace) :
    ∃ g : RelativeLoop n a, ∃ H : PairHomotopy f (relativeDisk g),
      (∀ t x, x ∈ Faces (liftFaces extra) → H.homotopy (t, toPrism x) ∈ P.subspace) ∧
      (∀ x ∈ Faces (liftFaces extra), (relativeDisk g).map (toPrism x) = a.val) := by
  let b := f.map.hom.comp toPrism
  have hB : ∀ x ∈ Faces (prismBoundary (n + 1)), b x ∈ P.subspace :=
    fun x hx ↦ f.mapsTo (mem_prismBoundary.mp hx)
  have hL : ∀ x ∈ Faces (horn (baseFaces (n + 1) ++ extra)), b x ∈ P.subspace := by
    intro x hx
    rcases (mem_horn _ _).mp hx with h | h
    · exact hB x (mem_faces_cons.mpr (Or.inr ((mem_horn _ _).mpr (Or.inl h))))
    · rcases mem_faces_append.mp h with h | h
      · exact hB x (mem_faces_cons.mpr (Or.inr ((mem_horn _ _).mpr (Or.inr h))))
      · exact hf x ((mem_liftFaces _ _).mpr h)
  obtain ⟨F, h₀, h₁, hF⟩ := normalizeFaces _ P.subspace a b hL
  let d : C(I^(Option (Fin (n + 1))), P.space) :=
    F.comp ⟨fun x ↦ (1, x), continuous_const.prodMk continuous_id⟩
  let f' := diskOfMap d (hF _ hB 1)
  have hf' : ∀ x ∈ Faces (horn (baseFaces (n + 1))), f'.map (toPrism x) = a.val := by
    intro x hx
    change d (fromPrism (toPrism.{u} x)) = a.val
    rw [fromPrism_toPrism]
    apply h₁ x
    rcases (mem_horn _ _).mp hx with h | h
    · exact (mem_horn _ _).mpr (Or.inl h)
    · exact (mem_horn _ _).mpr (Or.inr (mem_faces_append.mpr (Or.inl h)))
  have he := relativeDisk_curryDisk a f' hf'
  let H := diskHomotopy F h₀
    (g := relativeDisk (curryDisk a f' hf')) (fun x ↦ by
      rw [he]
      change F (1, x) = d (fromPrism (toPrism.{u} x))
      rw [fromPrism_toPrism]
      rfl) (hF _ hB)
  refine ⟨curryDisk a f' hf', H, ?_, ?_⟩
  · intro t x hx
    change F (t, fromPrism (toPrism.{u} x)) ∈ P.subspace
    rw [fromPrism_toPrism]
    exact hF _ hf t x hx
  · rw [he]
    intro x hx
    change d (fromPrism (toPrism.{u} x)) = a.val
    rw [fromPrism_toPrism]
    exact h₁ x ((mem_horn _ _).mpr (Or.inr
      (mem_faces_append.mpr (Or.inr ((mem_liftFaces _ _).mp hx)))))

end Normalization

section Uniqueness

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

private theorem contractTrace [SimplyConnectedSpace X] (l : List (ι × Level))
    (a : X) (h : C(I × Faces (horn l), X))
    (h₀ : ∀ x, h (0, x) = a) (h₁ : ∀ x, h (1, x) = a) :
    Nonempty (h.HomotopyRel (ContinuousMap.const _ a)
      {p : I × Faces (horn l) | p.1 = 0 ∨ p.1 = 1}) := by
  let e := hornVertex l
  let p : Path a a := ⟨h.comp ⟨fun t ↦ (t, e), continuous_id.prodMk continuous_const⟩, h₀ e, h₁ e⟩
  obtain ⟨Q⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl a)
  let b : C(I × Faces (horn l), X) :=
    p.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩
  let H : h.HomotopyRel b {q | q.1 = 0 ∨ q.1 = 1} :=
    { toFun := fun q ↦ h (q.2.1, contractHorn l (q.1, q.2.2))
      continuous_toFun := h.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((contractHorn l).continuous.comp (continuous_fst.prodMk
          (continuous_snd.comp continuous_snd))))
      map_zero_left := fun q ↦ congrArg (fun x ↦ h (q.1, x))
        (Subtype.ext (hornMotion_zero q.2.val))
      map_one_left := fun q ↦ congrArg (fun x ↦ h (q.1, x))
        (Subtype.ext (hornMotion_one q.2.val))
      prop' := by
        rintro t ⟨s, x⟩ (hs | hs)
        · change h (s, contractHorn l (t, x)) = h (s, x)
          change s = 0 at hs
          rw [hs, h₀, h₀]
        · change h (s, contractHorn l (t, x)) = h (s, x)
          change s = 1 at hs
          rw [hs, h₁, h₁] }
  let J : b.HomotopyRel (ContinuousMap.const _ a) {q | q.1 = 0 ∨ q.1 = 1} :=
    { toFun := fun q ↦ Q (q.1, q.2.1)
      continuous_toFun := Q.toHomotopy.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      map_zero_left := fun q ↦ Q.toHomotopy.apply_zero q.1
      map_one_left := fun q ↦ Q.toHomotopy.apply_one q.1
      prop' := by
        rintro t ⟨s, x⟩ (hs | hs)
        · change Q (t, s) = p s
          change s = 0 at hs
          rw [hs, Q.source, p.source]
        · change Q (t, s) = p s
          change s = 1 at hs
          rw [hs, Q.target, p.target] }
  exact ⟨H.trans J⟩

/-- Modify a homotopy whose two end maps equal the basepoint on the horn.
The new homotopy has the same end maps and is stationary on the horn. -/
private theorem makeHornStationary (l : List (ι × Level)) (K : List (Option ι × Level))
    (A : Set X) [SimplyConnectedSpace A] (a : A)
    (H : C(I × (I^(Option ι)), X))
    (hA : ∀ t x, x ∈ Faces (horn l) → H (t, x) ∈ A)
    (hK : ∀ t x, x ∈ Faces K → H (t, x) ∈ A)
    (h₀ : ∀ x ∈ Faces (horn l), H (0, x) = a.val)
    (h₁ : ∀ x ∈ Faces (horn l), H (1, x) = a.val) :
    ∃ J : C(I × (I^(Option ι)), X), (∀ x, J (0, x) = H (0, x)) ∧
      (∀ x, J (1, x) = H (1, x)) ∧
      (∀ t x, x ∈ Faces K → J (t, x) ∈ A) ∧
      (∀ t x, x ∈ Faces (horn l) → J (t, x) = a.val) := by
  let b : C(I × Faces (horn l), A) :=
    ⟨fun q ↦ ⟨H (q.1, q.2.val), hA q.1 q.2.val q.2.property⟩,
      (H.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  obtain ⟨Q⟩ := contractTrace l a b
    (fun x ↦ Subtype.ext (h₀ x.val x.property)) (fun x ↦ Subtype.ext (h₁ x.val x.property))
  let F : C(I^(Option (Option ι)), X) :=
    H.comp ⟨fun x ↦ (x none, (separate x).1),
      (continuous_apply none).prodMk (continuous_fst.comp separate.continuous)⟩
  let L : List (Option (Option ι) × Level) :=
    (none, .zero) :: (none, .one) :: liftFaces (horn l)
  let s : Set (I × (I^(Option (Option ι)))) := {q | q.2 none = 0 ∨ q.2 none = 1}
  let t : Set (I × (I^(Option (Option ι)))) := {q | (separate q.2).1 ∈ Faces (horn l)}
  have hs : IsClosed s :=
    (isClosed_eq ((continuous_apply none).comp continuous_snd) continuous_const).union
      (isClosed_eq ((continuous_apply none).comp continuous_snd) continuous_const)
  have ht : IsClosed t := (isClosed_faces _).preimage
    (continuous_fst.comp (separate.continuous.comp continuous_snd))
  let E : C(s, X) := F.comp ⟨fun q ↦ q.val.2, continuous_snd.comp continuous_subtype_val⟩
  let qArg : C(t, I × (I × Faces (horn l))) :=
    ⟨fun q ↦ (q.val.1, q.val.2 none, ⟨(separate q.val.2).1, q.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        (((continuous_apply none).comp (continuous_snd.comp continuous_subtype_val)).prodMk
          ((continuous_fst.comp (separate.continuous.comp
            (continuous_snd.comp continuous_subtype_val))).subtype_mk _))⟩
  let B : C(t, X) := ⟨fun q ↦ (Q (qArg q)).val,
    continuous_subtype_val.comp (Q.toHomotopy.continuous.comp qArg.continuous)⟩
  have hEB : ∀ z (hz : z ∈ s) (hw : z ∈ t), E ⟨z, hz⟩ = B ⟨z, hw⟩ := by
    intro z hz hw
    exact (congrArg Subtype.val (Q.eq_fst z.1 (x := (z.2 none, ⟨(separate z.2).1, hw⟩)) hz)).symm
  let G := paste hs ht E B hEB
  have liftMem (q : I × Faces L) : (q.1, q.2.val) ∈ s ∪ t := by
    have hq : q.2.val ∈ Faces ((none, Level.zero) ::
        (none, Level.one) :: liftFaces (horn l)) := q.2.property
    rw [mem_faces_cons, mem_faces_cons, mem_liftFaces] at hq
    change q.2.val none = 0 ∨ q.2.val none = 1 ∨ _ at hq
    rcases hq with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  let liftArg : C(I × Faces L, ↥(s ∪ t)) :=
    ⟨fun q ↦ ⟨(q.1, q.2.val), liftMem q⟩,
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk liftMem⟩
  have hG₀ : ∀ x : Faces L, (G.comp liftArg) (0, x) = F x.val := by
    intro x
    rcases (liftArg (0, x)).property with hs' | ht'
    · exact paste_left (h := hEB) (hs := hs) (ht := ht) hs'
    · have he : (G.comp liftArg) (0, x) = B ⟨(0, x.val), ht'⟩ := paste_right (h := hEB) (hs := hs) (ht := ht) ht'
      exact he.trans (congrArg Subtype.val (Q.apply_zero _))
  obtain ⟨D, _, hD, hDK⟩ := extendFaces L F (G.comp liftArg) hG₀
  have hDK' : ∀ r x, x ∈ Faces (liftFaces K) → D (r, x) ∈ A := by
    apply hDK (liftFaces K) A
    · intro x hx
      exact hK _ _ ((mem_liftFaces _ _).mp hx)
    · intro r x hx
      rcases (liftArg (r, x)).property with hs' | ht'
      · have he : (G.comp liftArg) (r, x) = F x.val := paste_left (h := hEB) (hs := hs) (ht := ht) hs'
        rw [he]
        exact hK _ _ ((mem_liftFaces _ _).mp hx)
      · have he : (G.comp liftArg) (r, x) = B ⟨(r, x.val), ht'⟩ := paste_right (h := hEB) (hs := hs) (ht := ht) ht'
        rw [he]
        exact (Q (qArg ⟨(r, x.val), ht'⟩)).property
  let J : C(I × (I^(Option ι)), X) :=
    D.comp ⟨fun q ↦ (1, adjoin (q.2, q.1)), continuous_const.prodMk
      (adjoin.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
  have endFixed (τ : I) (hτ : τ = 0 ∨ τ = 1) (x : I^(Option ι)) :
      J (τ, x) = H (τ, x) := by
    let y : I^(Option (Option ι)) := adjoin (x, τ)
    have hy : y ∈ Faces L := by
      dsimp only [L]
      rw [mem_faces_cons, mem_faces_cons]
      change τ = 0 ∨ τ = 1 ∨ _
      exact hτ.imp id Or.inl
    have hys : (1, y) ∈ s := hτ
    have he : (G.comp liftArg) (1, ⟨y, hy⟩) = F y := paste_left (h := hEB) (hs := hs) (ht := ht) hys
    exact (hD 1 ⟨y, hy⟩).trans he
  refine ⟨J, endFixed 0 (Or.inl rfl), endFixed 1 (Or.inr rfl), ?_, ?_⟩
  · intro τ x hx
    exact hDK' 1 (adjoin (x, τ)) ((mem_liftFaces _ _).mpr hx)
  · intro τ x hx
    let y := adjoin (x, τ)
    have hyt : (1, y) ∈ t := hx
    have hy : y ∈ Faces L := mem_faces_cons.mpr (Or.inr (mem_faces_cons.mpr
      (Or.inr ((mem_liftFaces _ _).mpr hx))))
    have he : (G.comp liftArg) (1, ⟨y, hy⟩) = B ⟨(1, y), hyt⟩ := paste_right (h := hEB) (hs := hs) (ht := ht) hyt
    exact (hD 1 ⟨y, hy⟩).trans (he.trans (congrArg Subtype.val (Q.apply_one _)))

private def pairHomotopySymm {P Q : SpacePair.{u}} {f g : P ⟶ Q} (H : PairHomotopy f g) :
    PairHomotopy g f :=
  ⟨H.homotopy.symm, fun t x ↦ H.preserves (unitInterval.symm t) x⟩

private def pairHomotopyTrans {P Q : SpacePair.{u}} {f g h : P ⟶ Q}
    (F : PairHomotopy f g) (G : PairHomotopy g h) : PairHomotopy f h where
  homotopy := F.homotopy.trans G.homotopy
  preserves := fun t x ↦ by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact F.preserves _ x
    · exact G.preserves _ x

private theorem relativeLoopHomotopy {n : ℕ} {P : SpacePair.{u}} {a : P.sub}
    {g g' : RelativeLoop n a} (F : C(I × (I^(Option (Fin (n + 1)))), P.space))
    (h₀ : ∀ x, F (0, x) = (relativeDisk g).map (toPrism x))
    (h₁ : ∀ x, F (1, x) = (relativeDisk g').map (toPrism x))
    (hB : ∀ t x, x ∈ Faces (prismBoundary (n + 1)) → F (t, x) ∈ P.subspace)
    (hH : ∀ t x, x ∈ Faces (horn (baseFaces (n + 1))) → F (t, x) = a.val) :
    GenLoop.Homotopic g g' := by
  let b : C(I × (I^(Fin (n + 1))), P.sub) :=
    ⟨fun p ↦ ⟨F (p.1, adjoin (p.2, 0)), hB p.1 _ (mem_faces_cons.mpr (Or.inl rfl))⟩,
      (F.continuous.comp (continuous_fst.prodMk (adjoin.continuous.comp
        (continuous_snd.prodMk continuous_const)))).subtype_mk _⟩
  let J : C(I × (I^(Fin (n + 1))), C(I, P.space)) :=
    (F.comp ⟨fun q : (I × (I^(Fin (n + 1)))) × I ↦ (q.1.1, adjoin (q.1.2, q.2)),
      (continuous_fst.comp continuous_fst).prodMk (adjoin.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩).curry
  let U : C(I × (I^(Fin (n + 1))), RelativeFiber a) :=
    ⟨fun p ↦ ⟨(b p, J p), rfl, hH p.1 _ ((mem_horn _ _).mpr (Or.inl rfl))⟩,
      (b.continuous.prodMk J.continuous).subtype_mk _⟩
  have ends (t : I) (l : RelativeLoop n a)
      (ht : ∀ x, F (t, x) = (relativeDisk l).map (toPrism x)) (x : I^(Fin (n + 1))) :
      U (t, x) = l x := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact (ht (adjoin (x, 0))).trans (l x).property.1
    · exact ContinuousMap.ext fun s ↦ ht (adjoin (x, s))
  refine ⟨{ toHomotopy := ⟨U, ends 0 g h₀, ends 1 g' h₁⟩
            prop' := ?_ }⟩
  intro t x hx
  change U (t, x) = g x
  rw [GenLoop.boundary g _ hx]
  have he (s : I) : F (t, adjoin (x, s)) = a.val :=
    hH t _ ((mem_horn _ _).mpr (Or.inr (mem_baseFaces.mpr hx)))
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (he 0)) (ContinuousMap.ext he)

private theorem relativeDisk_unique {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    {a : P.sub} {g g' : RelativeLoop n a}
    (H : PairHomotopy (relativeDisk g) (relativeDisk g')) :
    (Quotient.mk _ g : RelativePi n a) = Quotient.mk _ g' := by
  let F : C(I × (I^(Option (Fin (n + 1)))), P.space) :=
    H.homotopy.toContinuousMap.comp ⟨fun q ↦ (q.1, toPrism q.2),
      continuous_fst.prodMk (toPrism.continuous.comp continuous_snd)⟩
  have hB (t : I) (x : I^(Option (Fin (n + 1)))) (hx : x ∈ Faces (prismBoundary (n + 1))) :
      F (t, x) ∈ P.subspace := H.preserves t ⟨toPrism x, mem_prismBoundary.mp hx⟩
  have hH (t : I) (x : I^(Option (Fin (n + 1))))
      (hx : x ∈ Faces (horn (baseFaces (n + 1)))) : F (t, x) ∈ P.subspace :=
    hB t x (mem_faces_cons.mpr (Or.inr hx))
  obtain ⟨J, h₀, h₁, hJ, hJh⟩ := makeHornStationary _ _ P.subspace a F hH hB
    (fun x hx ↦ (H.homotopy.apply_zero (toPrism x)).trans (relativeDisk_horn g hx))
    (fun x hx ↦ (H.homotopy.apply_one (toPrism x)).trans (relativeDisk_horn g' hx))
  exact Quotient.sound (relativeLoopHomotopy J
    (fun x ↦ (h₀ x).trans (H.homotopy.apply_zero (toPrism x)))
    (fun x ↦ (h₁ x).trans (H.homotopy.apply_one (toPrism x))) hJ hJh)

end Uniqueness

theorem normalizedDiskClass : RelativeDiskHomotopySpec.normalizedDiskClass.{u} := by
  intro n P _ a f
  obtain ⟨g, H, _, _⟩ := normalizeDiskWith a f [] (by simp [liftFaces, Faces])
  refine ⟨Quotient.mk _ g, ⟨g, rfl, ⟨H⟩⟩, ?_⟩
  rintro q ⟨g', rfl, ⟨H'⟩⟩
  exact relativeDisk_unique (pairHomotopyTrans (pairHomotopySymm H') H)

theorem prismDiskClass_spec : RelativeDiskHomotopySpec.prismDiskClass_spec.{u} := by
  intro n P _ a f
  have h := (normalizedDiskClass a f).exists
  unfold RelativeDiskHomotopySpec.prismDiskClass
  rw [dite_eq_left h]
  exact h.choose_spec

private theorem prismDiskClass_eq_of_represents {n : ℕ} {P : SpacePair.{u}}
    [SimplyConnectedSpace P.sub] {a : P.sub} {f : prismPair.{u} (n + 1) ⟶ P}
    {q : RelativePi n a} (hq : Represents f q) : prismDiskClass a f = q :=
  (normalizedDiskClass a f).unique (prismDiskClass_spec a f) hq

theorem prismDiskClass_homotopy : RelativeDiskHomotopySpec.prismDiskClass_homotopy.{u} := by
  intro n P _ a f g H
  obtain ⟨l, hl, ⟨J⟩⟩ := prismDiskClass_spec a g
  exact prismDiskClass_eq_of_represents ⟨l, hl, ⟨pairHomotopyTrans H J⟩⟩

theorem prismDiskClass_relativeDisk : RelativeDiskHomotopySpec.prismDiskClass_relativeDisk.{u} := by
  intro n P _ a g
  exact prismDiskClass_eq_of_represents ⟨g, rfl,
    ⟨⟨TopCat.Homotopy.refl _, fun _ x ↦ (relativeDisk g).mapsTo x.property⟩⟩⟩


theorem prismDiskClass_trivial : RelativeDiskHomotopySpec.prismDiskClass_trivial.{u} := by
  intro n P _ a f hf
  let b : C(I^(Option (Fin (n + 1))), P.sub) :=
    ⟨fun x ↦ ⟨f.map (toPrism x), hf _⟩,
      (f.map.hom.continuous.comp toPrism.continuous).subtype_mk _⟩
  let e : I^(Option (Fin (n + 1))) := fun _ ↦ 1
  let p : Path (b e) a := PathConnectedSpace.somePath _ _
  let H : b.Homotopy (ContinuousMap.const _ (b e)) :=
    ⟨b.comp hornMotion, fun x ↦ congrArg b (hornMotion_zero x),
      fun x ↦ congrArg b (hornMotion_one x)⟩
  let J : (ContinuousMap.const (I^(Option (Fin (n + 1)))) (b e)).Homotopy
      (ContinuousMap.const _ a) :=
    ⟨p.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩, fun _ ↦ p.source, fun _ ↦ p.target⟩
  let F : C(I × (I^(Option (Fin (n + 1)))), P.space) :=
    ⟨fun x ↦ (H.trans J x).val, continuous_subtype_val.comp (H.trans J).continuous⟩
  let g : RelativeLoop n a := GenLoop.const
  have h : PairHomotopy f (relativeDisk g) :=
    diskHomotopy F (fun x ↦ congrArg Subtype.val ((H.trans J).apply_zero x))
      (fun x ↦ congrArg Subtype.val ((H.trans J).apply_one x))
      (fun t x _ ↦ (H.trans J (t, x)).property)
  exact (prismDiskClass_homotopy a h).trans
    ((prismDiskClass_relativeDisk a g).trans HomotopyGroup.one_def.symm)

section Reparametrization

private def mapCoordinate {k : ℕ} (i : Fin k) (m : C(I, I)) :
    C((prismPair.{u} k).space, (prismPair.{u} k).space) :=
  ⟨fun z ↦ ULift.up (Function.update z.down.1 i (m (z.down.1 i)), z.down.2), by
    have h : Continuous (ULift.down : (prismPair.{u} k).space → (I^Fin k) × I) :=
      Homeomorph.ulift.continuous
    have h' := continuous_fst.comp h
    apply Homeomorph.ulift.symm.continuous.comp
    exact ((continuous_update i).comp
      (h'.prodMk (m.continuous.comp ((continuous_apply i).comp h')))).prodMk
      (continuous_snd.comp h)⟩

private def reparametrize {k : ℕ} {P : SpacePair.{u}} (f : prismPair.{u} k ⟶ P)
    (m : C((prismPair.{u} k).space, (prismPair.{u} k).space))
    (hm : ∀ z ∈ (prismPair.{u} k).subspace, f.map (m z) ∈ P.subspace) :
    prismPair.{u} k ⟶ P :=
  ⟨TopCat.ofHom (f.map.hom.comp m), hm⟩

private def reparametrizeHomotopy {k : ℕ} {P : SpacePair.{u}} {f g : prismPair.{u} k ⟶ P}
    (H : PairHomotopy f g) (m : C((prismPair.{u} k).space, (prismPair.{u} k).space))
    (hf) (hg)
    (hm : ∀ t z, z ∈ (prismPair.{u} k).subspace → H.homotopy (t, m z) ∈ P.subspace) :
    PairHomotopy (reparametrize f m hf) (reparametrize g m hg) where
  homotopy :=
    { toFun := fun p ↦ H.homotopy (p.1, m p.2)
      continuous_toFun := H.homotopy.continuous.comp (continuous_fst.prodMk
        (m.continuous.comp continuous_snd))
      map_zero_left := fun x ↦ H.homotopy.apply_zero (m x)
      map_one_left := fun x ↦ H.homotopy.apply_one (m x) }
  preserves := fun t x ↦ hm t x.val x.property

private theorem reflection_boundary {k : ℕ} (i : Fin k) {z : (prismPair.{u} k).space}
    (hz : z ∈ (prismPair.{u} k).subspace) : reflectedPrism i z ∈ (prismPair.{u} k).subspace := by
  change z.down.1 ∈ Cube.boundary (Fin k) ∨ z.down.2 = 0 ∨ z.down.2 = 1 at hz
  change Function.update z.down.1 i (unitInterval.symm (z.down.1 i)) ∈ Cube.boundary (Fin k) ∨
    z.down.2 = 0 ∨ z.down.2 = 1
  rcases hz with ⟨j, hj⟩ | hz
  · left
    refine ⟨j, ?_⟩
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      rcases hj with hj | hj
      · right; rw [hj]; exact unitInterval.symm_zero
      · left; rw [hj]; exact unitInterval.symm_one
    · rwa [Function.update_of_ne h]
  · exact Or.inr hz

theorem prismDiskClass_reflection : RelativeDiskHomotopySpec.prismDiskClass_reflection.{u} := by
  intro n P _ a f i
  obtain ⟨g, hg, ⟨H⟩⟩ := prismDiskClass_spec a f
  let m := mapCoordinate.{u} i ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  let f' := reparametrize f m (fun _ hz ↦ f.mapsTo (reflection_boundary i hz))
  let g' := reparametrize (relativeDisk g) m
    (fun _ hz ↦ (relativeDisk g).mapsTo (reflection_boundary i hz))
  have he : g' = relativeDisk (GenLoop.symmAt i g) := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    apply TopCat.hom_ext
    ext z
    change (g (Function.update z.down.1 i (unitInterval.symm (z.down.1 i)))).val.2 z.down.2 =
      (GenLoop.symmAt i g z.down.1).val.2 z.down.2
    simp only [GenLoop.symmAt, GenLoop.coe_copy]
    have he : Function.update z.down.1 i (unitInterval.symm (z.down.1 i)) =
        fun j ↦ if j = i then unitInterval.symm (z.down.1 i) else z.down.1 j := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [h]
    rw [he]
  have H' : PairHomotopy f' g' :=
    reparametrizeHomotopy H m _ _ (fun t z hz ↦ H.preserves t ⟨m z, reflection_boundary i hz⟩)
  refine ⟨f', fun _ ↦ rfl, ?_⟩
  rw [prismDiskClass_homotopy a H', he, prismDiskClass_relativeDisk, ← hg]
  exact HomotopyGroup.inv_spec.symm

private theorem continuous_halfInterval (right : Bool) : Continuous (halfInterval right) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.add continuous_const).div_const _

private theorem half_zero_false : halfInterval false 0 = 0 := by
  apply Subtype.ext
  norm_num [halfInterval]

private theorem half_one_true : halfInterval true 1 = 1 := by
  apply Subtype.ext
  norm_num [halfInterval]

private theorem half_one_false : halfInterval false 1 = Level.middle.point := by
  apply Subtype.ext
  norm_num [halfInterval, Level.point]

private theorem half_mid : ((Level.middle.point : I) : ℝ) = 1 / 2 := by
  norm_num [halfInterval, Level.point]

private theorem halfPrism_sides {k : ℕ} (i : Fin k) (r : Bool) {x : I^Fin k}
    (hx : x ∈ Cube.boundary (Fin k)) :
    Function.update x i (halfInterval r (x i)) ∈ Cube.boundary (Fin k) ∨
      (Function.update x i (halfInterval r (x i))) i = Level.middle.point := by
  obtain ⟨j, hj⟩ := hx
  by_cases h : j = i
  · subst j
    rcases hj with hj | hj
    all_goals
      cases r
    · exact Or.inl ⟨i, Or.inl (by rw [Function.update_self, hj, half_zero_false])⟩
    · exact Or.inr (by rw [Function.update_self, hj]; rfl)
    · exact Or.inr (by rw [Function.update_self, hj, half_one_false])
    · exact Or.inl ⟨i, Or.inr (by rw [Function.update_self, hj, half_one_true])⟩
  · exact Or.inl ⟨j, by rwa [Function.update_of_ne h]⟩

private theorem halfPrism_boundary {k : ℕ} (i : Fin k) (r : Bool)
    {z : (prismPair.{u} k).space} (hz : z ∈ (prismPair.{u} k).subspace) :
    halfPrism i r z ∈ (prismPair.{u} k).subspace ∨
      (halfPrism i r z).down.1 i = Level.middle.point := by
  change z.down.1 ∈ Cube.boundary (Fin k) ∨ z.down.2 = 0 ∨ z.down.2 = 1 at hz
  rcases hz with hz | hz
  · exact (halfPrism_sides i r hz).imp Or.inl id
  · exact Or.inl (Or.inr hz)

private theorem mem_seam {k : ℕ} (i : Fin k) (x : I^(Option (Fin k))) :
    x ∈ Faces (liftFaces [(i, .middle)]) ↔ x (some i) = Level.middle.point := by
  rw [mem_liftFaces, mem_faces_cons]
  simp [Faces, separate]

private theorem disk_at_half {n : ℕ} {P : SpacePair.{u}} {a : P.sub} (i : Fin (n + 1))
    (g : RelativeLoop n a)
    (hg : ∀ z : (prismPair.{u} (n + 1)).space, z.down.1 i = Level.middle.point →
      (relativeDisk g).map z = a.val) (r : Bool) :
    ∃ l : RelativeLoop n a, ∀ z, (relativeDisk l).map z = (relativeDisk g).map (halfPrism i r z) := by
  let m := mapCoordinate.{u} i ⟨halfInterval r, continuous_halfInterval r⟩
  let f := reparametrize (relativeDisk g) m (fun z hz ↦ by
    rcases halfPrism_boundary i r hz with h | h
    · exact (relativeDisk g).mapsTo h
    · change (relativeDisk g).map (halfPrism i r z) ∈ P.subspace
      rw [hg _ h]
      exact a.property)
  have hF : ∀ x ∈ Faces (horn (baseFaces (n + 1))), f.map (toPrism x) = a.val := by
    intro x hx
    change (relativeDisk g).map (halfPrism i r (toPrism x)) = a.val
    rcases (mem_horn _ _).mp hx with h | h
    · rw [← toPrism_fromPrism (halfPrism i r (toPrism x))]
      exact relativeDisk_horn g ((mem_horn _ _).mpr (Or.inl h))
    · rcases halfPrism_sides i r (mem_baseFaces.mp h) with h' | h'
      · rw [← toPrism_fromPrism (halfPrism i r (toPrism x))]
        exact relativeDisk_horn g ((mem_horn _ _).mpr (Or.inr (mem_baseFaces.mpr h')))
      · exact hg _ h'
  refine ⟨curryDisk a f hF, fun z ↦ ?_⟩
  rw [relativeDisk_curryDisk]
  rfl

private theorem halfInterval_rescale_left {x : I} (h : (x : ℝ) ≤ 1 / 2) :
    halfInterval false (clamp (2 * x)) = x := by
  rw [clamp, projIcc_of_mem _ ⟨by linarith [x.property.1], by linarith⟩]
  apply Subtype.ext
  change ((2 * (x : ℝ)) + 0) / 2 = x
  ring

private theorem halfInterval_rescale_right {x : I} (h : ¬(x : ℝ) ≤ 1 / 2) :
    halfInterval true (clamp (2 * x - 1)) = x := by
  rw [clamp, projIcc_of_mem _ ⟨by linarith, by linarith [x.property.2]⟩]
  apply Subtype.ext
  change ((2 * (x : ℝ) - 1) + 1) / 2 = x
  ring

private theorem transAt_of_halves {n : ℕ} {P : SpacePair.{u}} {a : P.sub} (i : Fin (n + 1))
    (g l r : RelativeLoop n a)
    (hl : ∀ z, (relativeDisk l).map z = (relativeDisk g).map (halfPrism i false z))
    (hr : ∀ z, (relativeDisk r).map z = (relativeDisk g).map (halfPrism i true z)) :
    GenLoop.transAt i l r = g := by
  apply GenLoop.ext
  intro x
  suffices h : ∀ t, (GenLoop.transAt i l r x).val.2 t = (g x).val.2 t by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (((GenLoop.transAt i l r x).property.1.symm.trans (h 0)).trans
        (g x).property.1)
    · exact ContinuousMap.ext h
  intro t
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with h
  · have he := hl (ULift.up (Function.update x i (clamp (2 * x i)), t))
    change (l (Function.update x i (clamp (2 * x i)))).val.2 t =
      (g (Function.update (Function.update x i (clamp (2 * x i))) i
        (halfInterval false ((Function.update x i (clamp (2 * x i))) i)))).val.2 t at he
    rw [Function.update_self, halfInterval_rescale_left h, Function.update_idem, Function.update_eq_self] at he
    exact he
  · have he := hr (ULift.up (Function.update x i (clamp (2 * x i - 1)), t))
    change (r (Function.update x i (clamp (2 * x i - 1)))).val.2 t =
      (g (Function.update (Function.update x i (clamp (2 * x i - 1))) i
        (halfInterval true ((Function.update x i (clamp (2 * x i - 1))) i)))).val.2 t at he
    rw [Function.update_self, halfInterval_rescale_right h, Function.update_idem, Function.update_eq_self] at he
    exact he

theorem prismDiskClass_cut : RelativeDiskHomotopySpec.prismDiskClass_cut.{u} := by
  intro n P _ a f i hf
  obtain ⟨g, H, hH, hg⟩ := normalizeDiskWith a f [(i, .middle)]
    (fun x hx ↦ hf (toPrism x) (by
      change (x (some i) : ℝ) = _
      rw [(mem_seam i x).mp hx, half_mid]))
  have hg' (z : (prismPair.{u} (n + 1)).space) (hz : z.down.1 i = Level.middle.point) :
      (relativeDisk g).map z = a.val :=
    (congrArg (relativeDisk g).map (toPrism_fromPrism z)).symm.trans
      (hg _ ((mem_seam i _).mpr hz))
  obtain ⟨l, hl⟩ := disk_at_half i g hg' false
  obtain ⟨r, hr⟩ := disk_at_half i g hg' true
  let m (b : Bool) := mapCoordinate.{u} i ⟨halfInterval b, continuous_halfInterval b⟩
  have hA (b : Bool) (t : I) (z : (prismPair.{u} (n + 1)).space)
      (hz : z ∈ (prismPair.{u} (n + 1)).subspace) : H.homotopy (t, m b z) ∈ P.subspace := by
    rcases halfPrism_boundary i b hz with hb | hb
    · exact H.preserves t ⟨m b z, hb⟩
    · have he := hH t (fromPrism (m b z)) ((mem_seam i _).mpr hb)
      rw [toPrism_fromPrism] at he
      exact he
  let restrict (b : Bool) := reparametrize f (m b) (fun z hz ↦ by
    have h := hA b 0 z hz
    rw [H.homotopy.apply_zero] at h
    exact h)
  have hR (b : Bool) (s : RelativeLoop n a)
      (hs : ∀ z, (relativeDisk s).map z = (relativeDisk g).map (halfPrism i b z)) :
      PairHomotopy (restrict b) (relativeDisk s) :=
    { homotopy :=
        { toFun := fun p ↦ H.homotopy (p.1, m b p.2)
          continuous_toFun := H.homotopy.continuous.comp
            (continuous_fst.prodMk ((m b).continuous.comp continuous_snd))
          map_zero_left := fun z ↦ H.homotopy.apply_zero (m b z)
          map_one_left := fun z ↦ (H.homotopy.apply_one (m b z)).trans (hs z).symm }
      preserves := fun t z ↦ hA b t z.val z.property }
  refine ⟨restrict false, restrict true, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  rw [prismDiskClass_homotopy a H, prismDiskClass_homotopy a (hR false l hl),
    prismDiskClass_homotopy a (hR true r hr)]
  rw [prismDiskClass_relativeDisk a g, prismDiskClass_relativeDisk a l,
    prismDiskClass_relativeDisk a r]
  have he := transAt_of_halves i g l r hl hr
  exact (congrArg (fun q : RelativeLoop n a ↦ (Quotient.mk _ q : RelativePi n a)) he).symm.trans
    HomotopyGroup.mul_spec.symm

end Reparametrization

section DegreeTwo

private theorem prismBoundary_iff_cubeBoundary {k : ℕ} {x : I^(Option (Fin k))} :
    x ∈ Faces (prismBoundary k) ↔ x ∈ Cube.boundary (Option (Fin k)) := by
  rw [prismBoundary, mem_faces_cons, mem_horn, mem_baseFaces]
  change (x none = 0 ∨ x none = 1 ∨
    (∃ j : Fin k, x (some j) = 0 ∨ x (some j) = 1)) ↔ _
  constructor
  · rintro (h | h | ⟨j, h⟩)
    · exact ⟨none, Or.inl h⟩
    · exact ⟨none, Or.inr h⟩
    · exact ⟨some j, h⟩
  · rintro ⟨j, h⟩
    cases j with
    | none => exact h.imp id Or.inl
    | some j => exact Or.inr (Or.inr ⟨j, h⟩)

private abbrev AbsoluteLoop {P : SpacePair.{u}} (a : P.sub) :=
  ↥(GenLoop (Option (Fin 1)) P.space a.val)

private def absoluteDisk {P : SpacePair.{u}} {a : P.sub} (g : AbsoluteLoop a) :
    prismPair.{u} 1 ⟶ P :=
  diskOfMap g.val fun x hx ↦ by
    change g x ∈ P.subspace
    rw [GenLoop.boundary g _ (prismBoundary_iff_cubeBoundary.mp hx)]
    exact a.property

private theorem absoluteDisk_horn {P : SpacePair.{u}} {a : P.sub} (g : AbsoluteLoop a)
    (x : I^(Option (Fin 1))) (hx : x ∈ Faces (horn (baseFaces 1))) :
    (absoluteDisk g).map (toPrism x) = a.val := by
  change g (fromPrism (toPrism.{u} x)) = a.val
  rw [fromPrism_toPrism]
  exact GenLoop.boundary g _ (prismBoundary_iff_cubeBoundary.mp (mem_faces_cons.mpr (Or.inr hx)))

private def absoluteToRelative {P : SpacePair.{u}} {a : P.sub} (g : AbsoluteLoop a) :
    RelativeLoop 0 a := curryDisk a (absoluteDisk g) (absoluteDisk_horn g)

private theorem absoluteToRelative_apply {P : SpacePair.{u}} {a : P.sub} (g : AbsoluteLoop a)
    (x : I^Fin 1) (t : I) : (absoluteToRelative g x).val.2 t = g (adjoin (x, t)) := rfl

private theorem absoluteToRelative_homotopic {P : SpacePair.{u}} {a : P.sub}
    {g g' : AbsoluteLoop a} (H : GenLoop.Homotopic g g') :
    GenLoop.Homotopic (absoluteToRelative g) (absoluteToRelative g') := by
  obtain ⟨H⟩ := H
  have hb (s : I) (x : I^(Option (Fin 1))) (hx : x ∈ Faces (prismBoundary 1)) :
      H (s, x) = a.val :=
    (H.eq_fst s (prismBoundary_iff_cubeBoundary.mp hx)).trans
      (GenLoop.boundary g _ (prismBoundary_iff_cubeBoundary.mp hx))
  apply relativeLoopHomotopy H.toHomotopy.toContinuousMap
  · intro x
    rw [absoluteToRelative, relativeDisk_curryDisk]
    change H (0, x) = g (fromPrism (toPrism.{u} x))
    rw [fromPrism_toPrism]
    exact H.apply_zero x
  · intro x
    rw [absoluteToRelative, relativeDisk_curryDisk]
    change H (1, x) = g' (fromPrism (toPrism.{u} x))
    rw [fromPrism_toPrism]
    exact H.apply_one x
  · intro s x hx
    change H (s, x) ∈ P.subspace
    rw [hb s x hx]
    exact a.property
  · exact fun s x hx ↦ hb s x (mem_faces_cons.mpr (Or.inr hx))

private theorem adjoin_update {ι : Type v} [DecidableEq ι] (x : I^ι) (t c : I) (i : ι) :
    adjoin (Function.update x i c, t) = Function.update (adjoin (x, t)) (some i) c := by
  funext j
  cases j with
  | none =>
    change t = Function.update (adjoin (x, t)) (some i) c none
    rw [Function.update_of_ne (show (none : Option ι) ≠ some i from by simp)]
    rfl
  | some j =>
    change Function.update x i c j = Function.update (adjoin (x, t)) (some i) c (some j)
    by_cases h : j = i
    · subst j
      simp
    · rw [Function.update_of_ne h, Function.update_of_ne (fun he ↦ h (Option.some.inj he))]
      rfl

private theorem absoluteToRelative_transAt {P : SpacePair.{u}} {a : P.sub}
    (g g' : AbsoluteLoop a) (i : Fin 1) :
    absoluteToRelative (GenLoop.transAt (some i) g g') =
      GenLoop.transAt i (absoluteToRelative g) (absoluteToRelative g') := by
  apply GenLoop.ext
  intro x
  set p := absoluteToRelative (GenLoop.transAt (some i) g g') x
  set q := GenLoop.transAt i (absoluteToRelative g) (absoluteToRelative g') x
  suffices h : ∀ t, p.val.2 t = q.val.2 t by
    apply Subtype.ext
    exact Prod.ext (Subtype.ext ((p.property.1.symm.trans (h 0)).trans q.property.1))
      (ContinuousMap.ext h)
  intro t
  change (absoluteToRelative (GenLoop.transAt (some i) g g') x).val.2 t =
    (GenLoop.transAt i (absoluteToRelative g) (absoluteToRelative g') x).val.2 t
  rw [absoluteToRelative_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  change (if (x i : ℝ) ≤ 1 / 2 then g _ else g' _) =
    (if (x i : ℝ) ≤ 1 / 2 then absoluteToRelative g _ else absoluteToRelative g' _).val.2 t
  split_ifs <;> (rw [absoluteToRelative_apply, adjoin_update]; rfl)

private theorem cube_one_constant (x : I^Fin 1) : (fun _ : Fin 1 ↦ x 0) = x := by
  funext j
  rw [show j = 0 from Subsingleton.elim j 0]

/-- A normalized square has a based bottom loop in the subspace. Contract
this loop and extend over the square to obtain an absolute representative. -/
private theorem absoluteToRelative_surjective {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (g : RelativeLoop 0 a) :
    ∃ f : AbsoluteLoop a, (Quotient.mk _ (absoluteToRelative f) : RelativePi 0 a) = Quotient.mk _ g := by
  let F : C(I^(Option (Fin 1)), P.space) := (relativeDisk g).map.hom.comp toPrism
  let p : Path a a :=
    ⟨⟨fun t ↦ (g (fun _ ↦ t)).val.1,
      continuous_fst.comp (continuous_subtype_val.comp
        (g.val.continuous.comp (continuous_pi fun _ ↦ continuous_id)))⟩,
      by change (g (fun _ ↦ 0)).val.1 = a; rw [GenLoop.boundary g _ ⟨0, Or.inl rfl⟩]; rfl,
      by change (g (fun _ ↦ 1)).val.1 = a; rw [GenLoop.boundary g _ ⟨0, Or.inr rfl⟩]; rfl⟩
  obtain ⟨Q⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl a)
  let s : Set (I × (I^(Option (Fin 1)))) := {q | q.2 none = 0}
  let t : Set (I × (I^(Option (Fin 1)))) := {q | q.2 ∈ Faces (horn (baseFaces 1))}
  have hs : IsClosed s := isClosed_eq ((continuous_apply none).comp continuous_snd) continuous_const
  have ht : IsClosed t := (isClosed_faces _).preimage continuous_snd
  let B : C(s, P.space) :=
    ⟨fun q ↦ (Q (q.val.1, q.val.2 (some 0))).val, continuous_subtype_val.comp
      (Q.toHomotopy.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_apply (some 0)).comp (continuous_snd.comp continuous_subtype_val))))⟩
  let E : C(t, P.space) := ContinuousMap.const _ a.val
  have hc : ∀ x (hx : x ∈ s) (hy : x ∈ t), B ⟨x, hx⟩ = E ⟨x, hy⟩ := by
    intro x hx hy
    change x.2 none = 0 at hx
    change x.2 ∈ Faces (horn (baseFaces 1)) at hy
    rcases (mem_horn _ _).mp hy with ht | h
    · exact (zero_ne_one (hx.symm.trans ht)).elim
    · obtain ⟨j, hj⟩ := mem_baseFaces.mp h
      have he : j = 0 := Subsingleton.elim _ _
      subst j
      change x.2 (some 0) = 0 ∨ x.2 (some 0) = 1 at hj
      change (Q (x.1, x.2 (some 0))).val = a.val
      rcases hj with hj | hj
      · rw [hj, Q.source]
      · rw [hj, Q.target]
  let G := paste hs ht B E hc
  let D : C(I × Faces (prismBoundary 1), ↥(s ∪ t)) :=
    ⟨fun x ↦ ⟨(x.1, x.2.val), mem_faces_cons.mp x.2.property⟩,
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hB₀ (x : Faces (prismBoundary 1)) : (G.comp D) (0, x) = F x.val := by
    rcases (D (0, x)).property with hl | hr
    · have he : (G.comp D) (0, x) = B ⟨(0, x.val), hl⟩ := paste_left (h := hc) (hs := hs) (ht := ht) hl
      rw [he]
      change x.val none = 0 at hl
      change (Q (0, x.val (some 0))).val = (g (separate x.val).1).val.2 (x.val none)
      rw [Q.apply_zero, hl, (g (separate x.val).1).property.1]
      change (g (fun _ ↦ (separate x.val).1 0)).val.1.val = (g (separate x.val).1).val.1.val
      rw [cube_one_constant]
    · have he : (G.comp D) (0, x) = E ⟨(0, x.val), hr⟩ := paste_right (h := hc) (hs := hs) (ht := ht) hr
      exact he.trans (relativeDisk_horn g hr).symm
  obtain ⟨H, h₀, hHd, _⟩ := extendFaces (prismBoundary 1) F (G.comp D) hB₀
  have hA (s : I) (x : I^(Option (Fin 1))) (hx : x ∈ Faces (prismBoundary 1)) :
      H (s, x) ∈ P.subspace := by
    rw [hHd s ⟨x, hx⟩]
    rcases (D (s, ⟨x, hx⟩)).property with hl | hr
    · have he : (G.comp D) (s, ⟨x, hx⟩) = B ⟨(s, x), hl⟩ := paste_left (h := hc) (hs := hs) (ht := ht) hl
      exact he.symm ▸ (Q (s, x (some 0))).property
    · have he : (G.comp D) (s, ⟨x, hx⟩) = E ⟨(s, x), hr⟩ := paste_right (h := hc) (hs := hs) (ht := ht) hr
      exact he.symm ▸ a.property
  have hH (s : I) (x : I^(Option (Fin 1))) (hx : x ∈ Faces (horn (baseFaces 1))) :
      H (s, x) = a.val := by
    let y : Faces (prismBoundary 1) := ⟨x, mem_faces_cons.mpr (Or.inr hx)⟩
    have hxt : (D (s, y)).val ∈ t := hx
    have he : (G.comp D) (s, y) = E ⟨(s, x), hxt⟩ :=
      paste_right (h := hc) (hs := hs) (ht := ht) hxt
    exact (hHd s y).trans he
  let f : AbsoluteLoop a :=
    ⟨H.comp ⟨fun x ↦ (1, x), continuous_const.prodMk continuous_id⟩, by
      intro x hx
      let y := (⟨x, prismBoundary_iff_cubeBoundary.mpr hx⟩ : Faces (prismBoundary 1))
      rcases (D (1, y)).property with hl | hr
      · have he : (G.comp D) (1, y) = B ⟨(1, x), hl⟩ := paste_left (h := hc) (hs := hs) (ht := ht) hl
        exact (hHd 1 y).trans (he.trans (congrArg Subtype.val (Q.apply_one _)))
      · exact hH 1 x hr⟩
  refine ⟨f, (Quotient.sound (relativeLoopHomotopy H h₀ ?_ hA hH)).symm⟩
  intro x
  rw [absoluteToRelative, relativeDisk_curryDisk]
  change H (1, x) = f (fromPrism (toPrism.{u} x))
  rw [fromPrism_toPrism]
  rfl

private abbrev AbsolutePiTwo {P : SpacePair.{u}} (a : P.sub) :=
  HomotopyGroup (Option (Fin 1)) P.space a.val

private def degreeTwoClass {P : SpacePair.{u}} (a : P.sub) :
    AbsolutePiTwo a → RelativePi 0 a :=
  Quotient.lift (fun g : AbsoluteLoop a ↦ Quotient.mk _ (absoluteToRelative g))
    (fun _ _ h ↦ Quotient.sound (absoluteToRelative_homotopic h))

private def degreeTwoMap {P : SpacePair.{u}} (a : P.sub) :
    AbsolutePiTwo a →* RelativePi 0 a where
  toFun := degreeTwoClass a
  map_one' := by
    change (Quotient.mk _ (absoluteToRelative (GenLoop.const : AbsoluteLoop a)) : RelativePi 0 a) =
      Quotient.mk _ GenLoop.const
    rfl
  map_mul' := by
    intro x y
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    obtain ⟨q, rfl⟩ := Quotient.exists_rep y
    let x' : AbsolutePiTwo a := Quotient.mk _ p
    let y' : AbsolutePiTwo a := Quotient.mk _ q
    let p' : RelativePi 0 a := Quotient.mk _ (absoluteToRelative p)
    let q' : RelativePi 0 a := Quotient.mk _ (absoluteToRelative q)
    have h : x' * y' = (Quotient.mk _ (GenLoop.transAt (some 0) q p) : AbsolutePiTwo a) :=
      HomotopyGroup.mul_spec
    have h' : p' * q' = (Quotient.mk _
        (GenLoop.transAt (0 : Fin 1) (absoluteToRelative q) (absoluteToRelative p)) : RelativePi 0 a) :=
      HomotopyGroup.mul_spec
    change degreeTwoClass a (x' * y') = p' * q'
    rw [h, h']
    change (Quotient.mk _ (absoluteToRelative (GenLoop.transAt (some 0) q p)) : RelativePi 0 a) =
      Quotient.mk _ (GenLoop.transAt 0 (absoluteToRelative q) (absoluteToRelative p))
    rw [absoluteToRelative_transAt]

theorem relativePi_mul_comm : RelativeDiskHomotopySpec.relativePi_mul_comm.{u} := by
  intro n P _ a p q
  cases n with
  | zero =>
    obtain ⟨p, rfl⟩ := Quotient.exists_rep p
    obtain ⟨q, rfl⟩ := Quotient.exists_rep q
    obtain ⟨f, hf⟩ := absoluteToRelative_surjective a p
    obtain ⟨g, hg⟩ := absoluteToRelative_surjective a q
    let f' : HomotopyGroup (Option (Fin 1)) P.space a.val := Quotient.mk _ f
    let g' : HomotopyGroup (Option (Fin 1)) P.space a.val := Quotient.mk _ g
    change (degreeTwoMap a f') = _ at hf
    change (degreeTwoMap a g') = _ at hg
    rw [← hf, ← hg, ← map_mul, ← map_mul, mul_comm f' g']
  | succ n => exact mul_comm p q

end DegreeTwo

end KTheoryFoundations.Topology.RelativeDiskHomotopy
