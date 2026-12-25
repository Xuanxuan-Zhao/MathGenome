import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MonotoneInterval
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.MonotoneContinuity

namespace JointGeometry.GEO13

open FirstOrder Set Filter Topology Specs.JointGeometry.GEO13_MonotoneInterval

set_option linter.style.haveILetI false
universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

open private dCongr dPull dAnd dNot dImp dEx dAll dLt dLe dScalarSection
  dIio from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

private abbrev Pred {ι : Type*} (E : Expansion F) (P : (ι → F) → Prop) :=
  Definable E {x | P x}

private abbrev GraphDefinable (E : Expansion F) (s : Set F) (f : F → F) :=
  Pred E (fun z : Fin 2 → F => z 0 ∈ s ∧ f (z 0) = z 1)

private theorem dExists {ι : Type*} {P : (ι → F) → F → Prop}
    (h : Pred E (fun z : ι ⊕ Fin 1 → F => P (z ∘ Sum.inl) (z (Sum.inr 0)))) :
    Pred E (fun x => ∃ t, P x t) := by
  apply dCongr (dEx h)
  intro x
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨fun _ => t, ht⟩
  · rintro ⟨y, hy⟩
    exact ⟨y 0, hy⟩

private theorem dForall {ι : Type*} {P : (ι → F) → F → Prop}
    (h : Pred E (fun z : ι ⊕ Fin 1 → F => P (z ∘ Sum.inl) (z (Sum.inr 0)))) :
    Pred E (fun x => ∀ t, P x t) := by
  apply dCongr (dAll h)
  intro x
  constructor
  · exact fun hx y => hx (y 0)
  · exact fun hx t => hx (fun _ => t)

private theorem dMember {ι : Type*} {s : Set F} (hs : Definable₁ E s) (j : ι) :
    Pred E (fun z => z j ∈ s) :=
  dPull hs (fun _ : Fin 1 => j)

private theorem dIoi' (E : Expansion F) (a : F) : Definable₁ E (Ioi a) :=
  dScalarSection (dLt (Sum.inr 0) (Sum.inl 0)) a

private theorem dIoo' (E : Expansion F) (a b : F) : Definable₁ E (Ioo a b) :=
  dAnd (dIoi' E a) (dIio E b)

private theorem dGraphAt {ι : Type*} {s : Set F} {f : F → F}
    (h : GraphDefinable E s f) (i j : ι) :
    Pred E (fun z => z i ∈ s ∧ f (z i) = z j) :=
  dPull h (![i,j] : Fin 2 → ι)

private theorem dEval {ι : Type*} {s : Set F} {f : F → F}
    (h : GraphDefinable E s f) (i : ι) {P : (ι → F) → F → Prop}
    (hp : Pred E (fun z : ι ⊕ Fin 1 → F => P (z ∘ Sum.inl) (z (Sum.inr 0)))) :
    Pred E (fun z => z i ∈ s ∧ P z (f (z i))) := by
  refine dCongr (dExists (P := fun z t => (z i ∈ s ∧ f (z i) = t) ∧ P z t)
    (dAnd (dGraphAt h (Sum.inl i) (Sum.inr 0)) hp)) ?_
  intro z
  constructor
  · rintro ⟨hz, hp⟩
    exact ⟨_, ⟨hz, rfl⟩, hp⟩
  · rintro ⟨_, ⟨hz, rfl⟩, hp⟩
    exact ⟨hz, hp⟩

private theorem dGraphDomain {s : Set F} {f : F → F}
    (h : GraphDefinable E s f) : Definable₁ E s := by
  refine dCongr (dExists (P := fun z : Fin 1 → F => fun t => z 0 ∈ s ∧ f (z 0) = t)
    (dGraphAt h (Sum.inl 0) (Sum.inr 0))) ?_
  simp

private theorem dGraphImage {s : Set F} {f : F → F}
    (h : GraphDefinable E s f) : Definable₁ E (f '' s) :=
  dExists (P := fun z : Fin 1 → F => fun t => t ∈ s ∧ f t = z 0)
    (dGraphAt h (Sum.inr 0) (Sum.inl 0))

private theorem dGraphRestrict {s t : Set F} {f : F → F}
    (h : GraphDefinable E s f) (ht : Definable₁ E t) (hst : t ⊆ s) :
    GraphDefinable E t f := by
  refine dCongr (dAnd (dMember ht (0 : Fin 2)) h) ?_
  exact fun _ => ⟨fun hz => ⟨hz.1, hst hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩

private theorem dFiber {s : Set F} {f : F → F}
    (h : GraphDefinable E s f) (y : F) : Definable₁ E {x ∈ s | f x = y} :=
  dScalarSection (dGraphAt h (Sum.inl 0) (Sum.inr 0)) y

private theorem infinite_has_interval (ho : IsOMinimal E) {s : Set F}
    (hs : Definable₁ E s) (hi : s.Infinite) :
    ∃ a b : F, a < b ∧ Ioo a b ⊆ s := by
  classical
  obtain ⟨pts, intervals, he⟩ := ho s hs
  by_contra! hn
  apply hi
  apply pts.finite_toSet.subset
  rw [he]
  intro x hx
  rcases hx with hx | hx
  · exact hx
  · simp only [mem_iUnion] at hx
    obtain ⟨⟨a, b⟩, hp, hab⟩ := hx
    obtain ⟨l, hl, hr⟩ : ∃ l : F, a < (l : WithBot F) ∧ l < x := by
      cases a with
      | bot => obtain ⟨l, hl⟩ := exists_lt x; exact ⟨l, WithBot.bot_lt_coe _, hl⟩
      | coe a =>
        obtain ⟨l, h₁, h₂⟩ := exists_between (WithBot.coe_lt_coe.mp hab.1)
        exact ⟨l, WithBot.coe_lt_coe.mpr h₁, h₂⟩
    exfalso
    refine hn l x hr (fun t ht => ?_)
    rw [he]
    exact Or.inr (mem_iUnion.2 ⟨(a, b), mem_iUnion.2
      ⟨hp, hl.trans (WithBot.coe_lt_coe.mpr ht.1),
        (WithTop.coe_lt_coe.mpr ht.2).trans hab.2⟩⟩)

/-- A finite union of definable subsets covering an interval has a member
containing a nonempty open subinterval. -/
private theorem cover_has_interval {κ : Type*} [Finite κ] (ho : IsOMinimal E)
    {a b : F} (hab : a < b) {s : κ → Set F} (hs : ∀ i, Definable₁ E (s i))
    (hc : Ioo a b ⊆ ⋃ i, s i) :
    ∃ i c d, (c : F) < d ∧ Ioo c d ⊆ s i := by
  classical
  by_contra! hn
  have hfin (i : κ) : (s i).Finite :=
    not_infinite.mp fun hi => by
      obtain ⟨c, d, hcd, hsub⟩ := infinite_has_interval ho (hs i) hi
      exact hn i c d hcd hsub
  exact (Ioo_infinite hab) ((finite_iUnion hfin).subset hc)


private theorem dLeastFiber {s : Set F} {f : F → F} (h : GraphDefinable E s f) :
    Definable₁ E {x ∈ s | ∀ t ∈ s, f t = f x → x ≤ t} :=
  dEval h 0 (P := fun x y => ∀ t ∈ s, f t = y → x 0 ≤ t)
    (dForall (P := fun z t => (t ∈ s ∧ f t = z (Sum.inr 0)) → z (Sum.inl 0) ≤ t)
      (dImp (dGraphAt h (Sum.inr 0) (Sum.inl (Sum.inr 0)))
        (dLe (Sum.inl (Sum.inl 0)) (Sum.inr 0)))
      |> fun hf => dCongr hf fun _ => forall_congr' fun _ => and_imp.symm)

private theorem const_or_injective_interval (ho : IsOMinimal E) {s : Set F} {f : F → F}
    (h : GraphDefinable E s f) (hi : s.Infinite) :
    ∃ c d, c < d ∧ Ioo c d ⊆ s ∧
      ((∃ y : F, ∀ x ∈ Ioo c d, f x = y) ∨ (Ioo c d).InjOn f) := by
  classical
  by_cases hc : ∃ c d, c < d ∧ Ioo c d ⊆ s ∧ ∃ y : F, ∀ x ∈ Ioo c d, f x = y
  · obtain ⟨c, d, hcd, hsub, hy⟩ := hc
    exact ⟨c, d, hcd, hsub, Or.inl hy⟩
  have hfiber (y : F) : {x ∈ s | f x = y}.Finite := by
    apply not_infinite.mp
    intro hfin
    obtain ⟨c, d, hcd, hsub⟩ := infinite_has_interval ho (dFiber h y) hfin
    exact hc ⟨c, d, hcd, fun x hx => (hsub hx).1, y, fun x hx => (hsub hx).2⟩
  let L := {x ∈ s | ∀ t ∈ s, f t = f x → x ≤ t}
  have himage : f '' s ⊆ f '' L := by
    rintro y ⟨x, hx, rfl⟩
    let A := {t ∈ s | f t = f x}
    let B := (hfiber (f x)).toFinset
    have hB : B.Nonempty := ⟨x, by simp [B, hx]⟩
    let m := B.min' hB
    have hm : m ∈ A := by simpa [B, A, m] using B.min'_mem hB
    refine ⟨m, ⟨hm.1, fun t ht he => B.min'_le t ?_⟩, hm.2⟩
    have htA : t ∈ A := ⟨ht, he.trans hm.2⟩
    simpa [B, A] using htA
  have hL : L.Infinite := fun hfin =>
    hi (Set.Finite.of_finite_fibers f ((hfin.image f).subset himage) fun y _ => hfiber y)
  obtain ⟨c, d, hcd, hsub⟩ := infinite_has_interval ho (dLeastFiber h) hL
  exact ⟨c, d, hcd, fun x hx => (hsub hx).1, Or.inr (fun x hx y hy he =>
    le_antisymm ((hsub hx).2 y (hsub hy).1 he.symm) ((hsub hy).2 x (hsub hx).1 he))⟩

private theorem dNeg {ι : Type*} (i j : ι) : Pred E (fun z => z i = -z j) := by
  letI := E.interpretation
  letI := orderedRingStructure F
  have h : (∅ : Set F).Definable orderedRingLanguage {z : ι → F | z i = -z j} := by
    apply (Set.empty_definable_iff).2
    let t : orderedRingLanguage.Term ι :=
      Language.Functions.apply₁ (L := orderedRingLanguage) (Sum.inl Ring.negFunc) (.var j)
    refine ⟨(Language.Term.var i).equal t, ?_⟩
    rfl
  letI : E.inclusion.IsExpansionOn F := E.preserves
  exact (h.map_expansion E.inclusion).mono (empty_subset _)

private theorem dGraphNeg {s : Set F} {f : F → F}
    (h : GraphDefinable E s f) : GraphDefinable E s (fun x => -f x) :=
  dEval h 0 (P := fun z t => t = -z 1) (dNeg (Sum.inr 0) (Sum.inl 1))
    |> fun hg => dCongr hg fun _ => and_congr_right' neg_eq_iff_eq_neg

private theorem dGraphReflect {a b : F} {f : F → F}
    (h : GraphDefinable E (Ioo a b) f) :
    GraphDefinable E (Ioo (-b) (-a)) (fun x => f (-x)) := by
  refine dCongr (dExists (P := fun z : Fin 2 → F => fun t =>
      t = -z 0 ∧ (t ∈ Ioo a b ∧ f t = z 1))
    (dAnd (dNeg (Sum.inr 0) (Sum.inl 0)) (dGraphAt h (Sum.inr 0) (Sum.inl 1)))) ?_
  intro z
  change (-b < z 0 ∧ z 0 < -a) ∧ f (-z 0) = z 1 ↔
    ∃ t, t = -z 0 ∧ ((a < t ∧ t < b) ∧ f t = z 1)
  simp only [exists_eq_left, lt_neg, neg_lt]
  exact and_congr_left' and_comm

private theorem dGraphLt {ι : Type*} {s : Set F} {f : F → F}
    (h : GraphDefinable E s f) (i j : ι) :
    Pred E (fun z => z i ∈ s ∧ z j ∈ s ∧ f (z i) < f (z j)) :=
  dEval h i (P := fun z p => z j ∈ s ∧ p < f (z j))
    (dEval h (Sum.inl j) (P := fun z q => z (Sum.inr 0) < q)
      (dLt (Sum.inl (Sum.inr 0)) (Sum.inr 0)))

section OrderTopology

local instance : TopologicalSpace F := Preorder.topology F
local instance : OrderTopology F := ⟨rfl⟩

private def Stable {α : Type*} (l : Filter α) (s : Set α) : Prop :=
  s ∈ l ∨ sᶜ ∈ l

private theorem Stable.union {α : Type*} {l : Filter α} {s t : Set α}
    (hs : Stable l s) (ht : Stable l t) : Stable l (s ∪ t) := by
  rcases hs with hs | hs
  · exact Or.inl (mem_of_superset hs subset_union_left)
  rcases ht with ht | ht
  · exact Or.inl (mem_of_superset ht subset_union_right)
  exact Or.inr (by rw [compl_union]; exact inter_mem hs ht)

private theorem Stable.inter {α : Type*} {l : Filter α} {s t : Set α}
    (hs : Stable l s) (ht : Stable l t) : Stable l (s ∩ t) := by
  rcases hs with hs | hs
  · rcases ht with ht | ht
    · exact Or.inl (inter_mem hs ht)
    · exact Or.inr (mem_of_superset ht (compl_subset_compl.mpr inter_subset_right))
  exact Or.inr (mem_of_superset hs (compl_subset_compl.mpr inter_subset_left))

private theorem stable_biUnion {α κ : Type*} {l : Filter α} (s : Finset κ)
    (t : κ → Set α) (h : ∀ i ∈ s, Stable l (t i)) : Stable l (⋃ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Stable]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self _ _)).union
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem stable_finite {α : Type*} {l : Filter α} (s : Finset α)
    (h : ∀ t, Stable l {t}) : Stable l (s : Set α) := by
  have he : (s : Set α) = ⋃ t ∈ s, ({t} : Set α) := by ext y; simp
  rw [he]
  exact stable_biUnion s _ (fun t _ => h t)

private theorem stable_of_nhds {α : Type*} [TopologicalSpace α] {l : Filter α}
    {x : α} (hl : l ≤ 𝓝 x) {s : Set α} (hs : IsOpen s) (hx : x ∈ s) :
    Stable l s := Or.inl (hl (hs.mem_nhds hx))

private theorem stable_Iio_right {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] (x c : α) : Stable (𝓝[>] x) (Iio c) := by
  by_cases h : x < c
  · exact stable_of_nhds nhdsWithin_le_nhds isOpen_Iio h
  · exact Or.inr (mem_of_superset self_mem_nhdsWithin fun _ hy => not_lt.mpr
      ((le_of_not_gt h).trans (le_of_lt hy)))

private theorem stable_Ioi_right {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] (x c : α) : Stable (𝓝[>] x) (Ioi c) := by
  by_cases h : c ≤ x
  · exact Or.inl (mem_of_superset self_mem_nhdsWithin fun _ hy => h.trans_lt hy)
  · exact Or.inr (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (lt_of_not_ge h)) |>
      fun ht => mem_of_superset ht fun _ hy => not_lt.mpr hy.le)

private theorem stable_singleton_right {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] (x c : α) : Stable (𝓝[>] x) {c} := by
  right
  by_cases h : x = c
  · subst c
    exact mem_of_superset self_mem_nhdsWithin fun _ hy => ne_of_gt hy
  · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds h)

private theorem stable_definable (ho : IsOMinimal E) {s : Set F} (hs : Definable₁ E s)
    {l : Filter F} (hpt : ∀ t, Stable l {t})
    (hl : ∀ t, Stable l (Ioi t)) (hr : ∀ t, Stable l (Iio t)) : Stable l s := by
  obtain ⟨pts, intervals, rfl⟩ := ho s hs
  apply (stable_finite pts hpt).union
  refine stable_biUnion intervals _ ?_
  rintro ⟨a, b⟩ _
  cases a <;> cases b
  · exact Or.inl (by simp [Specs.JointGeometry.GEO13_OMin.openInterval])
  · simpa [Specs.JointGeometry.GEO13_OMin.openInterval, Iio] using hr _
  · simpa [Specs.JointGeometry.GEO13_OMin.openInterval, Ioi] using hl _
  · simpa [Specs.JointGeometry.GEO13_OMin.openInterval, Ioi, Iio, inter_def] using (hl _).inter (hr _)

private theorem stable_right (ho : IsOMinimal E) {s : Set F} (hs : Definable₁ E s) (x : F) :
    Stable (𝓝[>] x) s :=
  stable_definable ho hs (stable_singleton_right x) (stable_Ioi_right x) (stable_Iio_right x)

private theorem stable_left (ho : IsOMinimal E) {s : Set F} (hs : Definable₁ E s) (x : F) :
    Stable (𝓝[<] x) s :=
  stable_definable ho hs (stable_singleton_right (α := Fᵒᵈ) x)
    (stable_Iio_right (α := Fᵒᵈ) x) (stable_Ioi_right (α := Fᵒᵈ) x)


private def signCmp (up : Bool) (f : F → F) (x y : F) : Prop :=
  if up then f x < f y else f y < f x

private def LeftSign (up : Bool) (f : F → F) (x : F) : Prop :=
  ∃ l < x, ∀ y ∈ Ioo l x, signCmp up f x y

private def RightSign (up : Bool) (f : F → F) (x : F) : Prop :=
  ∃ r > x, ∀ y ∈ Ioo x r, signCmp up f x y

private theorem dSignCmp {ι : Type*} {s : Set F} {f : F → F} (h : GraphDefinable E s f)
    (up : Bool) (i j : ι) :
    Pred E (fun z => z i ∈ s ∧ z j ∈ s ∧ signCmp up f (z i) (z j)) := by
  cases up
  · exact dCongr (dGraphLt h j i) fun _ => by simp only [signCmp, Bool.false_eq_true,
      ↓reduceIte, and_left_comm]
  · exact dGraphLt h i j

private def LeftBand (s : Set F) (up : Bool) (f : F → F) (x : F) : Prop :=
  ∃ l < x, ∀ y ∈ Ioo l x, x ∈ s ∧ y ∈ s ∧ signCmp up f x y

private def RightBand (s : Set F) (up : Bool) (f : F → F) (x : F) : Prop :=
  ∃ r > x, ∀ y ∈ Ioo x r, x ∈ s ∧ y ∈ s ∧ signCmp up f x y

private theorem dLeftBand {s : Set F} {f : F → F} (h : GraphDefinable E s f)
    (up : Bool) : Definable₁ E {x | LeftBand s up f x} :=
  dExists (P := fun z l => l < z 0 ∧ ∀ y ∈ Ioo l (z 0),
      z 0 ∈ s ∧ y ∈ s ∧ signCmp up f (z 0) y)
    (dAnd (dLt (Sum.inr 0) (Sum.inl 0))
      (dForall (P := fun z y => y ∈ Ioo (z (Sum.inr 0)) (z (Sum.inl 0)) →
          z (Sum.inl 0) ∈ s ∧ y ∈ s ∧ signCmp up f (z (Sum.inl 0)) y)
        (dImp (dAnd (dLt (Sum.inl (Sum.inr 0)) (Sum.inr 0))
          (dLt (Sum.inr 0) (Sum.inl (Sum.inl 0))))
          (dSignCmp h up (Sum.inl (Sum.inl 0)) (Sum.inr 0)))))

private theorem dRightBand {s : Set F} {f : F → F} (h : GraphDefinable E s f)
    (up : Bool) : Definable₁ E {x | RightBand s up f x} :=
  dExists (P := fun z r => z 0 < r ∧ ∀ y ∈ Ioo (z 0) r,
      z 0 ∈ s ∧ y ∈ s ∧ signCmp up f (z 0) y)
    (dAnd (dLt (Sum.inl 0) (Sum.inr 0))
      (dForall (P := fun z y => y ∈ Ioo (z (Sum.inl 0)) (z (Sum.inr 0)) →
          z (Sum.inl 0) ∈ s ∧ y ∈ s ∧ signCmp up f (z (Sum.inl 0)) y)
        (dImp (dAnd (dLt (Sum.inl (Sum.inl 0)) (Sum.inr 0))
          (dLt (Sum.inr 0) (Sum.inl (Sum.inr 0))))
          (dSignCmp h up (Sum.inl (Sum.inl 0)) (Sum.inr 0)))))

private theorem sign_filter {a b x : F} {f : F → F}
    (hg : GraphDefinable E (Ioo a b) f)
    (hi : (Ioo a b).InjOn f) (hx : x ∈ Ioo a b) {l : Filter F}
    (hs : Ioo a b ∈ l) (hn : {y | x ≠ y} ∈ l)
    (hstable : ∀ s, Definable₁ E s → Stable l s) :
    ∃ up : Bool, {y | x ∈ Ioo a b ∧ y ∈ Ioo a b ∧ signCmp up f x y} ∈ l := by
  let s := {y | x ∈ Ioo a b ∧ y ∈ Ioo a b ∧ f x < f y}
  have hd : Definable₁ E s := dScalarSection (dGraphLt hg (Sum.inr 0) (Sum.inl 0)) x
  rcases hstable s hd with h | h
  · exact ⟨true, h⟩
  · refine ⟨false, mem_of_superset (inter_mem (inter_mem hs hn) h) ?_⟩
    rintro y ⟨⟨hy, hxy⟩, hno⟩
    exact ⟨hx, hy, lt_of_le_of_ne (le_of_not_gt fun ht => hno ⟨hx, hy, ht⟩)
      (fun he => hxy (hi hx hy he.symm))⟩

private theorem signs_interval {a b : F} {f : F → F}
    (ho : IsOMinimal E) (hab : a < b) (hg : GraphDefinable E (Ioo a b) f)
    (hi : (Ioo a b).InjOn f) :
    ∃ (upL upR : Bool) (c d : F), c < d ∧ Ioo c d ⊆ Ioo a b ∧
      ∀ x ∈ Ioo c d, LeftSign upL f x ∧ RightSign upR f x := by
  let S := fun p : Bool × Bool =>
    {x ∈ Ioo a b | LeftBand (Ioo a b) p.1 f x ∧ RightBand (Ioo a b) p.2 f x}
  have hd (p : Bool × Bool) : Definable₁ E (S p) :=
    dAnd (dGraphDomain hg) (dAnd (dLeftBand hg p.1) (dRightBand hg p.2))
  have hcover : Ioo a b ⊆ ⋃ p, S p := by
    intro x hx
    have hleft : {y : F | x ≠ y} ∈ 𝓝[<] x :=
      mem_of_superset self_mem_nhdsWithin fun _ hy => ne_of_gt hy
    have hright : {y : F | x ≠ y} ∈ 𝓝[>] x :=
      mem_of_superset self_mem_nhdsWithin fun _ hy => ne_of_lt hy
    have hs := isOpen_Ioo.mem_nhds hx
    obtain ⟨upL, hL⟩ := sign_filter hg hi hx (nhdsWithin_le_nhds hs) hleft
      (fun _ ht => stable_left ho ht x)
    obtain ⟨upR, hR⟩ := sign_filter hg hi hx (nhdsWithin_le_nhds hs) hright
      (fun _ ht => stable_right ho ht x)
    exact mem_iUnion.2 ⟨(upL, upR), hx, mem_nhdsLT_iff_exists_Ioo_subset.mp hL,
      mem_nhdsGT_iff_exists_Ioo_subset.mp hR⟩
  obtain ⟨⟨upL, upR⟩, c, d, hcd, hsub⟩ := cover_has_interval ho hab hd hcover
  refine ⟨upL, upR, c, d, hcd, fun x hx => (hsub hx).1, ?_⟩
  intro x hx
  obtain ⟨_, ⟨l, hl, hL⟩, r, hr, hR⟩ := hsub hx
  exact ⟨⟨l, hl, fun y hy => (hL y hy).2.2⟩, ⟨r, hr, fun y hy => (hR y hy).2.2⟩⟩


omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem finite_has_last {s : Set F} (hs : s.Finite) (hne : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  classical
  have hfin : hs.toFinset.Nonempty := by simpa using hne
  exact ⟨_, by simpa using hs.toFinset.max'_mem hfin, fun y hy =>
    hs.toFinset.le_max' y (by simpa using hy)⟩

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem infinite_of_no_last {s : Set F} (hne : s.Nonempty)
    (h : ∀ x ∈ s, ∃ y ∈ s, x < y) : s.Infinite := by
  intro hs
  obtain ⟨x, hx, hmax⟩ := finite_has_last hs hne
  obtain ⟨y, hy, hxy⟩ := h x hx
  exact hxy.not_ge (hmax y hy)

private def DownCut (f : F → F) (x : F) : Prop :=
  ∃ l < x, ∃ r > x, ∀ t ∈ Ioo l x, ∀ u ∈ Ioo x r, f u < f t

private def DownBand (s : Set F) (f : F → F) (x : F) : Prop :=
  ∃ l < x, ∃ r > x, ∀ t ∈ Ioo l x, ∀ u ∈ Ioo x r, u ∈ s ∧ t ∈ s ∧ f u < f t

private theorem dDownBand {s : Set F} {f : F → F} (h : GraphDefinable E s f) :
    Definable₁ E {x | DownBand s f x} := by
  refine dExists (P := fun z l => l < z 0 ∧ ∃ r > z 0,
    ∀ t ∈ Ioo l (z 0), ∀ u ∈ Ioo (z 0) r, u ∈ s ∧ t ∈ s ∧ f u < f t) ?_
  refine dAnd (dLt (Sum.inr 0) (Sum.inl 0)) (dExists (P := fun z r =>
    z (Sum.inl 0) < r ∧ ∀ t ∈ Ioo (z (Sum.inr 0)) (z (Sum.inl 0)),
      ∀ u ∈ Ioo (z (Sum.inl 0)) r, u ∈ s ∧ t ∈ s ∧ f u < f t) ?_)
  refine dAnd (dLt (Sum.inl (Sum.inl 0)) (Sum.inr 0)) (dForall (P := fun z t =>
    t ∈ Ioo (z (Sum.inl (Sum.inr 0))) (z (Sum.inl (Sum.inl 0))) →
      ∀ u ∈ Ioo (z (Sum.inl (Sum.inl 0))) (z (Sum.inr 0)),
        u ∈ s ∧ t ∈ s ∧ f u < f t) ?_)
  refine dImp (dAnd (dLt (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inr 0))
    (dLt (Sum.inr 0) (Sum.inl (Sum.inl (Sum.inl 0))))) (dForall (P := fun z u =>
      u ∈ Ioo (z (Sum.inl (Sum.inl (Sum.inl 0)))) (z (Sum.inl (Sum.inr 0))) →
        u ∈ s ∧ z (Sum.inr 0) ∈ s ∧ f u < f (z (Sum.inr 0))) ?_)
  exact dImp (dAnd (dLt (Sum.inl (Sum.inl (Sum.inl (Sum.inl 0)))) (Sum.inr 0))
    (dLt (Sum.inr 0) (Sum.inl (Sum.inl (Sum.inr 0)))))
    (dGraphLt h (Sum.inr 0) (Sum.inl (Sum.inr 0)))

private theorem dRightInterior {s : Set F} (hs : Definable₁ E s) :
    Definable₁ E {x ∈ s | ∃ r > x, Ioo x r ⊆ s} :=
  dAnd hs (dExists (P := fun z r => z 0 < r ∧ Ioo (z 0) r ⊆ s)
    (dAnd (dLt (Sum.inl 0) (Sum.inr 0))
      (dForall (P := fun z t => t ∈ Ioo (z (Sum.inl 0)) (z (Sum.inr 0)) → t ∈ s)
        (dImp (dAnd (dLt (Sum.inl (Sum.inl 0)) (Sum.inr 0))
          (dLt (Sum.inr 0) (Sum.inl (Sum.inr 0)))) (dMember hs (Sum.inr 0))))))

private theorem dNoLaterLower {s : Set F} {f : F → F} (h : GraphDefinable E s f) :
    Definable₁ E {x ∈ s | ¬ ∃ y ∈ s, x < y ∧ f y < f x} := by
  refine dCongr (dAnd (dGraphDomain h)
    (dNot (dExists (P := fun z y => z 0 < y ∧ y ∈ s ∧ z 0 ∈ s ∧ f y < f (z 0))
      (dAnd (dLt (Sum.inl 0) (Sum.inr 0)) (dGraphLt h (Sum.inr 0) (Sum.inl 0)))))) ?_
  intro z
  exact and_congr_right fun hx => not_congr ⟨
    fun ⟨y, hy, hxy, hf⟩ => ⟨y, hxy, hy, hx, hf⟩,
    fun ⟨y, hxy, hy, _, hf⟩ => ⟨y, hy, hxy, hf⟩⟩

/-- If every point is a strict local minimum, a whole subinterval consists
of cuts whose nearby left values exceed their nearby right values. -/
private theorem earlier_down_cut {a b : F} {f : F → F} (ho : IsOMinimal E)
    (hab : a < b) (hg : GraphDefinable E (Ioo a b) f)
    (hmin : ∀ x ∈ Ioo a b, LeftSign true f x ∧ RightSign true f x) :
    ∃ c d, c < d ∧ Ioo c d ⊆ Ioo a b ∧ ∀ x ∈ Ioo c d, DownCut f x := by
  classical
  let S := Ioo a b
  -- A point in the tail after the last element of B has a later, lower value.
  let B := {x ∈ S | ¬ ∃ y ∈ S, x < y ∧ f y < f x}
  have hbfin : B.Finite := by
    apply not_infinite.mp
    intro hbi
    obtain ⟨c, d, hcd, hsub⟩ := infinite_has_interval ho (dNoLaterLower hg) hbi
    obtain ⟨v, hv⟩ := nonempty_Ioo.mpr hcd
    obtain ⟨l, hl, hleft⟩ := (hmin v (hsub hv).1).1
    obtain ⟨u, hu⟩ := exists_between (max_lt hv.1 hl)
    have huc : c < u := (le_max_left _ _).trans_lt hu.1
    have hul : l < u := (le_max_right _ _).trans_lt hu.1
    have huB := hsub ⟨huc, hu.2.trans hv.2⟩
    exact huB.2 ⟨v, (hsub hv).1, hu.2, hleft u ⟨hul, hu.2⟩⟩
  obtain ⟨p, hp, hbound⟩ : ∃ p ∈ S, ∀ x ∈ B, x ≤ p := by
    by_cases hB : B.Nonempty
    · obtain ⟨p, hp, hmax⟩ := finite_has_last hbfin hB
      exact ⟨p, hp.1, hmax⟩
    · obtain ⟨p, hp⟩ := nonempty_Ioo.mpr hab
      exact ⟨p, hp, fun x hx => False.elim (hB ⟨x, hx⟩)⟩
  have hlater (x : F) (hx : x ∈ Ioo p b) : ∃ y ∈ S, x < y ∧ f y < f x := by
    by_contra hn
    exact hx.1.not_ge (hbound x ⟨⟨hp.1.trans hx.1, hx.2⟩, hn⟩)
  let J := {x ∈ Ioo p b | DownBand S f x}
  have hdJ : Definable₁ E J := dAnd (dIoo' E p b) (dDownBand hg)
  have hjump (x : F) (hx : x ∈ Ioo p b) : ∃ v ∈ J, x < v := by
    let C := {y ∈ S | x < y ∧ f y < f x}
    have hxS : x ∈ S := ⟨hp.1.trans hx.1, hx.2⟩
    have hdC : Definable₁ E C := by
      have h := dScalarSection (dAnd (dLt (Sum.inr 0) (Sum.inl (0 : Fin 1)))
        (dGraphLt hg (Sum.inl 0) (Sum.inr 0))) x
      refine dCongr h fun z => ?_
      change (z 0 ∈ S ∧ x < z 0 ∧ f (z 0) < f x) ↔
        x < z 0 ∧ z 0 ∈ S ∧ x ∈ S ∧ f (z 0) < f x
      exact ⟨fun ⟨hy, hxy, hf⟩ => ⟨hxy, hy, hxS, hf⟩,
        fun ⟨hxy, hy, _, hf⟩ => ⟨hy, hxy, hf⟩⟩
    have hiC : C.Infinite := by
      refine infinite_of_no_last ?_ ?_
      · obtain ⟨y, hy, hxy, hfy⟩ := hlater x hx
        exact ⟨y, hy, hxy, hfy⟩
      · intro y hy
        obtain ⟨z, hz, hyz, hfz⟩ := hlater y ⟨hx.1.trans hy.2.1, hy.1.2⟩
        exact ⟨z, ⟨hz, hy.2.1.trans hyz, hfz.trans hy.2.2⟩, hyz⟩
    -- Take the first boundary of an interval of lower values.
    let T := {y ∈ C | ∃ r > y, Ioo y r ⊆ C}
    have hdT : Definable₁ E T := dRightInterior hdC
    have hneT : T.Nonempty := by
      obtain ⟨c, d, hcd, hsub⟩ := infinite_has_interval ho hdC hiC
      obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hcd
      exact ⟨t, hsub ht, d, ht.2, fun y hy => hsub ⟨ht.1.trans hy.1, hy.2⟩⟩
    obtain ⟨r₀, hr₀, hhigh⟩ := (hmin x hxS).2
    have hlow : r₀ ∈ lowerBounds T := by
      intro t ht
      by_contra! hrt
      exact (ht.1.2.2).not_gt (hhigh t ⟨ht.1.2.1, hrt⟩)
    obtain ⟨v, hv⟩ := exists_isGLB_of_definable E ho hdT hneT ⟨r₀, hlow⟩
    have hxv : x < v := hr₀.trans_le (hv.2 hlow)
    have hvb : v < b := (hv.1 hneT.choose_spec).trans_lt hneT.choose_spec.1.1.2
    have hvS : v ∈ S := ⟨hxS.1.trans hxv, hvb⟩
    have hleft : Cᶜ ∈ 𝓝[<] v := by
      rcases stable_left ho hdC v with h | h
      · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
        obtain ⟨t, ht⟩ := exists_between hl
        exact False.elim (ht.2.not_ge (hv.1 (show t ∈ T from
          ⟨hsub ht, v, ht.2, fun y hy => hsub ⟨ht.1.trans hy.1, hy.2⟩⟩)))
      · exact h
    have hright : C ∈ 𝓝[>] v := by
      rcases stable_right ho hdC v with h | h
      · exact h
      · obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
        obtain ⟨t, htT, htr⟩ := (isGLB_lt_iff hv).mp hr
        rcases lt_or_eq_of_le (hv.1 htT) with hvt | hvt
        · exact False.elim (hsub ⟨hvt, htr⟩ htT.1)
        · subst t
          obtain ⟨r', hr', hsub'⟩ := htT.2
          obtain ⟨y, hy⟩ := exists_between (lt_min hr hr')
          exact False.elim (hsub ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
            (hsub' ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩))
    have hxs : S ∩ Ioi x ∈ 𝓝[<] v :=
      nhdsWithin_le_nhds ((isOpen_Ioo.inter isOpen_Ioi).mem_nhds ⟨hvS, hxv⟩)
    obtain ⟨l, hl, hL⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (inter_mem hxs hleft)
    obtain ⟨r, hr, hR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
    refine ⟨v, ⟨⟨hx.1.trans hxv, hvb⟩, l, hl, r, hr, ?_⟩, hxv⟩
    intro t ht u hu
    obtain ⟨⟨htS, hxt⟩, htC⟩ := hL ht
    exact ⟨(hR hu).1, htS, (hR hu).2.2.trans_le
      (le_of_not_gt fun hf => htC ⟨htS, hxt, hf⟩)⟩
  have hiJ : J.Infinite := by
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hp.2
    obtain ⟨v, hv, _⟩ := hjump x hx
    exact infinite_of_no_last ⟨v, hv⟩ fun y hy => hjump y hy.1
  obtain ⟨c, d, hcd, hsub⟩ := infinite_has_interval ho hdJ hiJ
  refine ⟨c, d, hcd, fun x hx => ⟨hp.1.trans (hsub hx).1.1, (hsub hx).1.2⟩, ?_⟩
  intro x hx
  obtain ⟨l, hl, r, hr, h⟩ := (hsub hx).2
  exact ⟨l, hl, r, hr, fun t ht u hu => (h t ht u hu).2.2⟩

omit [IsRealClosed F] in
private theorem neg_mem_reflect {a b x : F} (hx : x ∈ Ioo (-b) (-a)) :
    -x ∈ Ioo a b := ⟨lt_neg.mpr hx.2, neg_lt.mpr hx.1⟩

private theorem no_all_local_minima {a b : F} {f : F → F} (ho : IsOMinimal E)
    (hab : a < b) (hg : GraphDefinable E (Ioo a b) f)
    (hmin : ∀ x ∈ Ioo a b, LeftSign true f x ∧ RightSign true f x) : False := by
  obtain ⟨c, d, hcd, hsub, hdown⟩ := earlier_down_cut ho hab hg hmin
  have hg' := dGraphReflect (dGraphRestrict hg (dIoo' E c d) hsub)
  have hmin' : ∀ x ∈ Ioo (-d) (-c),
      LeftSign true (fun t => f (-t)) x ∧ RightSign true (fun t => f (-t)) x := by
    intro x hx
    obtain ⟨⟨l, hl, hL⟩, r, hr, hR⟩ := hmin (-x) (hsub (neg_mem_reflect hx))
    exact ⟨⟨-r, neg_lt.mpr hr, fun t ht => hR (-t) ⟨neg_lt_neg ht.2, neg_lt.mpr ht.1⟩⟩,
      ⟨-l, lt_neg.mpr hl, fun t ht => hL (-t) ⟨lt_neg.mpr ht.2, neg_lt_neg ht.1⟩⟩⟩
  -- Reflection reverses the direction of the cuts on the new interval.
  obtain ⟨e, g, heg, hsub', hdown'⟩ := earlier_down_cut ho (neg_lt_neg hcd) hg' hmin'
  obtain ⟨y, hy⟩ := nonempty_Ioo.mpr heg
  obtain ⟨l, hl, r, hr, h⟩ := hdown (-y) (neg_mem_reflect (hsub' hy))
  obtain ⟨l', hl', r', hr', h'⟩ := hdown' y hy
  obtain ⟨t, ht⟩ := exists_between (max_lt hl (neg_lt_neg hr'))
  obtain ⟨u, hu⟩ := exists_between (lt_min hr (neg_lt_neg hl'))
  have ht₁ : t ∈ Ioo l (-y) := ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  have hu₁ : u ∈ Ioo (-y) r := ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  have hu₂ : -u ∈ Ioo l' y := ⟨lt_neg.mpr (hu.2.trans_le (min_le_right _ _)),
    neg_lt.mpr hu.1⟩
  have ht₂ : -t ∈ Ioo y r' := ⟨lt_neg.mpr ht.2,
    neg_lt.mpr ((le_max_right _ _).trans_lt ht.1)⟩
  exact (h t ht₁ u hu₁).not_gt (by simpa only [neg_neg] using h' (-u) hu₂ (-t) ht₂)


private theorem strictMono_of_local_signs {a b : F} {f : F → F}
    (ho : IsOMinimal E) (hg : GraphDefinable E (Ioo a b) f)
    (hsigns : ∀ x ∈ Ioo a b, LeftSign false f x ∧ RightSign true f x) :
    StrictMonoOn f (Ioo a b) := by
  intro x hx y hy hxy
  by_contra hbad
  -- A first obstruction would itself have smaller nearby left values.
  let C := {t ∈ Ioo a b | x < t ∧ ¬ f x < f t}
  have hyC : y ∈ C := ⟨hy, hxy, hbad⟩
  have hdC : Definable₁ E C := by
    have h := dScalarSection (dAnd (dMember (dGraphDomain hg) (Sum.inl (0 : Fin 1)))
      (dAnd (dLt (Sum.inr 0) (Sum.inl 0)) (dNot (dGraphLt hg (Sum.inr 0) (Sum.inl 0))))) x
    refine dCongr h fun z => ?_
    change (z 0 ∈ Ioo a b ∧ x < z 0 ∧ ¬ f x < f (z 0)) ↔
      z 0 ∈ Ioo a b ∧ x < z 0 ∧ ¬ (x ∈ Ioo a b ∧ z 0 ∈ Ioo a b ∧ f x < f (z 0))
    exact and_congr_right fun hz => and_congr_right' (by simp only [hx, hz, true_and])
  obtain ⟨r, hr, hR⟩ := (hsigns x hx).2
  have hrC : r ∈ lowerBounds C := by
    intro t ht
    by_contra! hrt
    exact ht.2.2 (hR t ⟨ht.2.1, hrt⟩)
  obtain ⟨v, hv⟩ := exists_isGLB_of_definable E ho hdC ⟨y, hyC⟩ ⟨r, hrC⟩
  have hxv := hr.trans_le (hv.2 hrC)
  have hvI : v ∈ Ioo a b := ⟨hx.1.trans hxv, (hv.1 hyC).trans_lt hy.2⟩
  obtain ⟨l, hl, hL⟩ := (hsigns v hvI).1
  obtain ⟨t, ht⟩ := exists_between (max_lt hxv hl)
  have hxt := (le_max_left _ _).trans_lt ht.1
  have htI : t ∈ Ioo a b := ⟨hx.1.trans hxt, ht.2.trans hvI.2⟩
  have hfx : f x < f t := by
    by_contra hn
    exact ht.2.not_ge (hv.1 (show t ∈ C from ⟨htI, hxt, hn⟩))
  have hfv : f x < f v := hfx.trans (hL t ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩)
  obtain ⟨r', hr', hR'⟩ := (hsigns v hvI).2
  have hr'C : r' ∈ lowerBounds C := by
    intro z hz
    by_contra! hzr
    rcases lt_or_eq_of_le (hv.1 hz) with hvz | hvz
    · exact hz.2.2 (hfv.trans (hR' z ⟨hvz, hzr⟩))
    · exact hz.2.2 (hvz ▸ hfv)
  exact hr'.not_ge (hv.2 hr'C)

private theorem continuous_strictMono_interval {a b : F} {f : F → F}
    (ho : IsOMinimal E) (hab : a < b) (hg : GraphDefinable E (Ioo a b) f)
    (hm : StrictMonoOn f (Ioo a b)) :
    ∃ c d, c < d ∧ Ioo c d ⊆ Ioo a b ∧ ContinuousOn f (Ioo c d) ∧
      StrictMonoOn f (Ioo c d) := by
  -- Inside an interval in the image, monotonicity gives continuity.
  obtain ⟨u, v, huv, hsub⟩ := infinite_has_interval ho (dGraphImage hg)
    ((Ioo_infinite hab).image hm.injOn)
  obtain ⟨p, hp⟩ := exists_between huv
  obtain ⟨q, hq⟩ := exists_between hp.2
  obtain ⟨c, hc, hcp⟩ := hsub hp
  obtain ⟨d, hd, hdq⟩ := hsub ⟨hp.1.trans hq.1, hq.2⟩
  have hcd : c < d := (hm.lt_iff_lt hc hd).1 (hcp.trans_lt (hq.1.trans_le hdq.ge))
  have hs : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hc.1.le hd.2.le
  refine ⟨c, d, hcd, hs, ?_, hm.mono hs⟩
  intro t ht
  have ht' := hs ht
  have hft : f t ∈ Ioo u v := ⟨hp.1.trans (hcp.ge.trans_lt (hm hc ht' ht.1)),
    (hm ht' hd ht.2).trans (hdq.trans_lt hq.2)⟩
  exact (hm.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds ht')
    (mem_of_superset (isOpen_Ioo.mem_nhds hft) hsub)).continuousWithinAt

omit [IsRealClosed F] in
private theorem opposite_signs {f : F → F} {x : F} {upL upR : Bool}
    (h : LeftSign upL f x ∧ RightSign upR f x) :
    LeftSign (!upL) (fun t => -f t) x ∧ RightSign (!upR) (fun t => -f t) x := by
  obtain ⟨⟨l, hl, hL⟩, r, hr, hR⟩ := h
  refine ⟨⟨l, hl, fun y hy => ?_⟩, ⟨r, hr, fun y hy => ?_⟩⟩
  · cases upL <;> exact neg_lt_neg (hL y hy)
  · cases upR <;> exact neg_lt_neg (hR y hy)

omit [IsRealClosed F] in
private theorem interval_infinite {a : WithBot F} {b : WithTop F}
    (h : (openInterval a b).Nonempty) : (openInterval a b).Infinite := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨l, ha, hl⟩ : ∃ l : F, a < (l : WithBot F) ∧ l < x := by
    cases a with
    | bot => obtain ⟨l, hl⟩ := exists_lt x; exact ⟨l, WithBot.bot_lt_coe _, hl⟩
    | coe a =>
      obtain ⟨l, h₁, h₂⟩ := exists_between (WithBot.coe_lt_coe.mp hx.1)
      exact ⟨l, WithBot.coe_lt_coe.mpr h₁, h₂⟩
  exact (Ioo_infinite hl).mono fun t ht => ⟨ha.trans (WithBot.coe_lt_coe.mpr ht.1),
    (WithTop.coe_lt_coe.mpr ht.2).trans hx.2⟩

/-- The local interval step of o-minimal monotonicity. -/
theorem monotone_interval : monotoneIntervalStatement.{u,v,w} := by
  intro F _ _ _ _ E ho a b f hne hg
  obtain ⟨i, j, hij, hsub, hcase⟩ := const_or_injective_interval ho hg (interval_infinite hne)
  rcases hcase with ⟨y, hy⟩ | hinj
  · exact ⟨i, j, hij, hsub, continuousOn_const.congr hy, Or.inl ⟨y, hy⟩⟩
  have hg₀ := dGraphRestrict hg (dIoo' E i j) hsub
  obtain ⟨upL, upR, c, d, hcd, hsub', hsigns⟩ := signs_interval ho hij hg₀ hinj
  have hg₁ := dGraphRestrict hg₀ (dIoo' E c d) hsub'
  have hs : Ioo c d ⊆ openInterval a b := hsub'.trans hsub
  cases upL <;> cases upR
  · exact False.elim (no_all_local_minima ho hcd (dGraphNeg hg₁)
      (fun x hx => opposite_signs (hsigns x hx)))
  · have hm := strictMono_of_local_signs ho hg₁ hsigns
    obtain ⟨l, r, hlr, hsub'', hc, hm⟩ := continuous_strictMono_interval ho hcd hg₁ hm
    exact ⟨l, r, hlr, hsub''.trans hs, hc, Or.inr (Or.inl hm)⟩
  · have hg₂ := dGraphNeg hg₁
    have hm := strictMono_of_local_signs ho hg₂ (fun x hx => opposite_signs (hsigns x hx))
    obtain ⟨l, r, hlr, hsub'', hc, hm⟩ := continuous_strictMono_interval ho hcd hg₂ hm
    let negIso : Fᵒᵈ ≃o F :=
      { toFun := fun x => -(x : F)
        invFun := fun x => -x
        left_inv := neg_neg
        right_inv := neg_neg
        map_rel_iff' := neg_le_neg_iff }
    have hcont : Continuous (fun x : F => -x) := negIso.continuous
    exact ⟨l, r, hlr, hsub''.trans hs, by
      simpa only [Function.comp_def, neg_neg] using hcont.comp_continuousOn hc,
      Or.inr (Or.inr (fun x hx y hy hxy => neg_lt_neg_iff.mp (hm hx hy hxy)))⟩
  · exact False.elim (no_all_local_minima ho hcd hg₁ hsigns)

end OrderTopology
end JointGeometry.GEO13
