import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Choice
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

namespace JointGeometry.GEO13

open Set FirstOrder
open Specs.JointGeometry.GEO13_Choice

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

universe u v w i

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

open private D dCongr dPull dAnd dNot dEx dLt dSingleton dScalarSection
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

local instance : E.language.Structure F := E.interpretation

private theorem dOr {ι : Type*} {P Q : (ι → F) → Prop}
    (hP : D E P) (hQ : D E Q) : D E (fun x => P x ∨ Q x) :=
  Set.Definable.union hP hQ

private theorem dExistsScalar {ι : Type*} {P : (ι → F) → F → Prop}
    (hP : D E (fun z : ι ⊕ Fin 1 → F => P (z ∘ Sum.inl) (z (.inr 0)))) :
    D E (fun x => ∃ y, P x y) := by
  apply dCongr (dEx hP)
  intro x
  simp only [Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩

private theorem dPositive {ι : Type*} (j : ι) : D E (fun z => 0 < z j) :=
  dScalarSection (dLt (.inr 0 : ι ⊕ Fin 1) (.inl j)) 0

private theorem dRingEq {ι : Type*} (t s : Language.ring.Term ι) :
    letI := Ring.compatibleRingOfRing F
    D E (fun z => t.realize z = s.realize z) := by
  letI : Ring.CompatibleRing F := Ring.compatibleRingOfRing F
  letI := orderedRingStructure F
  letI : E.inclusion.IsExpansionOn F := E.preserves
  have h : (∅ : Set F).Definable Language.ring {z | t.realize z = s.realize z} := by
    apply Set.empty_definable_iff.mpr
    exact ⟨t.equal s, by ext z; simp⟩
  exact ((h.map_expansion (Language.LHom.sumInl :
    Language.ring →ᴸ orderedRingLanguage)).map_expansion E.inclusion).mono (empty_subset _)

private theorem dFiber {ι : Type*} {r : Set (ι ⊕ Fin 1 → F)}
    (hr : Definable E r) (p : ι → F) :
    Definable₁ E {t | Sum.elim p (fun _ => t) ∈ r} := by
  change (Set.univ : Set F).Definable E.language _ at hr ⊢
  obtain ⟨φ, rfl⟩ := hr
  let terms : ι ⊕ Fin 1 → (E.language[[ (Set.univ : Set F) ]]).Term (Fin 1) :=
    Sum.elim (fun j => (E.language.con ⟨p j, mem_univ _⟩).term) Language.Term.var
  refine ⟨φ.subst terms, ?_⟩
  ext z
  change φ.Realize (Sum.elim p (fun _ => z 0)) ↔ Language.Formula.Realize (φ.subst terms) z
  simp only [Language.Formula.Realize, Language.BoundedFormula.realize_subst]
  suffices Sum.elim p (fun _ => z 0) = fun j => (terms j).realize z by rw [this]
  funext j
  rcases j with j | j
  · simp [terms]
  · simp [terms, Fin.eq_zero j]

/-- The unary pieces in an o-minimal description have constant membership
on some interval immediately to the right of any specified point. -/
private def StableRight (a : F) (s : Set F) : Prop :=
  ∃ b > a, Ioo a b ⊆ s ∨ Ioo a b ⊆ sᶜ

private theorem stableRight_union {a : F} {s t : Set F}
    (hs : StableRight a s) (ht : StableRight a t) : StableRight a (s ∪ t) := by
  obtain ⟨b, hb, hs⟩ := hs
  obtain ⟨c, hc, ht⟩ := ht
  have hbs : Ioo a (min b c) ⊆ Ioo a b :=
    fun _ hx => ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have hcs : Ioo a (min b c) ⊆ Ioo a c :=
    fun _ hx => ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  refine ⟨min b c, lt_min hb hc, ?_⟩
  rcases hs with hs | hs
  · exact Or.inl (hbs.trans (hs.trans subset_union_left))
  rcases ht with ht | ht
  · exact Or.inl (hcs.trans (ht.trans subset_union_right))
  · exact Or.inr (fun _ hx hy => hy.elim (hs (hbs hx)) (ht (hcs hx)))

private theorem stableRight_finsetUnion {κ : Type*} (a : F) (s : Finset κ)
    (f : κ → Set F) (h : ∀ k ∈ s, StableRight a (f k)) :
    StableRight a (⋃ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨b, hb⟩ := exists_gt a
    exact ⟨b, hb, Or.inr (by simp)⟩
  | insert k s hk ih =>
    rw [Finset.set_biUnion_insert]
    exact stableRight_union (h k (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem stableRight_singleton (a c : F) : StableRight a {c} := by
  by_cases h : a < c
  · exact ⟨c, h, Or.inr (fun x hx he => (ne_of_lt hx.2) he)⟩
  · obtain ⟨b, hb⟩ := exists_gt a
    exact ⟨b, hb, Or.inr (fun x hx he => h (he ▸ hx.1))⟩

private theorem stableRight_interval (a : F) (l : WithBot F) (r : WithTop F) :
    StableRight a (openInterval l r) := by
  have hl : StableRight a {x | l < (x : WithBot F)} := by
    cases l with
    | bot =>
      obtain ⟨b, hb⟩ := exists_gt a
      exact ⟨b, hb, Or.inl (fun x _ => WithBot.bot_lt_coe x)⟩
    | coe l =>
      by_cases h : a < l
      · exact ⟨l, h, Or.inr (fun _ hx h' => (not_lt_of_ge hx.2.le)
          (WithBot.coe_lt_coe.mp h'))⟩
      · obtain ⟨b, hb⟩ := exists_gt a
        exact ⟨b, hb, Or.inl (fun _ hx => WithBot.coe_lt_coe.mpr
          ((le_of_not_gt h).trans_lt hx.1))⟩
  have hr : StableRight a {x | (x : WithTop F) < r} := by
    cases r with
    | top =>
      obtain ⟨b, hb⟩ := exists_gt a
      exact ⟨b, hb, Or.inl (fun x _ => WithTop.coe_lt_top x)⟩
    | coe r =>
      by_cases h : a < r
      · exact ⟨r, h, Or.inl (fun _ hx => WithTop.coe_lt_coe.mpr hx.2)⟩
      · obtain ⟨b, hb⟩ := exists_gt a
        exact ⟨b, hb, Or.inr (fun _ hx h' => h (hx.1.trans (WithTop.coe_lt_coe.mp h')))⟩
  obtain ⟨b, hb, hl⟩ := hl
  obtain ⟨c, hc, hr⟩ := hr
  have hbs : Ioo a (min b c) ⊆ Ioo a b :=
    fun _ hx => ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have hcs : Ioo a (min b c) ⊆ Ioo a c :=
    fun _ hx => ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  refine ⟨min b c, lt_min hb hc, ?_⟩
  rcases hl with hl | hl
  · rcases hr with hr | hr
    · exact Or.inl (fun _ hx => ⟨hl (hbs hx), hr (hcs hx)⟩)
    · exact Or.inr (fun _ hx hy => hr (hcs hx) hy.2)
  · exact Or.inr (fun _ hx hy => hl (hbs hx) hy.1)

private theorem stableRight_definable (ho : IsOMinimal E) {s : Set F}
    (hs : Definable₁ E s) (a : F) : StableRight a s := by
  obtain ⟨points, intervals, rfl⟩ := ho s hs
  have he : (points : Set F) = ⋃ c ∈ points, ({c} : Set F) := by ext x; simp
  rw [he]
  exact stableRight_union
    (stableRight_finsetUnion a points _ (fun c _ => stableRight_singleton a c))
    (stableRight_finsetUnion a intervals _ (fun p _ => stableRight_interval a p.1 p.2))

private def toRightOutside (s : Set F) (a : F) : Set F :=
  {t | a < t ∧ t ∉ s}

/-- At an excluded infimum, use the infimum of the complement to its right as the next cut.
If the complement starts only at infinity, translation by one gives a point. -/
private def positivePick (s : Set F) (x : F) : Prop :=
  ∃ a, IsGLB s a ∧
    ((a ∈ s ∧ x = a) ∨
      (a ∉ s ∧ ((∃ b, IsGLB (toRightOutside s a) b ∧ x + x = a + b) ∨
        (¬ (toRightOutside s a).Nonempty ∧ x = a + 1))))

private abbrev scalarFiber {ι : Type*} (r : Set (ι ⊕ Fin 1 → F)) (p : ι → F) : Set F :=
  {t | Sum.elim p (fun _ => t) ∈ r}

private theorem dScalarFiberApply {ι κ : Type*} {r : Set (ι ⊕ Fin 1 → F)}
    (hr : Definable E r) (p : ι → κ) (t : κ) :
    D E (fun z => z t ∈ scalarFiber r (z ∘ p)) :=
  dCongr (dPull (P := fun z => z ∈ r) hr (Sum.elim p (fun _ => t))) (by
    intro z
    change Sum.elim (z ∘ p) (fun _ => z t) ∈ r ↔ z ∘ Sum.elim p (fun _ => t) ∈ r
    rw [Sum.comp_elim]
    rfl)

private theorem dOutside {ι : Type*} {r : Set (ι ⊕ Fin 1 → F)} (hr : Definable E r) :
    Definable E {z : ((ι ⊕ Fin 1) ⊕ Fin 1) → F |
      z (.inr 0) ∈ toRightOutside (scalarFiber r (z ∘ Sum.inl ∘ Sum.inl)) (z (.inl (.inr 0)))} :=
  dAnd (dLt (Sum.inl (Sum.inr 0)) (Sum.inr 0))
    (dNot (dScalarFiberApply hr (Sum.inl ∘ Sum.inl) (.inr 0)))

private theorem dPositivePick {ι : Type*} {r : Set (ι ⊕ Fin 1 → F)} (hr : Definable E r) :
    D E (fun z : ι ⊕ Fin 1 → F => positivePick (scalarFiber r (z ∘ Sum.inl)) (z (.inr 0))) := by
  let a : (ι ⊕ Fin 1) ⊕ Fin 1 := .inr 0
  let x : (ι ⊕ Fin 1) ⊕ Fin 1 := .inl (.inr 0)
  let p : ι → (ι ⊕ Fin 1) ⊕ Fin 1 := Sum.inl ∘ Sum.inl
  let gap : Set (((ι ⊕ Fin 1) ⊕ Fin 1) → F) :=
    {z | z (.inr 0) ∈ toRightOutside (scalarFiber r (z ∘ p)) (z (.inl (.inr 0)))}
  have hg : Definable E gap := dOutside hr
  have ha := (definable_extrema_family E hr).2
  have hb := (definable_extrema_family E hg).2
  have hne : D E (fun z : (ι ⊕ Fin 1) ⊕ Fin 1 → F =>
      (toRightOutside (scalarFiber r (z ∘ p)) (z a)).Nonempty) := by
    apply dExistsScalar
    exact dAnd (dLt (Sum.inl a) (.inr 0))
      (dNot (dScalarFiberApply hr (Sum.inl ∘ p) (.inr 0)))
  have hmid : D E (fun z : (ι ⊕ Fin 1) ⊕ Fin 1 → F =>
      ∃ b, IsGLB (toRightOutside (scalarFiber r (z ∘ p)) (z a)) b ∧
        z x + z x = z a + b) := by
    apply dExistsScalar
    have hEq := dRingEq (E := E)
      (Language.Term.var (Sum.inl x : ((ι ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) +
        Language.Term.var (Sum.inl x))
      (Language.Term.var (Sum.inl a) + Language.Term.var (.inr 0))
    letI := Ring.compatibleRingOfRing F
    apply dAnd ?_ (by simpa only [Ring.realize_add, Language.Term.realize_var, Function.comp_apply] using hEq)
    refine dCongr (dPull (P := fun z => IsGLB (scalarFiber gap (z ∘ Sum.inl)) (z (.inr 0)))
      hb (Sum.elim (Sum.elim (Sum.inl ∘ p) (fun _ => .inl a)) Sum.inr)) ?_
    intro z
    simp [scalarFiber, gap, Function.comp_def, p, a]
  have hEq := dRingEq (E := E) (Language.Term.var x) (Language.Term.var a + 1)
  have hEq' : D E (fun z => z x = z a + 1) := by
    letI := Ring.compatibleRingOfRing F
    simpa only [Ring.realize_add, Ring.realize_one, Language.Term.realize_var] using hEq
  have hxa := dRingEq (E := E) (Language.Term.var x) (Language.Term.var a)
  have hIn := dScalarFiberApply hr p a
  apply dExistsScalar
  exact dAnd
    (dPull (P := fun z => IsGLB (scalarFiber r (z ∘ Sum.inl)) (z (.inr 0)))
      ha (Sum.elim p (fun _ => a)))
    (dOr (dAnd hIn hxa) (dAnd (dNot hIn) (dOr hmid (dAnd (dNot hne) hEq'))))

private theorem positivePick_exists (ho : IsOMinimal E) {s : Set F} (hs : Definable₁ E s)
    (hne : s.Nonempty) (hpos : s ⊆ Ioi 0)
    (hgap : ∀ a, Definable₁ E (toRightOutside s a)) :
    ∃ x, positivePick s x ∧ x ∈ s ∧ ∀ y, positivePick s y → y = x := by
  obtain ⟨a, ha⟩ := exists_isGLB_of_definable E ho hs hne
    ⟨0, fun _ h => (hpos h).le⟩
  by_cases h : a ∈ s
  · refine ⟨a, ⟨a, ha, Or.inl ⟨h, rfl⟩⟩, h, ?_⟩
    rintro y ⟨c, hc, hy⟩
    rw [hc.unique ha] at hy
    simpa [h] using hy
  have hinterval : ∃ c > a, Ioo a c ⊆ s := by
    obtain ⟨c, hc, hi | hi⟩ := stableRight_definable ho hs a
    · exact ⟨c, hc, hi⟩
    · have hcl : c ∈ lowerBounds s := by
        intro y hy
        exact le_of_not_gt (fun hyc => hi ⟨lt_of_le_of_ne (ha.1 hy)
          (fun he => h (he ▸ hy)), hyc⟩ hy)
      exact False.elim (hc.not_ge (ha.2 hcl))
  by_cases hg : (toRightOutside s a).Nonempty
  · obtain ⟨b, hb⟩ := exists_isGLB_of_definable E ho (hgap a) hg
      ⟨a, fun t ht => ht.1.le⟩
    obtain ⟨c, hc, hcs⟩ := hinterval
    have hcb : c ≤ b := hb.2 (fun t ht =>
      le_of_not_gt (fun htc => ht.2 (hcs ⟨ht.1, htc⟩)))
    let x := (a + b) / 2
    have hx : x + x = a + b := by dsimp [x]; ring
    have hax : a < x := by linarith
    have hxb : x < b := by linarith
    refine ⟨x, ⟨a, ha, Or.inr ⟨h, Or.inl ⟨b, hb, hx⟩⟩⟩,
      Classical.byContradiction (fun hn => (not_lt_of_ge (hb.1 ⟨hax, hn⟩)) hxb), ?_⟩
    rintro y ⟨c', hc', hy⟩
    rw [hc'.unique ha] at hy
    obtain ⟨b', hb', hy'⟩ : ∃ b', IsGLB (toRightOutside s a) b' ∧ y + y = a + b' := by
      simpa [h, hg] using hy
    rw [hb'.unique hb] at hy'
    linarith
  · refine ⟨a + 1, ⟨a, ha, Or.inr ⟨h, Or.inr ⟨hg, rfl⟩⟩⟩, ?_, ?_⟩
    · exact Classical.byContradiction (fun hn => hg ⟨a + 1, by simp [toRightOutside, hn]⟩)
    · rintro y ⟨c, hc, hy⟩
      rw [hc.unique ha] at hy
      have hno : ¬ ∃ b, IsGLB (toRightOutside s a) b ∧ y + y = a + b := by
        rintro ⟨b, hb, _⟩
        exact (lt_add_one b).not_ge (hb.2 (fun t ht => (hg ⟨t, ht⟩).elim))
      simpa [h, hg, hno] using hy

private theorem dReflectFiber {ι : Type*} {r : Set (ι ⊕ Fin 1 → F)} (hr : Definable E r) :
    D E (fun z : ι ⊕ Fin 1 → F => -z (Sum.inr 0) ∈ scalarFiber r (z ∘ Sum.inl)) := by
  have he := dRingEq (E := E)
    (Language.Term.var (Sum.inr 0 : (ι ⊕ Fin 1) ⊕ Fin 1))
    (-Language.Term.var (Sum.inl (Sum.inr 0)))
  letI := Ring.compatibleRingOfRing F
  have he' : D E (fun z : (ι ⊕ Fin 1) ⊕ Fin 1 → F =>
      z (Sum.inr 0) = -z (Sum.inl (Sum.inr 0))) := by
    simpa only [Ring.realize_neg, Language.Term.realize_var] using he
  have h := dExistsScalar (P := fun (z : ι ⊕ Fin 1 → F) y =>
      y ∈ scalarFiber r (z ∘ Sum.inl) ∧ y = -z (Sum.inr 0))
    (dAnd (dScalarFiberApply hr (Sum.inl ∘ Sum.inl) (Sum.inr 0)) he')
  exact dCongr h (by intro z; simp)

private theorem scalarChoice {ι : Type*} (ho : IsOMinimal E)
    {r : Set (ι ⊕ Fin 1 → F)} (hr : Definable E r) :
    ∃ q : Set (ι ⊕ Fin 1 → F), Definable E q ∧ q ⊆ r ∧
      ∀ p, (scalarFiber r p).Nonempty → ∃! t, t ∈ scalarFiber q p := by
  let rPos : Set (ι ⊕ Fin 1 → F) := {z | 0 < z (Sum.inr 0) ∧ z ∈ r}
  let rNeg : Set (ι ⊕ Fin 1 → F) := {z |
    0 < z (Sum.inr 0) ∧ -z (Sum.inr 0) ∈ scalarFiber r (z ∘ Sum.inl)}
  have hPos : Definable E rPos := dAnd (dPositive (Sum.inr 0)) hr
  have hNeg : Definable E rNeg := dAnd (dPositive (Sum.inr 0)) (dReflectFiber hr)
  let rule (p : ι → F) (x : F) : Prop :=
    (0 ∈ scalarFiber r p ∧ x = 0) ∨
      (0 ∉ scalarFiber r p ∧
        (((scalarFiber rPos p).Nonempty ∧ positivePick (scalarFiber rPos p) x) ∨
        (¬ (scalarFiber rPos p).Nonempty ∧ positivePick (scalarFiber rNeg p) (-x))))
  have hzero : D E (fun z : ι ⊕ Fin 1 → F => 0 ∈ scalarFiber r (z ∘ Sum.inl)) :=
    dPull (dScalarSection (P := fun z => z ∈ r) hr 0) Sum.inl
  have hposEx : D E (fun z : ι ⊕ Fin 1 → F => (scalarFiber rPos (z ∘ Sum.inl)).Nonempty) :=
    dPull (dExistsScalar (P := fun p t => t ∈ scalarFiber rPos p)
      (dScalarFiberApply hPos Sum.inl (Sum.inr 0))) Sum.inl
  have hposPick := dPositivePick hPos
  have hnegPick := dReflectFiber (dPositivePick hNeg)
  have hnegRule : D E (fun z : ι ⊕ Fin 1 → F =>
      positivePick (scalarFiber rNeg (z ∘ Sum.inl)) (-z (Sum.inr 0))) := by
    exact dCongr hnegPick (by intro z; simp [scalarFiber])
  let q : Set (ι ⊕ Fin 1 → F) :=
    {z | z ∈ r ∧ rule (z ∘ Sum.inl) (z (Sum.inr 0))}
  refine ⟨q, dAnd hr (dOr (dAnd hzero (dPull (dSingleton E 0) Sum.inr))
    (dAnd (dNot hzero) (dOr (dAnd hposEx hposPick) (dAnd (dNot hposEx) hnegRule)))),
    fun _ hz => hz.1, ?_⟩
  intro p hp
  have q_iff (t : F) : t ∈ scalarFiber q p ↔ t ∈ scalarFiber r p ∧ rule p t := by
    simp [scalarFiber, q]
  by_cases hz : 0 ∈ scalarFiber r p
  · refine ⟨0, (q_iff 0).mpr ⟨hz, Or.inl ⟨hz, rfl⟩⟩, ?_⟩
    intro y hy
    simpa only [rule, hz, true_and, not_true_eq_false, false_and, or_false] using ((q_iff y).mp hy).2
  have hPick {s : Set (ι ⊕ Fin 1 → F)} (hd : Definable E s)
      (hp : (scalarFiber s p).Nonempty) (hpos : scalarFiber s p ⊆ Ioi 0) :=
    positivePick_exists ho (dFiber hd p) hp hpos (fun a =>
      by simpa [scalarFiber, Function.comp_def] using dFiber (dOutside hd) (Sum.elim p (fun _ => a)))
  by_cases hpos : (scalarFiber rPos p).Nonempty
  · obtain ⟨x, hx, hxr, huniq⟩ := hPick hPos hpos (fun _ h => h.1)
    refine ⟨x, (q_iff x).mpr ⟨hxr.2, Or.inr ⟨hz, Or.inl ⟨hpos, hx⟩⟩⟩, ?_⟩
    intro y hy
    exact huniq y (by simpa only [rule, hz, hpos, not_true_eq_false, not_false_eq_true, true_and, false_and, false_or, or_false] using ((q_iff y).mp hy).2)
  · have hneg : (scalarFiber rNeg p).Nonempty := by
      obtain ⟨t, ht⟩ := hp
      have hlt : t < 0 := by
        refine lt_of_le_of_ne (le_of_not_gt fun h => hpos ⟨t, h, ht⟩) ?_
        exact fun h => hz (h ▸ ht)
      refine ⟨-t, neg_pos.mpr hlt, ?_⟩
      simpa [scalarFiber] using ht
    obtain ⟨x, hx, hxr, huniq⟩ := hPick hNeg hneg (fun _ h => h.1)
    have hxmem : -x ∈ scalarFiber r p := by
      simpa [scalarFiber] using hxr.2
    refine ⟨-x, (q_iff (-x)).mpr ⟨hxmem, Or.inr ⟨hz, Or.inr ⟨hpos, by simpa using hx⟩⟩⟩, ?_⟩
    intro y hy
    have he := huniq (-y) (by simpa only [rule, hz, hpos, not_true_eq_false, not_false_eq_true, true_and, false_and, false_or, or_false] using ((q_iff y).mp hy).2)
    simpa using congrArg Neg.neg he

private theorem dConsFiber {ι κ : Type*} {n : ℕ} {r : Set (ι ⊕ Fin (n + 1) → F)}
    (hr : Definable E r) (p : ι → κ) (a : κ) (b : Fin n → κ) :
    D E (fun z => Sum.elim (z ∘ p) (Fin.cons (z a) (z ∘ b)) ∈ r) := by
  refine dCongr (dPull (P := fun z => z ∈ r) hr (Sum.elim p (Fin.cases a b))) ?_
  intro z
  have he : Sum.elim (z ∘ p) (Fin.cons (z a) (z ∘ b)) = z ∘ Sum.elim p (Fin.cases a b) := by
    funext j
    rcases j with j | j
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [he]

/-- Refine a family by selecting the first coordinate, then selecting in the
projection of the restricted fiber onto its remaining coordinates. -/
private theorem choiceRelation {ι : Type*} (ho : IsOMinimal E) (n : ℕ)
    {r : Set (ι ⊕ Fin n → F)} (hr : Definable E r) :
    ∃ q : Set (ι ⊕ Fin n → F), Definable E q ∧ q ⊆ r ∧
      ∀ p, (∃ y, Sum.elim p y ∈ r) → ∃! y, Sum.elim p y ∈ q := by
  induction n with
  | zero =>
    exact ⟨r, hr, Subset.rfl, fun p ⟨y, hy⟩ => ⟨y, hy, fun z _ => Subsingleton.elim z y⟩⟩
  | succ n ih =>
    let head : Set (ι ⊕ Fin 1 → F) :=
      {z | ∃ y : Fin n → F, Sum.elim (z ∘ Sum.inl) (Fin.cons (z (Sum.inr 0)) y) ∈ r}
    have hHead : Definable E head := by
      refine dCongr (dEx (dConsFiber hr (Sum.inl ∘ Sum.inl) (Sum.inl (Sum.inr 0)) Sum.inr)) ?_
      intro z
      simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    obtain ⟨headPick, hHeadPick, hHeadSub, hHeadUnique⟩ := scalarChoice ho hHead
    let tail : Set (ι ⊕ Fin n → F) :=
      {z | ∃ a, a ∈ scalarFiber headPick (z ∘ Sum.inl) ∧
        Sum.elim (z ∘ Sum.inl) (Fin.cons a (z ∘ Sum.inr)) ∈ r}
    have hTail : Definable E tail := by
      apply dExistsScalar (P := fun z a => a ∈ scalarFiber headPick (z ∘ Sum.inl) ∧
        Sum.elim (z ∘ Sum.inl) (Fin.cons a (z ∘ Sum.inr)) ∈ r)
      exact dAnd (dScalarFiberApply hHeadPick (Sum.inl ∘ Sum.inl) (Sum.inr 0))
        (dConsFiber hr (Sum.inl ∘ Sum.inl) (Sum.inr 0) (Sum.inl ∘ Sum.inr))
    obtain ⟨tailPick, hTailPick, hTailSub, hTailUnique⟩ := ih hTail
    let q : Set (ι ⊕ Fin (n + 1) → F) :=
      {z | z ∈ r ∧ z (Sum.inr 0) ∈ scalarFiber headPick (z ∘ Sum.inl) ∧
        Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Fin.succ) ∈ tailPick}
    have hQ : Definable E q := by
      refine dAnd hr (dAnd (dScalarFiberApply hHeadPick Sum.inl (Sum.inr 0))
        (dCongr (dPull (P := fun z => z ∈ tailPick) hTailPick
          (Sum.elim Sum.inl (Sum.inr ∘ Fin.succ))) ?_))
      intro z
      rw [Sum.comp_elim]
    refine ⟨q, hQ, fun _ h => h.1, ?_⟩
    rintro p ⟨y, hy⟩
    have hp : (scalarFiber head p).Nonempty := by
      refine ⟨y 0, y ∘ Fin.succ, ?_⟩
      change Sum.elim p (Fin.cons (y 0) (Fin.tail y)) ∈ r
      rwa [Fin.cons_self_tail]
    obtain ⟨a, ha, haUnique⟩ := hHeadUnique p hp
    have hat : a ∈ scalarFiber head p := hHeadSub ha
    obtain ⟨b, hb⟩ : ∃ b : Fin n → F, Sum.elim p (Fin.cons a b) ∈ r := by
      simpa [head, scalarFiber] using hat
    have hpt : ∃ b, Sum.elim p b ∈ tail := ⟨b, by simpa [tail] using ⟨a, ha, hb⟩⟩
    obtain ⟨b', hb', hbUnique⟩ := hTailUnique p hpt
    obtain ⟨a', ha', hab'⟩ : ∃ a', a' ∈ scalarFiber headPick p ∧
        Sum.elim p (Fin.cons a' b') ∈ r := by
      simpa [tail] using hTailSub hb'
    rw [haUnique a' ha'] at hab'
    refine ⟨Fin.cons a b', ?_, ?_⟩
    · have hTail : (Fin.cons a b' : Fin (n + 1) → F) ∘ Fin.succ = b' := by
        funext j
        simp
      change Sum.elim p (Fin.cons a b') ∈ r ∧
        (Fin.cons a b' : Fin (n + 1) → F) 0 ∈ scalarFiber headPick p ∧
        Sum.elim p ((Fin.cons a b' : Fin (n + 1) → F) ∘ Fin.succ) ∈ tailPick
      rw [hTail, Fin.cons_zero]
      exact ⟨hab', ha, hb'⟩
    · intro z hz
      have hza : z 0 = a := haUnique _ hz.2.1
      have hzb : z ∘ Fin.succ = b' := hbUnique _ hz.2.2
      rw [← hza, ← hzb]
      exact (Fin.cons_self_tail z).symm

/-- Definable choice for families over any definable base in an o-minimal expansion. -/
theorem definable_choice : choiceStatement.{u,v,w,i} := by
  intro F _ _ _ _ E ho ι n s r hs hr hne
  obtain ⟨q, hq, hqr, hqUnique⟩ := choiceRelation ho n hr
  obtain ⟨f, hf, hmem⟩ := definable_unique_selection E hs hq
    (fun x hx => hqUnique x (hne x hx))
  exact ⟨f, hf, fun x => hqr (hmem x)⟩

end JointGeometry.GEO13
