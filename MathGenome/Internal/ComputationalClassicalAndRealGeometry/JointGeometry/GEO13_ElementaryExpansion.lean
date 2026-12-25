import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ElementaryExpansion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Compactness
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13_ElementaryExpansion

open FirstOrder Language Language.Structure Set
open scoped FirstOrder
open Specs.JointGeometry.GEO13_OMin
open Specs.JointGeometry.GEO13_ElementaryExpansion
open Specs.GEO13_Compactness

universe u v w z a
noncomputable section

set_option linter.style.haveILetI false

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

private def termLeFormula {L : Language} (i : orderedRingLanguage →ᴸ L)
    {α : Type*} (x y : L.Term α) : L.Formula α :=
  (i.onRelation (Language.leSymb : orderedRingLanguage.Relations 2)).formula ![x, y]

private theorem realize_termLe (E : Expansion.{u,v,w} F) {α : Type*}
    (x y : E.language.Term α) (p : α → F) :
    letI := E.interpretation
    (termLeFormula E.inclusion x y).Realize p ↔ x.realize p ≤ y.realize p := by
  letI := E.interpretation
  letI := orderedRingStructure F
  letI : E.inclusion.IsExpansionOn F := E.preserves
  rw [termLeFormula, Formula.realize_rel, E.inclusion.map_onRelation]
  rfl

private abbrev leFormula {L : Language} (i : orderedRingLanguage →ᴸ L)
    {α : Type*} (x y : α) : L.Formula α :=
  termLeFormula i (.var x) (.var y)

private theorem realize_le (E : Expansion.{u,v,w} F) {α : Type*} (x y : α)
    (p : α → F) :
    letI := E.interpretation
    (leFormula E.inclusion x y).Realize p ↔ p x ≤ p y :=
  realize_termLe E (.var x) (.var y) p

private abbrev ltFormula {L : Language} (i : orderedRingLanguage →ᴸ L)
    {α : Type*} (x y : α) : L.Formula α := (leFormula i y x).not

private theorem realize_lt (E : Expansion.{u,v,w} F) {α : Type*} (x y : α)
    (p : α → F) :
    letI := E.interpretation
    (ltFormula E.inclusion x y).Realize p ↔ p x < p y := by
  letI := E.interpretation
  simp only [ltFormula, Formula.realize_not, realize_le, not_le]

private def boundaryFormula {L : Language} (i : orderedRingLanguage →ᴸ L)
    {α : Type*} (φ : L.Formula (α ⊕ Fin 1)) : L.Formula (α ⊕ Fin 1) :=
  let l : (α ⊕ Fin 1) ⊕ Fin 2 := .inr 0
  let r : (α ⊕ Fin 1) ⊕ Fin 2 := .inr 1
  let x : (α ⊕ Fin 1) ⊕ Fin 2 := .inl (.inr 0)
  let member := φ.relabel (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)
  let inside := ltFormula i (.inl l) (.inr (0 : Fin 1)) ⊓
    ltFormula i (.inr (0 : Fin 1)) (.inl r)
  ((ltFormula i l x ⊓ ltFormula i x r).imp
    ((inside ⊓ member).iExs (Fin 1) ⊓ (inside ⊓ member.not).iExs (Fin 1))).iAlls (Fin 2)

private theorem fin_one_const {K : Type*} (x : Fin 1 → K) :
    (fun _ => x 0) = x := by
  funext j
  rw [Subsingleton.elim j 0]

private theorem realize_boundary (E : Expansion.{u,v,w} F) {m : ℕ}
    (φ : E.language.Formula (Fin m ⊕ Fin 1)) (b : Fin m → F) (x : Fin 1 → F) :
    letI := E.interpretation
    (boundaryFormula E.inclusion φ).Realize (Sum.elim b x) ↔
      x 0 ∈ unaryBoundary (unaryFiber E φ b) := by
  letI := E.interpretation
  simp only [boundaryFormula, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_iExs, Formula.realize_not, realize_le, not_le, Formula.realize_relabel,
    Sum.comp_elim, Sum.elim_inl, Sum.elim_inr]
  change (∀ p : Fin 2 → F, p 0 < x 0 ∧ x 0 < p 1 →
    (∃ t : Fin 1 → F, (p 0 < t 0 ∧ t 0 < p 1) ∧ φ.Realize (Sum.elim b t)) ∧
    (∃ t : Fin 1 → F, (p 0 < t 0 ∧ t 0 < p 1) ∧ ¬ φ.Realize (Sum.elim b t))) ↔ _
  constructor
  · intro h l hl r hr
    obtain ⟨⟨p, hp, hφ⟩, q, hq, hψ⟩ := h ![l, r] ⟨hl, hr⟩
    exact ⟨⟨p 0, hp, (fin_one_const p).symm ▸ hφ⟩, ⟨q 0, hq, (fin_one_const q).symm ▸ hψ⟩⟩
  · intro h p hp
    obtain ⟨⟨t, ht, hφ⟩, q, hq, hψ⟩ := h (p 0) hp.1 (p 1) hp.2
    exact ⟨⟨fun _ => t, ht, hφ⟩, fun _ => q, hq, hψ⟩

private def boundFormula {L : Language} (i : orderedRingLanguage →ᴸ L)
    {m : ℕ} (N : ℕ) (φ : L.Formula (Fin m ⊕ Fin 1)) : L.Formula (Fin m) :=
  let B := boundaryFormula i φ
  let bAt {α : Type} (f : Fin m → α) (x : α) := B.relabel (Sum.elim f fun _ => x)
  let pAt {α : Type} (f : Fin m → α) (x : α) := φ.relabel (Sum.elim f fun _ => x)
  let b := Sum.inr (0 : Fin 1)
  let enumerated : L.Formula (Fin m ⊕ Fin N) :=
    ((bAt (Sum.inl ∘ Sum.inl) b).imp
      (Formula.iSup fun j : Fin N =>
        (Term.var b).equal (Term.var (.inl (.inr j))))).iAlls (Fin 1)
  let x : Fin m ⊕ Fin 2 := .inr 0
  let y : Fin m ⊕ Fin 2 := .inr 1
  let outside : L.Formula (Fin m ⊕ Fin 2) :=
    let b : (Fin m ⊕ Fin 2) ⊕ Fin 1 := .inr 0
    ((bAt (Sum.inl ∘ Sum.inl) b).imp
      ((leFormula i (.inl x) b) ⊓ (leFormula i b (.inl y))).not).iAlls (Fin 1)
  let stable := ((leFormula i x y ⊓ outside).imp
    ((pAt Sum.inl x).iff (pAt Sum.inl y))).iAlls (Fin 2)
  enumerated.iExs (Fin N) ⊓ stable

private theorem realize_bound (E : Expansion.{u,v,w} F) {m : ℕ} (N : ℕ)
    (φ : E.language.Formula (Fin m ⊕ Fin 1)) (b : Fin m → F) :
    letI := E.interpretation
    (boundFormula E.inclusion N φ).Realize b ↔ cutBound N (unaryFiber E φ b) := by
  letI := E.interpretation
  simp only [boundFormula, Formula.realize_inf, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_iSup, Formula.realize_equal, Term.realize_var,
    Formula.realize_not, Formula.realize_iff, realize_le, Formula.realize_relabel]
  simp only [Sum.comp_elim, Sum.elim_inl, Sum.elim_inr]
  -- The universal tuples of sizes one and two range over all corresponding scalar variables.
  change ((∃ c : Fin N → F, ∀ x : Fin 1 → F,
      (boundaryFormula E.inclusion φ).Realize (Sum.elim b fun _ => x 0) →
        ∃ j, x 0 = c j) ∧
    ∀ p : Fin 2 → F, p 0 ≤ p 1 ∧ (∀ x : Fin 1 → F,
      (boundaryFormula E.inclusion φ).Realize (Sum.elim b fun _ => x 0) →
        ¬ (p 0 ≤ x 0 ∧ x 0 ≤ p 1)) →
      (p 0 ∈ unaryFiber E φ b ↔ p 1 ∈ unaryFiber E φ b)) ↔ _
  simp only [realize_boundary]
  constructor
  · rintro ⟨⟨c, hc⟩, hs⟩
    exact ⟨⟨c, fun x hx => Exists.imp (fun _ h => h.symm) (hc (fun _ => x) hx)⟩,
      fun x y hxy h => hs ![x, y] ⟨hxy, fun t ht => h (t 0) ht⟩⟩
  · rintro ⟨⟨c, hc⟩, hs⟩
    exact ⟨⟨c, fun x hx => Exists.imp (fun _ h => h.symm) (hc hx)⟩,
      fun p h => hs (p 0) (p 1) h.1 (fun x hx => h.2 (fun _ => x) hx)⟩

omit [IsRealClosed F] in
private theorem boundary_eq_frontier [TopologicalSpace F] [OrderTopology F] (s : Set F) :
    unaryBoundary s = frontier s := by
  ext x
  rw [frontier_eq_closure_inter_closure, mem_inter_iff]
  constructor
  · intro hx
    constructor <;> rw [mem_closure_iff] <;> intro U hU hxU <;>
      obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hxU)
    · exact (hx l hl r hr).1.mono (inter_subset_inter_left _ hsub)
    · exact (hx l hl r hr).2.mono (inter_subset_inter_left _ hsub)
  · rintro ⟨hx, hy⟩ l hl r hr
    exact ⟨mem_closure_iff.mp hx _ isOpen_Ioo ⟨hl, hr⟩,
      mem_closure_iff.mp hy _ isOpen_Ioo ⟨hl, hr⟩⟩

omit [IsRealClosed F] in
private theorem interval_frontier_finite [TopologicalSpace F] [OrderTopology F]
    (l : WithBot F) (r : WithTop F) : (frontier (openInterval l r)).Finite := by
  cases l using WithBot.recBotCoe <;> cases r using WithTop.recTopCoe
  · simp [openInterval]
  · rename_i r
    have h : openInterval (⊥ : WithBot F) (r : WithTop F) = Iio r := by
      ext x
      simp [openInterval]
    simp [h]
  · rename_i l
    have h : openInterval (l : WithBot F) (⊤ : WithTop F) = Ioi l := by
      ext x
      simp [openInterval]
    simp [h]
  · rename_i l r
    have h : openInterval (l : WithBot F) (r : WithTop F) = Ioo l r := by
      ext x
      simp [openInterval]
    by_cases hl : l < r
    · simp [h, frontier_Ioo hl]
    · simp [h, Ioo_eq_empty hl]

private theorem finite_boundary (E : Expansion.{u,v,w} F) (ho : IsOMinimal E)
    {s : Set F} (hs : Definable₁ E s) : (unaryBoundary s).Finite := by
  classical
  letI := Preorder.topology F
  letI : OrderTopology F := ⟨rfl⟩
  obtain ⟨P, I, rfl⟩ := ho s hs
  rw [boundary_eq_frontier]
  have hP : (frontier (P : Set F)).Finite := by
    apply P.finite_toSet.subset
    simpa only [P.finite_toSet.isClosed.closure_eq] using
      (frontier_subset_closure : frontier (P : Set F) ⊆ closure (P : Set F))
  have hI : (frontier (⋃ p ∈ I, openInterval p.1 p.2)).Finite :=
    (Set.Finite.biUnion I.finite_toSet (fun p _ => interval_frontier_finite p.1 p.2)).subset
      (I.frontier_biUnion_subset _)
  exact (hP.union hI).subset ((frontier_union_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))

open private dIcc from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

private theorem boundary_between (E : Expansion.{u,v,w} F) (ho : IsOMinimal E)
    {s : Set F} (hs : Definable₁ E s) {x y : F} (hxy : x ≤ y)
    (hx : x ∈ s) (hy : y ∉ s) :
    ∃ b ∈ unaryBoundary s, b ∈ Icc x y := by
  letI := E.interpretation
  let A := s ∩ Icc x y
  have hd : Definable₁ E A := Set.Definable.inter hs (dIcc E x y)
  have hxA : x ∈ A := ⟨hx, le_rfl, hxy⟩
  obtain ⟨b, hb⟩ := JointGeometry.GEO13.exists_isLUB_of_definable E ho hd
    ⟨x, hxA⟩ ⟨y, fun _ ht => ht.2.2⟩
  have hxb : x ≤ b := hb.1 hxA
  have hby : b ≤ y := hb.2 (fun _ ht => ht.2.2)
  refine ⟨b, ?_, hxb, hby⟩
  intro l hl r hr
  obtain ⟨t, ht, hlt, htb⟩ := hb.exists_between hl
  refine ⟨⟨t, ⟨hlt, htb.trans_lt hr⟩, ht.1⟩, ?_⟩
  rcases hby.eq_or_lt with rfl | hby
  · exact ⟨b, ⟨hl, hr⟩, hy⟩
  · obtain ⟨t, hbt, htm⟩ := exists_between (lt_min hby hr)
    exact ⟨t, ⟨hl.trans hbt, htm.trans_le (min_le_right _ _)⟩, fun ht =>
      (not_le_of_gt hbt) (hb.1 (show t ∈ A from
        ⟨ht, hxb.trans hbt.le, htm.le.trans (min_le_left _ _)⟩))⟩

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem boundary_compl (s : Set F) : unaryBoundary sᶜ = unaryBoundary s := by
  ext x
  simp only [unaryBoundary, mem_ofPred_eq, compl_compl, and_comm]

private theorem stable_on_gaps (E : Expansion.{u,v,w} F) (ho : IsOMinimal E)
    {s : Set F} (hs : Definable₁ E s) (x y : F) (hxy : x ≤ y)
    (h : ∀ b ∈ unaryBoundary s, b ∉ Icc x y) : x ∈ s ↔ y ∈ s := by
  classical
  letI := E.interpretation
  constructor
  · intro hx
    by_contra hy
    obtain ⟨b, hb, hbxy⟩ := boundary_between E ho hs hxy hx hy
    exact h b hb hbxy
  · intro hy
    by_contra hx
    have hd : Definable₁ E sᶜ := Set.Definable.compl hs
    obtain ⟨b, hb, hbxy⟩ := boundary_between E ho hd hxy hx (not_not_intro hy)
    exact h b (boundary_compl s ▸ hb) hbxy

private theorem definable_unaryFiber (E : Expansion.{u,v,w} F) {m : ℕ}
    (φ : E.language.Formula (Fin m ⊕ Fin 1)) (b : Fin m → F) :
    Definable₁ E (unaryFiber E φ b) := by
  letI := E.interpretation
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨φ.relabel (Sum.map (fun j => ⟨b j, mem_univ _⟩) id), ?_⟩
  ext x
  change φ.Realize (Sum.elim b (fun _ => x 0)) ↔ (φ.relabel _).Realize _
  rw [Formula.realize_relabel]
  rw [fin_one_const]
  apply iff_of_eq
  congr 1
  funext j
  cases j <;> rfl

/-- Apply uniform finiteness to the definable family of order-topological boundaries. -/
theorem uniform_boundary : uniformBoundaryStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho m φ
  letI := E.interpretation
  let ψ := (boundaryFormula E.inclusion φ).relabel
    (Sum.elim Fin.castSucc fun _ => Fin.last m)
  let A : Set (Fin (m + 1) → F) := {p | ψ.Realize p}
  have hA : Definable E A := (Set.empty_definable_iff.mpr ⟨ψ, rfl⟩).mono (empty_subset _)
  have hB (b : Fin m → F) : {t : F | Fin.snoc b t ∈ A} = unaryBoundary (unaryFiber E φ b) := by
    ext t
    change ψ.Realize (Fin.snoc b t) ↔ _
    rw [Formula.realize_relabel]
    have he : Fin.snoc b t ∘ (Sum.elim Fin.castSucc fun _ : Fin 1 => Fin.last m) =
        Sum.elim b (fun _ => t) := by
      funext j
      cases j <;> simp
    rw [he, realize_boundary]
  have hf (b : Fin m → F) := finite_boundary E ho (definable_unaryFiber E φ b)
  obtain ⟨N, hN⟩ := JointGeometry.GEO13.uniform_finiteness E ho m A hA
    (fun b => hB b ▸ hf b)
  refine ⟨N, fun b => ⟨?_, stable_on_gaps E ho (definable_unaryFiber E φ b)⟩⟩
  have hb := hN b
  rw [hB] at hb
  letI := (hf b).fintype
  let e := Fintype.equivFin (unaryBoundary (unaryFiber E φ b))
  have hn : Fintype.card (unaryBoundary (unaryFiber E φ b)) ≤ N := by
    rwa [Set.fintypeCard_eq_ncard]
  refine ⟨fun j => if hj : j.val < Fintype.card (unaryBoundary (unaryFiber E φ b)) then
    (e.symm ⟨j.val, hj⟩).val else 0, ?_⟩
  intro t ht
  let j := e ⟨t, ht⟩
  refine ⟨Fin.castLE hn j, ?_⟩
  change (if hj : j.val < _ then (e.symm ⟨j.val, hj⟩).val else 0) = t
  rw [dite_eq_left j.isLt]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨t, ht⟩)

omit [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem union_of_intervals {s : Set F} {N : ℕ} (hs : cutBound N s) :
    ∃ (points : Finset F) (intervals : Finset (WithBot F × WithTop F)),
      s = (points : Set F) ∪ ⋃ p ∈ intervals, openInterval p.1 p.2 := by
  classical
  obtain ⟨⟨c, hc⟩, hs⟩ := hs
  let C := (Finset.univ.image c).filter (· ∈ unaryBoundary s)
  have hC (x : F) : x ∈ C ↔ x ∈ unaryBoundary s := by
    simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨hc h, h⟩⟩
  let L := insert (⊥ : WithBot F) (C.image fun x : F => (x : WithBot F))
  let R := insert (⊤ : WithTop F) (C.image fun x : F => (x : WithTop F))
  refine ⟨C.filter (· ∈ s), (L ×ˢ R).filter (fun p => openInterval p.1 p.2 ⊆ s), ?_⟩
  ext x
  simp only [mem_union, Finset.mem_coe, Finset.mem_filter, mem_iUnion, exists_prop]
  constructor
  · intro hx
    by_cases hxc : x ∈ C
    · exact Or.inl ⟨hxc, hx⟩
    · right
      let low := C.filter (· < x)
      let high := C.filter (x < ·)
      let l := low.sup fun k : F => (k : WithBot F)
      let r := high.inf fun k : F => (k : WithTop F)
      have hl : l < (x : WithBot F) := (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
        fun k hk => WithBot.coe_lt_coe.mpr (Finset.mem_filter.mp hk).2
      have hr : (x : WithTop F) < r := (Finset.lt_inf_iff (WithTop.coe_lt_top _)).mpr
        fun k hk => WithTop.coe_lt_coe.mpr (Finset.mem_filter.mp hk).2
      have hlL : l ∈ L := by
        rcases Finset.eq_empty_or_nonempty low with he | he
        · simp [l, he, L]
        · obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup low he (fun k : F => (k : WithBot F))
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, heq.symm⟩)
      have hrR : r ∈ R := by
        rcases Finset.eq_empty_or_nonempty high with he | he
        · simp [r, he, R]
        · obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf high he (fun k : F => (k : WithTop F))
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, heq.symm⟩)
      refine ⟨(l, r), ⟨Finset.mem_product.mpr ⟨hlL, hrR⟩, ?_⟩, hl, hr⟩
      have hno (y z : F) (hy : y ∈ openInterval l r) (hz : z ∈ openInterval l r) :
          ∀ k ∈ unaryBoundary s, k ∉ Icc y z := by
        intro k hk hkI
        have hkC := (hC k).2 hk
        rcases lt_trichotomy k x with h | rfl | h
        · have hkl : (k : WithBot F) ≤ l := Finset.le_sup (Finset.mem_filter.mpr ⟨hkC, h⟩)
          exact (not_le_of_gt (hkl.trans_lt hy.1)) (WithBot.coe_le_coe.mpr hkI.1)
        · exact hxc hkC
        · have hrk : r ≤ (k : WithTop F) := Finset.inf_le (Finset.mem_filter.mpr ⟨hkC, h⟩)
          exact (not_le_of_gt (hz.2.trans_le hrk)) (WithTop.coe_le_coe.mpr hkI.2)
      intro y hy
      rcases le_total x y with hxy | hyx
      · exact (hs x y hxy (hno x y ⟨hl, hr⟩ hy)).mp hx
      · exact (hs y x hyx (hno y x hy ⟨hl, hr⟩)).mpr hx
  · rintro (⟨_, hx⟩ | ⟨p, ⟨_, hp⟩, hx⟩)
    · exact hx
    · exact hp hx

private def boundSentence {L : Language} (i : orderedRingLanguage →ᴸ L)
    {m : ℕ} (N : ℕ) (φ : L.Formula (Fin m ⊕ Fin 1)) : L.Sentence :=
  ((boundFormula i N φ).relabel (Sum.inr : Fin m → Empty ⊕ Fin m)).iAlls (Fin m)

private theorem realize_boundSentence (E : Expansion.{u,v,w} F) {m : ℕ} (N : ℕ)
    (φ : E.language.Formula (Fin m ⊕ Fin 1)) :
    letI := E.interpretation
    (F ⊨ boundSentence E.inclusion N φ) ↔ ∀ b, cutBound N (unaryFiber E φ b) := by
  letI := E.interpretation
  simp only [boundSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Sum.elim_comp_inr, realize_bound]

theorem cut_sentence : cutSentenceStatement.{v,w,z} := by
  intro L i m N φ
  refine ⟨boundSentence i N φ, ?_⟩
  intro K _ _ _ _ E hL hi
  subst L
  cases hi
  exact realize_boundSentence E N φ

private theorem unary_definable_has_family (E : Expansion.{u,v,w} F) {s : Set F}
    (hs : Definable₁ E s) : ∃ (m : ℕ) (φ : E.language.Formula (Fin m ⊕ Fin 1))
      (b : Fin m → F), s = unaryFiber E φ b := by
  letI := E.interpretation
  obtain ⟨A, _, hA⟩ := Set.definable_iff_finitely_definable.mp hs
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA
  let e := Fintype.equivFin (A : Set F)
  refine ⟨_, φ.relabel (Sum.map e id), fun j => (e.symm j).val, ?_⟩
  ext x
  have h := Set.ext_iff.mp hφ (fun _ => x)
  change (x ∈ s ↔ _) at h
  rw [h]
  change φ.Realize (Sum.elim Subtype.val (fun _ => x)) ↔
    (φ.relabel (Sum.map e id)).Realize _
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext j
  cases j <;> simp [e]

/-- Transfer a cut sentence for each formula before substituting its new parameters. -/
theorem elementary_expansion : elementaryExpansionStatement.{u,v,w,z} := by
  intro F _ _ _ _ E ho K s e
  letI := E.interpretation
  letI := s
  have hF : F ⊨ E.inclusion.onTheory realClosedTheory := by
    letI : orderedRing.Structure F := orderedStructure F
    letI : E.inclusion.IsExpansionOn F := E.preserves
    exact (E.inclusion.onTheory_model _).2
      (JointGeometry.GEO13_Compactness.modelRealClosed.2 ⟨inferInstance, inferInstance⟩)
  have hK := (e.theory_model_iff _).mp hF
  let red := E.inclusion.reduct K
  have hred : @Theory.Model _ K red realClosedTheory := by
    letI := red
    exact (E.inclusion.onTheory_model _).mp hK
  obtain ⟨f, o, h, r, heq⟩ := JointGeometry.GEO13_Compactness.recoverRealClosed red hred
  letI := f
  letI := o
  letI := h
  letI := r
  have p : @LHom.IsExpansionOn _ _ E.inclusion K (orderedRingStructure K) s :=
    (show red = orderedRingStructure K from heq) ▸ LHom.isExpansionOn_reduct E.inclusion K
  let EK : Expansion.{z,v,w} K :=
    ⟨E.language, s, E.inclusion, E.injectiveFunctions, E.injectiveRelations, p⟩
  refine ⟨f, o, h, r, p, ?_⟩
  intro S hS
  obtain ⟨m, φ, b, rfl⟩ := unary_definable_has_family EK hS
  obtain ⟨N, hN⟩ := uniform_boundary E ho m φ
  have hσ : F ⊨ boundSentence E.inclusion N φ := (realize_boundSentence E N φ).mpr hN
  exact union_of_intervals ((realize_boundSentence EK N φ).mp ((e.map_sentence _).mp hσ) b)

private def boxFormula {L : Language} (i : orderedRingLanguage →ᴸ L)
    {α : Type*} {n : ℕ} (lo hi x : Fin n → α) : L.Formula α :=
  Formula.iInf fun j => ltFormula i (lo j) (x j) ⊓ ltFormula i (x j) (hi j)

private theorem realize_box (E : Expansion.{u,v,w} F)
    {α : Type*} {n : ℕ} (lo hi x : Fin n → α) (p : α → F) :
    letI := E.interpretation
    (boxFormula E.inclusion lo hi x).Realize p ↔ p ∘ x ∈ openBox (p ∘ lo) (p ∘ hi) := by
  letI := E.interpretation
  simp only [boxFormula, Formula.realize_iInf, Formula.realize_inf, realize_lt]
  rfl

private def cubeFormula {L : Language} (i : orderedRingLanguage →ᴸ L)
    {α : Type*} {n : ℕ} (x : Fin n → α) : L.Formula α :=
  let one : Language.ring.Term α := 1
  let lo := i.onTerm (ringIn.onTerm (-one))
  let hi := i.onTerm (ringIn.onTerm one)
  Formula.iInf fun j => termLeFormula i lo (.var (x j)) ⊓ termLeFormula i (.var (x j)) hi

private theorem realize_cube (E : Expansion.{u,v,w} F)
    {α : Type*} {n : ℕ} (x : Fin n → α) (p : α → F) :
    letI := E.interpretation
    (cubeFormula E.inclusion x).Realize p ↔ ∀ j, -(1 : F) ≤ p (x j) ∧ p (x j) ≤ 1 := by
  letI := E.interpretation
  letI : orderedRingLanguage.Structure F := orderedRingStructure F
  letI : E.inclusion.IsExpansionOn F := E.preserves
  letI := FirstOrder.Ring.compatibleRingOfRing F
  simp only [cubeFormula, Formula.realize_iInf, Formula.realize_inf, realize_termLe,
    E.inclusion.realize_onTerm, ringIn.realize_onTerm, Term.realize_var, FirstOrder.Ring.realize_neg,
    FirstOrder.Ring.realize_one]

private def fiberClosedCubeFormula {L : Language} (i : orderedRingLanguage →ᴸ L)
    {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) : L.Formula (Fin m) :=
  let lo := Sum.inr ∘ (Sum.inl : Fin n → Fin n ⊕ Fin n)
  let hi := Sum.inr ∘ (Sum.inr : Fin n → Fin n ⊕ Fin n)
  let centered := boxFormula i lo hi (Sum.inl ∘ Sum.inr)
  let intersects := ((boxFormula i (Sum.inl ∘ lo) (Sum.inl ∘ hi) Sum.inr) ⊓
    φ.relabel (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)).iExs (Fin n)
  let inClosure := (centered.imp intersects).iAlls (Fin n ⊕ Fin n)
  ((inClosure.imp φ) ⊓ (φ.imp (cubeFormula i Sum.inr))).iAlls (Fin n)

private def fiberClosedCubeSentence {L : Language} (i : orderedRingLanguage →ᴸ L)
    {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) : L.Sentence :=
  ((fiberClosedCubeFormula i φ).relabel (Sum.inr : Fin m → Empty ⊕ Fin m)).iAlls (Fin m)

open private nhds_openBox from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

private theorem realize_fiberClosedCubeSentence (E : Expansion.{u,v,w} F)
    {m n : ℕ} (φ : E.language.Formula (Fin m ⊕ Fin n)) :
    letI := E.interpretation
    (F ⊨ fiberClosedCubeSentence E.inclusion φ) ↔ HasClosedCubeFibers E φ := by
  letI := E.interpretation
  letI := Preorder.topology F
  letI : OrderTopology F := ⟨rfl⟩
  simp only [fiberClosedCubeSentence, fiberClosedCubeFormula, Sentence.Realize,
    Formula.realize_iAlls, Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_iExs, realize_box, realize_cube, Sum.comp_elim, Sum.elim_inr]
  simp only [HasClosedCubeFibers, ← closure_subset_iff_isClosed]
  apply forall_congr' fun b => ?_
  let S : Set (Fin n → F) := {x | φ.Realize (Sum.elim b x)}
  change (∀ x : Fin n → F,
      ((∀ z : Fin n ⊕ Fin n → F, x ∈ openBox (z ∘ Sum.inl) (z ∘ Sum.inr) →
        ∃ y ∈ openBox (z ∘ Sum.inl) (z ∘ Sum.inr), y ∈ S) → x ∈ S) ∧
      (x ∈ S → ∀ j, -(1 : F) ≤ x j ∧ x j ≤ 1)) ↔
    closure S ⊆ S ∧ ∀ x ∈ S, ∀ j, -(1 : F) ≤ x j ∧ x j ≤ 1
  rw [forall_and]
  apply and_congr_left_iff.mpr
  intro _
  rw [Set.subset_def]
  apply forall_congr' fun x => ?_
  rw [mem_closure_iff_nhds_basis (nhds_openBox x)]
  simp only [and_comm]

theorem closed_cube_transfer : closedCubeTransferStatement.{u,v,w,z} := by
  intro F _ _ _ _ K _ _ _ _ E G hL hi e m n φ h
  rcases G with ⟨L, s, i, hiF, hiR, p⟩
  change L = E.language at hL
  subst L
  change i = E.inclusion at hi
  subst i
  let G : Expansion.{z,v,w} K := ⟨E.language, s, E.inclusion, hiF, hiR, p⟩
  have hp := (realize_fiberClosedCubeSentence E φ).mpr h
  letI := E.interpretation
  letI := s
  exact (realize_fiberClosedCubeSentence G φ).mp ((e.map_sentence _).mp hp)

/-- Apply elementary-diagram compactness in the language carrying both sets of names. -/
theorem expansion_compactness : expansionCompactnessStatement.{u,v,w,a} := by
  intro F _ _ _ _ E ho A T
  letI := E.interpretation
  dsimp only
  intro h
  obtain ⟨M, ⟨e⟩⟩ := JointGeometry.GEO13_Compactness.diagramCompactnessWithNames T h
  exact ⟨M, ⟨e⟩, elementary_expansion E ho _ e⟩

end

end JointGeometry.GEO13_ElementaryExpansion
