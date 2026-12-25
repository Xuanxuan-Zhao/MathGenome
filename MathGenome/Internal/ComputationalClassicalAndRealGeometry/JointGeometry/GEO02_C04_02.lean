import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_02_Criterion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_01_Dickson
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_02

namespace JointGeometry.GEO02.ModuleBuchberger

open Specs.JointGeometry.GEO02.ModuleDefs
open Specs.JointGeometry.GEO02.ModuleDivision
open Specs.JointGeometry.GEO02.StandardTerms
open Specs.JointGeometry.GEO02.ModuleBuchberger
open scoped BigOperators

noncomputable section

variable {k : Type*} [Field k] {n r : ℕ} {o : TermOrder n r}

open private coeff_smul smul_shift shift sVector_mem bounded_of_zero pair_divisors
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_02_Criterion
open private support_shifted support_sub support_add shift_divisor termDegree_shift runs_zero
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01_Divide
open private sum_quotients_mem from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01

private theorem support_scale (c : k) (hc : c ≠ 0) (v : FreeModule k n r) :
    support (c • v) = support v := by
  ext t
  simp [coeff_smul, hc]

private theorem scale_ne (c : k) (hc : c ≠ 0) (v : FreeModule k n r) (hv : v ≠ 0) :
    c • v ≠ 0 := by
  intro h
  obtain ⟨t, ht⟩ := support_nonempty v hv
  rw [← support_scale c hc v, h, mem_support] at ht
  exact ht (by simp [coefficient])

private theorem leadingTerm_scale (c : k) (hc : c ≠ 0) (v : FreeModule k n r)
    (hv : v ≠ 0) (hcv : c • v ≠ 0) :
    leadingTerm o (c • v) hcv = leadingTerm o v hv := by
  apply @le_antisymm _ o.order.toPartialOrder
  · apply (ModuleDefs.leadingTerm_spec o v hv).2
    change leadingTerm o (c • v) hcv ∈ support v
    exact (support_scale c hc v) ▸ (ModuleDefs.leadingTerm_spec o _ hcv).1
  · apply (ModuleDefs.leadingTerm_spec o _ hcv).2
    change leadingTerm o v hv ∈ support (c • v)
    exact (support_scale c hc v).symm ▸ (ModuleDefs.leadingTerm_spec o v hv).1

private theorem lc_ne (o : TermOrder n r) (v : FreeModule k n r) (hv : v ≠ 0) :
    leadingCoefficient o v hv ≠ 0 :=
  (mem_support _ _).mp (ModuleDefs.leadingTerm_spec o v hv).1

theorem normalizeMonic : normalizationType := by
  intro k _ n r o v hv
  have hc := lc_ne o v hv
  have hne := scale_ne _ (inv_ne_zero hc) v hv
  refine ⟨hne, ?_⟩
  change coefficient ((leadingCoefficient o v hv)⁻¹ • v)
    (leadingTerm o ((leadingCoefficient o v hv)⁻¹ • v) hne) = 1
  rw [leadingTerm_scale _ (inv_ne_zero hc) _ hv hne, coeff_smul]
  exact inv_mul_cancel₀ hc

private theorem pop_descent (B : State k o) (i j : Fin B.size)
    (hp : (i, j) ∈ B.pending) : (B.pop i j).pending.card < B.pending.card :=
  Finset.card_erase_lt_of_mem hp

private theorem insert_basis_old (B : State k o) (i j l : Fin B.size)
    (v : FreeModule k n r) (hv : isMonic o v) :
    (B.insert i j v hv).basis l.castSucc = B.basis l :=
  Fin.snoc_castSucc (α := fun _ => FreeModule k n r) v B.basis l

private theorem insert_basis_last (B : State k o) (i j : Fin B.size)
    (v : FreeModule k n r) (hv : isMonic o v) :
    (B.insert i j v hv).basis (Fin.last B.size) = v :=
  Fin.snoc_last (α := fun _ => FreeModule k n r) v B.basis

private theorem insert_head_old (B : State k o) (i j l : Fin B.size)
    (v : FreeModule k n r) (hv : isMonic o v) :
    (B.insert i j v hv).head l.castSucc = B.head l := by
  unfold State.head heads
  generalize_proofs
  congr 1
  exact insert_basis_old B i j l v hv

private theorem insert_head_last (B : State k o) (i j : Fin B.size)
    (v : FreeModule k n r) (hv : isMonic o v) :
    (B.insert i j v hv).head (Fin.last B.size) = leadingTerm o v hv.1 := by
  unfold State.head heads
  generalize_proofs
  congr 1
  exact insert_basis_last B i j v hv

private theorem insert_generated (B : State k o) (i j : Fin B.size)
    (v : FreeModule k n r) (hv : isMonic o v) (hm : v ∈ generated B.basis) :
    generated (B.insert i j v hv).basis = generated B.basis := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨l, rfl⟩
    refine Fin.lastCases ?_ (fun t => ?_) l
    · change (B.insert i j v hv).basis (Fin.last B.size) ∈ generated B.basis
      rwa [insert_basis_last]
    · change (B.insert i j v hv).basis t.castSucc ∈ generated B.basis
      rw [insert_basis_old]
      exact Submodule.subset_span (Set.mem_range_self _)
  · rintro _ ⟨l, rfl⟩
    change B.basis l ∈ generated (B.insert i j v hv).basis
    rw [← insert_basis_old B i j l v hv]
    exact Submodule.subset_span (Set.mem_range_self _)

private theorem insert_headSpan (B : State k o) (i j : Fin B.size)
    (v : FreeModule k n r) (hv : isMonic o v)
    (hn : ∀ l, ¬ divides (B.head l) (leadingTerm o v hv.1)) :
    B.headSpan < (B.insert i j v hv).headSpan := by
  apply lt_of_le_not_ge
  · apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    change termVector (B.head l) ∈ (B.insert i j v hv).headSpan
    rw [← insert_head_old B i j l v hv]
    exact Submodule.subset_span (Set.mem_range_self _)
  · intro h
    have hmem : termVector (k := k) (leadingTerm o v hv.1) ∈ (B.insert i j v hv).headSpan := by
      rw [← insert_head_last B i j v hv]
      exact Submodule.subset_span (Set.mem_range_self _)
    obtain ⟨l, hl⟩ := (JointGeometry.GEO02.StandardTerms.memHeadSpan B.head _).mp (h hmem)
    exact hn l hl

/-- Dickson's lemma in the finitely many positions rules out infinite head-span growth. -/
private theorem headSpan_wf :
    WellFounded (fun C B : State k o => B.headSpan < C.headSpan) := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨F, hF⟩
  have hmono : Monotone (fun z => (F z).headSpan) :=
    monotone_nat_of_le_succ fun z => (hF z).le
  have hd z : ∃ t : Term n r,
      termVector (k := k) t ∈ (F (z+1)).headSpan ∧
      termVector (k := k) t ∉ (F z).headSpan := by
    by_contra! h
    apply (hF z).not_ge
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h _ (Submodule.subset_span (Set.mem_range_self i))
  choose t ht using hd
  let : WellQuasiOrderedLE (Finset (Fin r)) := Finite.to_wellQuasiOrderedLE
  obtain ⟨i, j, hij, hle, hpos⟩ := wellQuasiOrdered_le
    (fun z => ((t z).1, ({(t z).2} : Finset (Fin r))))
  have hdiv : divides (t i) (t j) :=
    ⟨Finset.mem_singleton.mp (hpos (Finset.mem_singleton_self _)), hle⟩
  have hi := hmono (Nat.succ_le_of_lt hij) (ht i).1
  obtain ⟨l, hl⟩ := (JointGeometry.GEO02.StandardTerms.memHeadSpan (F j).head _).mp hi
  exact (ht j).2 ((JointGeometry.GEO02.StandardTerms.memHeadSpan (F j).head _).mpr
    ⟨l, hl.1.trans hdiv.1, fun p => (hl.2 p).trans (hdiv.2 p)⟩)


private theorem support_remainder {s : ℕ} (G : Fin s → FreeModule k n r)
    (es : List (Entry k n r s)) {t : Term n r} (ht : t ∈ support (remainder es)) :
    ∃ e ∈ es, t ∈ support (contribution G e) := by
  induction es with
  | nil => simp [remainder] at ht
  | cons e es ih =>
    cases e with
    | inl entry =>
      obtain ⟨e, he, hte⟩ := ih ht
      exact ⟨e, List.mem_cons_of_mem _ he, hte⟩
    | inr w =>
      rcases support_add w (remainder es) ht with hw | htail
      · exact ⟨.inr w, List.mem_cons_self, hw⟩
      · obtain ⟨e, he, hte⟩ := ih htail
        exact ⟨e, List.mem_cons_of_mem _ he, hte⟩

private theorem critical_homogeneous (B : State k o) (i j : Fin B.size)
    (h : (B.head i).2 = (B.head j).2)
    (shifts : Fin r → ℤ) (hh : B.Homogeneous shifts) :
    isHomogeneous shifts (termDegree shifts (pairLCM B.head i j)) (B.critical i j h) := by
  have hmultiple (l : Fin B.size) (hd : divides (B.head l) (pairLCM B.head i j)) :
      isHomogeneous shifts (termDegree shifts (pairLCM B.head i j))
        (MvPolynomial.monomial ((pairLCM B.head i j).1 - (B.head l).1) (1 : k) • B.basis l) := by
    obtain ⟨d, hdeg⟩ := hh l
    have hlead := hdeg _ (ModuleDefs.leadingTerm_spec o (B.basis l) (B.nonzero l)).1
    intro t ht
    obtain ⟨u, hu, rfl⟩ := support_shifted ht
    let a := (pairLCM B.head i j).1 - (B.head l).1
    change termDegree shifts (multiplyTerm a u) = _
    calc
      _ = termDegree shifts (multiplyTerm a (B.head l)) := by
        rw [termDegree_shift, termDegree_shift, hdeg _ hu]
        exact congrArg _ hlead.symm
      _ = _ := congrArg (termDegree shifts) (shift_divisor hd)
  have hd := pair_divisors B.head i j h
  intro t ht
  exact (support_sub _ _ ht).elim (hmultiple i hd.1 t) (hmultiple j hd.2 t)

private theorem critical_insert (B : State k o) (i j l m : Fin B.size)
    (v : FreeModule k n r) (hv : isMonic o v)
    (h : ((B.insert i j v hv).head l.castSucc).2 = ((B.insert i j v hv).head m.castSucc).2)
    (h' : (B.head l).2 = (B.head m).2) :
    (B.insert i j v hv).critical l.castSucc m.castSucc h = B.critical l m h' := by
  let C := B.insert i j v hv
  change MvPolynomial.monomial (((C.head l.castSucc).1 ⊔ (C.head m.castSucc).1) -
      (C.head l.castSucc).1) (1 : k) • C.basis l.castSucc -
    MvPolynomial.monomial (((C.head l.castSucc).1 ⊔ (C.head m.castSucc).1) -
      (C.head m.castSucc).1) (1 : k) • C.basis m.castSucc = _
  simp only [C, insert_head_old, insert_basis_old]
  rfl

private theorem bounded_insert (B : State k o) (i j : Fin B.size)
    (v : FreeModule k n r) (hv : isMonic o v) (f : FreeModule k n r) (T : Term n r)
    (q : Fin B.size → Polynomial k n) (c : Polynomial k n)
    (heq : f = (∑ l, q l • B.basis l) + c • v)
    (hold : ∀ l a, a ∈ (q l).support → o.order.lt (multiplyTerm a (B.head l)) T)
    (hnew : ∀ a, a ∈ c.support → o.order.lt (multiplyTerm a (leadingTerm o v hv.1)) T) :
    BoundedRepresentation o (B.insert i j v hv).basis (B.insert i j v hv).nonzero f T := by
  let q' := Fin.snoc (α := fun _ => Polynomial k n) q c
  refine ⟨q', ?_, ?_⟩
  · change f = ∑ l : Fin (B.size + 1), q' l • (B.insert i j v hv).basis l
    rw [Fin.sum_univ_castSucc]
    simpa only [q', Fin.snoc_castSucc, Fin.snoc_last, insert_basis_old, insert_basis_last] using heq
  · intro l
    refine Fin.lastCases ?_ (fun m => ?_) l
    · change ∀ a ∈ (q' (Fin.last B.size)).support,
        o.order.lt (multiplyTerm a ((B.insert i j v hv).head (Fin.last B.size))) T
      simpa only [q', Fin.snoc_last, insert_head_last] using hnew
    · change ∀ a ∈ (q' m.castSucc).support,
        o.order.lt (multiplyTerm a ((B.insert i j v hv).head m.castSucc)) T
      simpa only [q', Fin.snoc_castSucc, insert_head_old] using hold m

private theorem insert_resolved (B : State k o) (i j : Fin B.size)
    (v : FreeModule k n r) (hv : isMonic o v)
    (hB : B.Resolved)
    (hnew : ∀ h : (B.head i).2 = (B.head j).2,
      BoundedRepresentation o (B.insert i j v hv).basis (B.insert i j v hv).nonzero
        (B.critical i j h) (pairLCM B.head i j)) :
    (B.insert i j v hv).Resolved := by
  intro l m
  refine Fin.lastCases ?_ (fun l => ?_) l
  · intro hp
    have hmem : (Fin.last B.size, m) ∈
        (Finset.univ : Finset (Fin (B.size + 1) × Fin (B.size + 1))).filter
          (fun p => p.1 = Fin.last B.size ∨ p.2 = Fin.last B.size) :=
      (Finset.mem_filter (p := fun p : Fin (B.size + 1) × Fin (B.size + 1) =>
        p.1 = Fin.last B.size ∨ p.2 = Fin.last B.size)).mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    exact (hp (Finset.mem_union_right _ hmem)).elim
  refine Fin.lastCases ?_ (fun m => ?_) m
  · intro hp
    have hmem : (l.castSucc, Fin.last B.size) ∈
        (Finset.univ : Finset (Fin (B.size + 1) × Fin (B.size + 1))).filter
          (fun p => p.1 = Fin.last B.size ∨ p.2 = Fin.last B.size) :=
      (Finset.mem_filter (p := fun p : Fin (B.size + 1) × Fin (B.size + 1) =>
        p.1 = Fin.last B.size ∨ p.2 = Fin.last B.size)).mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
    exact (hp (Finset.mem_union_right _ hmem)).elim
  intro hp h
  have h' : (B.head l).2 = (B.head m).2 := by
    simpa only [insert_head_old] using h
  rw [critical_insert B i j l m v hv h h']
  change BoundedRepresentation o _ _ _ (pairLCM (B.insert i j v hv).head l.castSucc m.castSucc)
  simp only [pairLCM, insert_head_old]
  change BoundedRepresentation o _ _ _ (pairLCM B.head l m)
  by_cases he : (l, m) = (i, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hnew h'
  · have hnp : (l, m) ∉ B.pending := by
      intro hm
      apply hp
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(l,m), Finset.mem_erase.mpr ⟨he, hm⟩, rfl⟩
    obtain ⟨q, hq, hb⟩ := hB l m hnp h'
    apply bounded_insert B i j v hv _ _ q 0
    · simpa using hq
    · exact hb
    · simp

private theorem pop_resolved (B : State k o) (i j : Fin B.size) (hB : B.Resolved)
    (hnew : ∀ h : (B.head i).2 = (B.head j).2,
      BoundedRepresentation o B.basis B.nonzero (B.critical i j h) (pairLCM B.head i j)) :
    (B.pop i j).Resolved := by
  intro l m hp h
  change (l,m) ∉ B.pending.erase (i,j) at hp
  change (B.head l).2 = (B.head m).2 at h
  change BoundedRepresentation o B.basis B.nonzero (B.critical l m h) (pairLCM B.head l m)
  by_cases he : (l,m) = (i,j)
  · obtain ⟨hl, hm⟩ := Prod.mk.inj he
    subst l
    subst m
    exact hnew h
  · exact hB l m (fun hm => hp (Finset.mem_erase.mpr ⟨he, hm⟩)) h


open JointGeometry.GEO02.ModuleDivision (divisionCorrect divisionQuotientBound divisionHomogeneous)

private theorem C_smul_vector (a : k) (v : FreeModule k n r) :
    (MvPolynomial.C a : Polynomial k n) • v = a • v := by
  funext j
  exact (MvPolynomial.smul_eq_C_mul (v j) a).symm

private theorem add_correct (B : State k o) (i j : Fin B.size)
    (h : (B.head i).2 = (B.head j).2) (es : List (Entry k n r B.size))
    (hrun : Runs o B.basis B.nonzero (B.critical i j h) es)
    (hn : remainder es ≠ 0) (hm : isMonic o (State.normalized (o := o) (remainder es) hn)) :
    let v := State.normalized (o := o) (remainder es) hn
    let C := B.insert i j v hm
    generated C.basis = generated B.basis ∧ B.headSpan < C.headSpan ∧
      (B.Resolved → C.Resolved) ∧ ∀ shifts, B.Homogeneous shifts → C.Homogeneous shifts := by
  intro v C
  let f := B.critical i j h
  let p := remainder es
  let c := leadingCoefficient o p hn
  have hc : c ≠ 0 := lc_ne o p hn
  have hv : v = c⁻¹ • p := rfl
  have hlead : leadingTerm o v hm.1 = leadingTerm o p hn := by
    change leadingTerm o (c⁻¹ • p) _ = _
    exact leadingTerm_scale c⁻¹ (inv_ne_zero hc) p hn _
  obtain ⟨heq, hnormal, hbound⟩ := divisionCorrect o B.basis B.nonzero B.monic f es hrun
  have hmem : p ∈ generated B.basis := by
    have hp : p = f - ∑ l, quotients es l • B.basis l := by
      change f = _ + p at heq
      rw [heq, add_sub_cancel_left]
    rw [hp]
    exact Submodule.sub_mem _ (sVector_mem o B.basis B.nonzero i j h)
      (sum_quotients_mem B.basis _)
  have hvc : v ∈ generated B.basis := by
    rw [hv, ← C_smul_vector]
    exact Submodule.smul_mem _ _ hmem
  refine ⟨insert_generated B i j v hm hvc, insert_headSpan B i j v hm ?_, ?_, ?_⟩
  · rw [hlead]
    exact hnormal _ (ModuleDefs.leadingTerm_spec o p hn).1
  · intro hB
    apply insert_resolved B i j v hm hB
    intro h'
    have hf : f ≠ 0 := by
      intro hz
      have hzrun : Runs o B.basis B.nonzero 0 es := hz ▸ hrun
      have hnil := runs_zero o B.basis B.nonzero hzrun
      exact hn (hnil ▸ rfl)
    have hlt := sVector_support_lt o B.basis B.nonzero B.monic i j h _
      (ModuleDefs.leadingTerm_spec o f hf).1
    apply bounded_insert B i j v hm f (pairLCM B.head i j) (quotients es) (MvPolynomial.C c)
    · have hscale : (MvPolynomial.C c : Polynomial k n) • v = p := by
        rw [C_smul_vector, hv, smul_smul, mul_inv_cancel₀ hc, one_smul]
      rwa [hscale]
    · intro l a ha
      exact @lt_of_le_of_lt _ o.order.toPreorder _ _ _
        ((divisionQuotientBound o B.basis B.nonzero B.monic f es hrun hf l).2 a ha) hlt
    · intro a ha
      have ha0 : a = 0 := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp ha) (MvPolynomial.coeff_C_of_ne_zero hne c)
      obtain ⟨e, he, hte⟩ := support_remainder B.basis es
        (ModuleDefs.leadingTerm_spec o p hn).1
      rw [ha0, hlead, show multiplyTerm 0 (leadingTerm o p hn) = leadingTerm o p hn by
        simp [multiplyTerm]]
      exact @lt_of_le_of_lt _ o.order.toPreorder _ _ _ (hbound hf e he _ hte) hlt
  · intro shifts hB l
    refine Fin.lastCases ?_ (fun m => ?_) l
    · rw [show C.basis (Fin.last B.size) = v from insert_basis_last B i j v hm, hv]
      have hdegrees := hB
      choose degrees hg using hdegrees
      refine ⟨termDegree shifts (pairLCM B.head i j), fun t ht => ?_⟩
      rw [support_scale _ (inv_ne_zero hc) p] at ht
      exact (divisionHomogeneous o B.basis B.nonzero B.monic shifts _ degrees f es hg
        (critical_homogeneous B i j h shifts hB) hrun).2 t ht
    · rw [show C.basis m.castSucc = B.basis m from insert_basis_old B i j m v hm]
      exact hB m

theorem stepCorrect : stepCorrectType := by
  intro k _ n r o B C hs
  cases hs with
  | skip i j hp h =>
    rename_i B
    exact ⟨rfl, Or.inr ⟨rfl, pop_descent B i j hp⟩,
      fun hB => pop_resolved B i j hB (fun h' => (h h').elim), fun _ hh => hh⟩
  | zero i j hp h es hrun hz =>
    rename_i B
    exact ⟨rfl, Or.inr ⟨rfl, pop_descent B i j hp⟩, fun hB => pop_resolved B i j hB
      (fun h' => bounded_of_zero o B.basis B.nonzero B.monic i j h' es hrun hz), fun _ hh => hh⟩
  | add i j hp h es hrun hn hm =>
    rename_i B
    obtain ⟨hg, hd, hr, hh⟩ := add_correct B i j h es hrun hn hm
    exact ⟨hg, Or.inl hd, hr, hh⟩

theorem termination : terminationType := by
  intro k _ n r o
  let measureHead (B : State k o) : Set.range (State.headSpan (k := k) (o := o)) :=
    ⟨B.headSpan, ⟨B, rfl⟩⟩
  have hsurj : Function.Surjective measureHead := by
    rintro ⟨_, B, rfl⟩
    exact ⟨B, rfl⟩
  have hwf : WellFounded (fun X Y : Set.range (State.headSpan (k := k) (o := o)) =>
      Y.val < X.val) :=
    (hsurj.wellFounded_iff (fun {_ _} => Iff.rfl)).mp headSpan_wf
  let R := Prod.lex ⟨_, hwf⟩ Nat.lt_wfRel
  apply (InvImage.wf (fun B : State k o => (measureHead B, B.pending.card)) R.wf).mono
  intro C B h
  rcases (stepCorrect h).2.1 with hd | ⟨heq, hc⟩
  · exact Prod.Lex.left _ _ hd
  · have he : measureHead B = measureHead C := Subtype.ext heq
    change Prod.Lex _ _ (measureHead C, C.pending.card) (measureHead B, B.pending.card)
    rw [he]
    exact Prod.Lex.right _ hc

/-- Division by the first available divisor implements one queue transition. -/
private def processPair (B : State k o) (i j : Fin B.size) (hp : (i, j) ∈ B.pending) :
    {C : State k o // State.Step B C} := by
  if h : (B.head i).2 = (B.head j).2 then
    let run := JointGeometry.GEO02.ModuleDivision.divideWith o B.basis B.nonzero B.monic
      (fun f hf => JointGeometry.GEO02.ModuleDivision.firstDivisor B.head (leadingTerm o f hf))
      (B.critical i j h)
    classical
    by_cases hz : remainder run.val = 0
    · exact ⟨B.pop i j, .zero B i j hp h run.val run.property hz⟩
    · let hm := normalizeMonic o (remainder run.val) hz
      exact ⟨B.insert i j _ hm, .add B i j hp h run.val run.property hz hm⟩
  else
    exact ⟨B.pop i j, .skip B i j hp h⟩

/-- Execute the queue until it is empty, recording reachability by actual division steps. -/
def completeState (B : State k o) :
    {C : State k o // Relation.ReflTransGen State.Step B C ∧ C.pending = ∅} :=
  (termination o).fix (C := fun X =>
    {C : State k o // Relation.ReflTransGen State.Step X C ∧ C.pending = ∅}) (fun X recur => by
    if h : X.pending.Nonempty then
      let p := Classical.choose h
      let Y := processPair X p.1 p.2 (Classical.choose_spec h)
      let C := recur Y.val Y.property
      exact ⟨C.val, (Relation.ReflTransGen.single Y.property).trans C.property.1, C.property.2⟩
    else
      exact ⟨X, .refl, Finset.not_nonempty_iff_eq_empty.mp h⟩) B

private theorem trace_correct {B C : State k o} (h : Relation.ReflTransGen State.Step B C) :
    generated C.basis = generated B.basis ∧ (B.Resolved → C.Resolved) ∧
      ∀ shifts, B.Homogeneous shifts → C.Homogeneous shifts := by
  induction h with
  | refl => exact ⟨rfl, id, fun _ h => h⟩
  | tail _ ht ih =>
    obtain ⟨hg, _, hr, hh⟩ := stepCorrect ht
    exact ⟨hg.trans ih.1, hr ∘ ih.2.1, fun shifts hB => hh shifts (ih.2.2 shifts hB)⟩

theorem completion : completionType := by
  intro k _ n r s o G hG hm
  let initial := State.start G hG hm
  let C := completeState initial
  obtain ⟨hg, hr, hh⟩ := trace_correct C.property.1
  have hresolved : C.val.Resolved := hr (fun i j hp => (hp (Finset.mem_univ _)).elim)
  have hall : SamePositionPairs o C.val.basis C.val.nonzero
      (BoundedRepresentation o C.val.basis C.val.nonzero) :=
    fun i j => hresolved i j (by rw [C.property.2]; exact Finset.notMem_empty _)
  have hGB := (boundedCriterion o C.val.basis C.val.nonzero C.val.monic).mpr hall
  refine ⟨C.val, C.property.1, C.property.2, hg ▸ hGB, ?_, ?_, hall,
    (existsDivisionCriterion o C.val.basis C.val.nonzero C.val.monic).mp hGB, hh⟩
  · intro i
    have hmem : C.val.basis i ∈ generated G := hg ▸ Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial k n)).mp hmem
    exact ⟨q, hq.symm⟩
  · intro j
    have hmem : G j ∈ generated C.val.basis := hg.symm ▸ Submodule.subset_span (Set.mem_range_self j)
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial k n)).mp hmem
    exact ⟨q, hq.symm⟩

theorem criterion : criterionType := divisionCriterion

end


section Coded

open _root_.JointGeometry (EffectiveField StorageOrder ScalarCoding)
open Specs.GEO02.Arithmetic (isZero)
open private emptyCode codedContribution codedContribution_denote codedDifference codedDifference_denote
  inspectHead inspect_none inspect_some inspect_mem headCode headCode_spec coeff_codedTerms
  mem_codedTerms monomialCode denote_monomialCode
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01_Divide
open private isZero_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
open private exponent_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage

variable {k : Type*} [Field k] {n r : ℕ} {o : TermOrder n r}
variable {E : EffectiveField k} {storage : StorageOrder n} {s : ℕ}

private abbrev Code (E : EffectiveField k) :=
  {a : ℕ // E.toScalarCoding.Valid a ∧ E.toScalarCoding.value a ≠ 0}

private def zeroVector : CodedVector E.toEffectiveRing storage r :=
  fun _ => emptyCode E.toEffectiveRing storage

private theorem zeroVector_denote :
    (zeroVector (E := E) (storage := storage) (r := r)).denote = 0 := by
  funext j
  simp [zeroVector, CodedVector.denote, emptyCode, _root_.JointGeometry.SparseStorage.denote]

private def oneCode (E : EffectiveField k) : Code E := by
  have h := E.toEffectiveRing.one_correct
  exact ⟨E.toEffectiveRing.oneCode, ⟨1, h⟩, by simp [ScalarCoding.value, h]⟩

private theorem oneCode_value : E.toScalarCoding.value (oneCode E).val = 1 := by
  simp [oneCode, ScalarCoding.value, E.toEffectiveRing.one_correct]

private def scaleCode (v : CodedVector E.toEffectiveRing storage r)
    (a : _root_.JointGeometry.Exponent n) (c : Code E) : CodedVector E.toEffectiveRing storage r :=
  codedContribution (fun _ : Fin 1 => v) (.inl (0, a, c.val)) c.property

private theorem scaleCode_denote (v : CodedVector E.toEffectiveRing storage r)
    (a : _root_.JointGeometry.Exponent n) (c : Code E) :
    (scaleCode v a c).denote =
      MvPolynomial.monomial (_root_.JointGeometry.Exponent.toFinsupp a)
        (E.toScalarCoding.value c.val) • v.denote :=
  codedContribution_denote (fun _ : Fin 1 => v) (.inl (0, a, c.val)) c.property

private def addCodeVectors (v w : CodedVector E.toEffectiveRing storage r) :
    CodedVector E.toEffectiveRing storage r := fun l =>
  let p := v l
  let q := w l
  let E' := E.toEffectiveRing
  ⟨JointGeometry.GEO02.Arithmetic.mergeAdd E' storage p.val q.val p.property q.property,
    (JointGeometry.GEO02.Arithmetic.mergeAddExact E' storage p.val q.val p.property q.property).1⟩

private theorem addCodeVectors_denote (v w : CodedVector E.toEffectiveRing storage r) :
    (addCodeVectors v w).denote = v.denote + w.denote := by
  funext l
  exact (JointGeometry.GEO02.Arithmetic.mergeAddExact _ _ _ _ (v l).property (w l).property).2

private def remainderCode (es : List (CodedEntry n r s))
    (hv : ∀ e ∈ es, e.Valid E.toScalarCoding) : CodedVector E.toEffectiveRing storage r :=
  match es with
  | [] => zeroVector
  | .inl _ :: tail => remainderCode tail (fun e he => hv e (List.mem_cons_of_mem _ he))
  | .inr (i, a, c) :: tail =>
    let tc := remainderCode tail (fun e he => hv e (List.mem_cons_of_mem _ he))
    have valid := hv (.inr (i, a, c)) List.mem_cons_self
    if h : isZero E.toEffectiveRing ⟨c, valid⟩ = true then tc
    else
      let m := codedContribution
        (fun _ : Fin s => (zeroVector : CodedVector E.toEffectiveRing storage r))
        (.inr (i, a, c)) ⟨valid, fun hz => h ((isZero_iff _).mpr hz)⟩
      addCodeVectors m tc

private theorem remainderCode_denote (es : List (CodedEntry n r s))
    (hv : ∀ e ∈ es, e.Valid E.toScalarCoding) :
    (remainderCode (storage := storage) es hv).denote =
      remainder (es.map (CodedEntry.denote E.toScalarCoding)) := by
  induction es with
  | nil => exact zeroVector_denote
  | cons e es ih =>
    rcases e with ⟨i, a, c⟩ | ⟨i, a, c⟩
    · exact ih _
    rw [remainderCode]
    split
    · rename_i hz
      have hc := (isZero_iff _).mp hz
      simp [CodedEntry.denote, remainder, hc, ih]
      funext l
      simp [singleTerm]
    · rw [addCodeVectors_denote, codedContribution_denote, ih]
      rfl

private theorem evaluateRow_zero {t : ℕ} (G : Fin t → FreeModule k n r) :
    evaluateRow G 0 = 0 := by
  simp [evaluateRow]

private theorem evaluateRow_add {t : ℕ} (G : Fin t → FreeModule k n r)
    (v w : FreeModule k n t) :
    evaluateRow G (v + w) = evaluateRow G v + evaluateRow G w := by
  simp [evaluateRow, add_smul, Finset.sum_add_distrib]

private theorem evaluateRow_sub {t : ℕ} (G : Fin t → FreeModule k n r)
    (v w : FreeModule k n t) :
    evaluateRow G (v - w) = evaluateRow G v - evaluateRow G w := by
  simp [evaluateRow, sub_smul, Finset.sum_sub_distrib]

private theorem evaluateRow_smul {t : ℕ} (G : Fin t → FreeModule k n r)
    (q : Polynomial k n) (v : FreeModule k n t) :
    evaluateRow G (q • v) = q • evaluateRow G v := by
  simp [evaluateRow, Finset.smul_sum, smul_smul]

private def unitRow {t : ℕ} (i : Fin t) : CodedVector E.toEffectiveRing storage t :=
  fun j => if j = i then
    monomialCode E.toEffectiveRing storage (fun _ => 0) (oneCode E).val (oneCode E).property
  else emptyCode E.toEffectiveRing storage

private theorem evaluateRow_unit {t : ℕ} (G : Fin t → FreeModule k n r) (i : Fin t) :
    evaluateRow G (unitRow (E := E) (storage := storage) i).denote = G i := by
  have hz : _root_.JointGeometry.Exponent.toFinsupp (fun _ : Fin n => 0) = 0 := by
    ext l
    simp [exponent_apply]
  have h (j : Fin t) : (unitRow (E := E) (storage := storage) i).denote j =
      if j = i then 1 else 0 := by
    by_cases hj : j = i
    · simp [unitRow, CodedVector.denote, hj, denote_monomialCode, oneCode_value, hz]
    · simp [unitRow, CodedVector.denote, hj, emptyCode, _root_.JointGeometry.SparseStorage.denote]
  simp [evaluateRow, h, ite_smul]

/-- Accumulate the quotient terms of a division on the existing coefficient rows. -/
private def quotientRows {t : ℕ} (W : Fin s → CodedVector E.toEffectiveRing storage t)
    (es : List (CodedEntry n r s)) (hv : ∀ e ∈ es, e.Valid E.toScalarCoding) :
    CodedVector E.toEffectiveRing storage t :=
  match es with
  | [] => zeroVector
  | .inr _ :: tail => quotientRows W tail (fun e he => hv e (List.mem_cons_of_mem _ he))
  | .inl (i, a, c) :: tail =>
    let tc := quotientRows W tail (fun e he => hv e (List.mem_cons_of_mem _ he))
    have valid := hv (.inl (i, a, c)) List.mem_cons_self
    if h : isZero E.toEffectiveRing ⟨c, valid⟩ = true then tc
    else addCodeVectors (scaleCode (W i) a ⟨c, valid, fun hz => h ((isZero_iff _).mpr hz)⟩) tc

private theorem evaluateRow_quotientRows {t : ℕ} (G : Fin t → FreeModule k n r)
    (W : Fin s → CodedVector E.toEffectiveRing storage t) (es : List (CodedEntry n r s))
    (hv : ∀ e ∈ es, e.Valid E.toScalarCoding) :
    evaluateRow G (quotientRows W es hv).denote =
      ∑ i, quotients (es.map (CodedEntry.denote E.toScalarCoding)) i • evaluateRow G (W i).denote := by
  induction es with
  | nil =>
    rw [quotientRows, zeroVector_denote, evaluateRow_zero]
    simp [quotients]
  | cons e es ih =>
    rcases e with ⟨i, a, c⟩ | ⟨i, a, c⟩
    · rw [quotientRows]
      split
      · rename_i hz
        rw [ih]
        simp [CodedEntry.denote, quotients, (isZero_iff _).mp hz]
      · rw [addCodeVectors_denote, evaluateRow_add, scaleCode_denote, evaluateRow_smul, ih]
        simp [CodedEntry.denote, quotients, add_smul, Finset.sum_add_distrib, ite_smul]
    · exact ih _

private def inverseHeadCode (v : CodedVector E.toEffectiveRing storage r)
    (e : Fin r × _root_.JointGeometry.Exponent n × ℕ) (hmem : e.2 ∈ (v e.1).val) :
    Code E := by
  have hc := (v e.1).property.2 _ hmem
  let iv := E.inv.run e.2.2 hc
  exact ⟨iv.val, ⟨_, iv.property⟩, by
    change (E.toScalarCoding.decode iv.val).getD 0 ≠ 0
    rw [iv.property]
    exact inv_ne_zero hc.2⟩

private def inverseHeadCodeOfInspect (v : CodedVector E.toEffectiveRing storage r)
    (e : Fin r × _root_.JointGeometry.Exponent n × ℕ) (he : inspectHead o v = some e) :
    Code E :=
  inverseHeadCode v e ((mem_codedTerms v e).mp (inspect_mem o v he))

private theorem inverseHeadCode_value (v : CodedVector E.toEffectiveRing storage r)
    (e : Fin r × _root_.JointGeometry.Exponent n × ℕ) (he : inspectHead o v = some e)
    (hn : v.denote ≠ 0) :
    E.toScalarCoding.value (inverseHeadCodeOfInspect v e he).val =
      (leadingCoefficient o v.denote hn)⁻¹ := by
  have hm := inspect_mem o v he
  obtain ⟨_, hh⟩ := inspect_some o v he
  have hcoef := coeff_codedTerms hm
  rw [hh] at hcoef
  change leadingCoefficient o v.denote hn = E.toScalarCoding.value e.2.2 at hcoef
  rw [hcoef]
  have hc := (v e.1).property.2 _ ((mem_codedTerms v e).mp hm)
  let iv := E.inv.run e.2.2 hc
  change (E.toScalarCoding.decode iv.val).getD 0 = _
  rw [iv.property]
  rfl

private def decideSamePosition (B : CodedState E storage o) (i j : Fin B.size) :
    Decidable ((B.denote.head i).2 = (B.denote.head j).2) := by
  let a := (headCode o (B.basis i) (B.nonzero i)).1
  let b := (headCode o (B.basis j) (B.nonzero j)).1
  have ha : a = (B.denote.head i).2 := congrArg Prod.snd (headCode_spec o (B.basis i) (B.nonzero i))
  have hb : b = (B.denote.head j).2 := congrArg Prod.snd (headCode_spec o (B.basis j) (B.nonzero j))
  if h : a = b then
    exact isTrue (ha.symm.trans (h.trans hb))
  else
    exact isFalse (fun he => h (ha.trans (he.trans hb.symm)))

private def criticalCombination {t : ℕ} (B : CodedState E storage o) (i j : Fin B.size)
    (v w : CodedVector E.toEffectiveRing storage t) : CodedVector E.toEffectiveRing storage t :=
  let a := (headCode o (B.basis i) (B.nonzero i)).2.1
  let b := (headCode o (B.basis j) (B.nonzero j)).2.1
  codedDifference
    (scaleCode v (fun l => max (a l) (b l) - a l) (oneCode E))
    (scaleCode w (fun l => max (a l) (b l) - b l) (oneCode E))

private def criticalCode (B : CodedState E storage o) (i j : Fin B.size) :
    CodedVector E.toEffectiveRing storage r :=
  criticalCombination B i j (B.basis i) (B.basis j)

private theorem criticalCombination_denote {t : ℕ} (B : CodedState E storage o) (i j : Fin B.size)
    (v w : CodedVector E.toEffectiveRing storage t) :
    (criticalCombination B i j v w).denote =
      MvPolynomial.monomial (((B.denote.head i).1 ⊔ (B.denote.head j).1) - (B.denote.head i).1) (1 : k) • v.denote -
      MvPolynomial.monomial (((B.denote.head i).1 ⊔ (B.denote.head j).1) - (B.denote.head j).1) (1 : k) • w.denote := by
  let a := (headCode o (B.basis i) (B.nonzero i)).2.1
  let b := (headCode o (B.basis j) (B.nonzero j)).2.1
  have ha (l) : (B.denote.head i).1 l = a l :=
    (congrArg (fun t : Term n r => t.1 l) (headCode_spec o (B.basis i) (B.nonzero i))).symm
  have hb (l) : (B.denote.head j).1 l = b l :=
    (congrArg (fun t : Term n r => t.1 l) (headCode_spec o (B.basis j) (B.nonzero j))).symm
  have he₁ : _root_.JointGeometry.Exponent.toFinsupp (fun l => max (a l) (b l) - a l) =
      ((B.denote.head i).1 ⊔ (B.denote.head j).1) - (B.denote.head i).1 := by
    ext l
    simp only [exponent_apply, Finsupp.tsub_apply, Finsupp.sup_apply, ha, hb]
  have he₂ : _root_.JointGeometry.Exponent.toFinsupp (fun l => max (a l) (b l) - b l) =
      ((B.denote.head i).1 ⊔ (B.denote.head j).1) - (B.denote.head j).1 := by
    ext l
    simp only [exponent_apply, Finsupp.tsub_apply, Finsupp.sup_apply, ha, hb]
  unfold criticalCombination
  rw [codedDifference_denote, scaleCode_denote, scaleCode_denote, oneCode_value, he₁, he₂]

private theorem criticalCode_denote (B : CodedState E storage o) (i j : Fin B.size)
    (h : (B.denote.head i).2 = (B.denote.head j).2) :
    (criticalCode B i j).denote = B.denote.critical i j h :=
  criticalCombination_denote B i j (B.basis i) (B.basis j)


private theorem code_snoc_denote {s : ℕ} (G : Fin s → CodedVector E.toEffectiveRing storage r)
    (v : CodedVector E.toEffectiveRing storage r) :
    (fun l => (Fin.snoc (α := fun _ => CodedVector E.toEffectiveRing storage r) G v l).denote) =
      Fin.snoc (α := fun _ => FreeModule k n r) (fun l => (G l).denote) v.denote := by
  funext l
  refine Fin.lastCases ?_ (fun j => ?_) l
  · simp
  · simp

private def codedPop (B : CodedState E storage o) (i j : Fin B.size) : CodedState E storage o :=
  {B with pending := B.pending.erase (i,j)}

private def codedInsert (B : CodedState E storage o) (i j : Fin B.size)
    (v : CodedVector E.toEffectiveRing storage r) (hv : isMonic o v.denote) :
    CodedState E storage o := by
  let G := Fin.snoc (α := fun _ => CodedVector E.toEffectiveRing storage r) B.basis v
  have hG (l : Fin (B.size + 1)) : isMonic o (G l).denote := by
    change isMonic o ((fun t => (G t).denote) l)
    rw [code_snoc_denote B.basis v]
    exact B.denote.snoc_monic v.denote hv l
  exact ⟨B.size + 1, G, fun l => (hG l).1, fun l => (hG l).2,
    ((B.pending.erase (i, j)).image (fun p => (p.1.castSucc, p.2.castSucc))) ∪
      (Finset.univ.filter (fun p => p.1 = Fin.last B.size ∨ p.2 = Fin.last B.size))⟩

private theorem codedInsert_denote (B : CodedState E storage o) (i j : Fin B.size)
    (v : CodedVector E.toEffectiveRing storage r) (hv : isMonic o v.denote)
    {w : FreeModule k n r} (hw : isMonic o w) (heq : v.denote = w) :
    (codedInsert B i j v hv).denote = B.denote.insert i j w hw := by
  subst w
  unfold codedInsert CodedState.denote State.insert
  generalize_proofs
  congr 1
  exact code_snoc_denote B.basis v

private theorem normalized_congr {v w : FreeModule k n r} (heq : v = w) (hv : v ≠ 0)
    (hw : w ≠ 0) : State.normalized (o := o) v hv = State.normalized (o := o) w hw := by
  subst w
  rfl

/-- The queue state equipped with rows over the original generators and their
indices in the current ordered list. -/
private structure TrackedState (G : Fin s → CodedVector E.toEffectiveRing storage r)
    (o : TermOrder n r) where
  state : CodedState E storage o
  rows : Fin state.size → CodedVector E.toEffectiveRing storage s
  rowIdentity : ∀ i, evaluateRow (fun j => (G j).denote) (rows i).denote = (state.basis i).denote
  originalIndex : Fin s → Fin state.size
  originalIdentity : ∀ j, (state.basis (originalIndex j)).denote = (G j).denote

private def trackStart (B : CodedState E storage o) : TrackedState B.basis o :=
  ⟨B, unitRow, evaluateRow_unit (fun i => (B.basis i).denote), id, fun _ => rfl⟩

private def trackedPop {G : Fin s → CodedVector E.toEffectiveRing storage r}
    (T : TrackedState G o) (i j : Fin T.state.size) : TrackedState G o :=
  {T with state := codedPop T.state i j}

private def trackedInsert {G : Fin s → CodedVector E.toEffectiveRing storage r}
    (T : TrackedState G o) (i j : Fin T.state.size) (v : CodedVector E.toEffectiveRing storage r)
    (hv : isMonic o v.denote) (row : CodedVector E.toEffectiveRing storage s)
    (hrow : evaluateRow (fun j => (G j).denote) row.denote = v.denote) : TrackedState G o := by
  refine ⟨codedInsert T.state i j v hv, Fin.snoc (α := fun _ => _) T.rows row, ?_,
    fun j => (T.originalIndex j).castSucc, ?_⟩
  · intro l
    refine Fin.lastCases ?_ (fun m => ?_) l
    · simpa [codedInsert] using hrow
    · simpa [codedInsert] using T.rowIdentity m
  · intro j
    simpa [codedInsert] using T.originalIdentity j

private def processCodedPair {G : Fin s → CodedVector E.toEffectiveRing storage r}
    (T : TrackedState G o) (i j : Fin T.state.size)
    (hp : (i, j) ∈ T.state.pending) :
    {U : TrackedState G o // State.Step T.state.denote U.state.denote} := by
  let B := T.state
  letI := decideSamePosition B i j
  if h : (B.denote.head i).2 = (B.denote.head j).2 then
    let run := JointGeometry.GEO02.ModuleDivision.divideCoded o B.basis B.nonzero B.monic
      (criticalCode B i j)
    have hrun : Runs o B.denote.basis B.denote.nonzero (B.denote.critical i j h) (run.val.map (CodedEntry.denote E.toScalarCoding)) :=
      (criticalCode_denote B i j h) ▸ run.property.2
    let R := remainderCode (storage := storage) run.val run.property.1
    have hR : R.denote = remainder (run.val.map (CodedEntry.denote E.toScalarCoding)) := remainderCode_denote _ _
    exact match he : inspectHead o R with
    | none =>
      ⟨trackedPop T i j, .zero B.denote i j hp h (run.val.map (CodedEntry.denote E.toScalarCoding)) hrun ((hR.symm).trans (inspect_none o R he))⟩
    | some e => by
      have hn : R.denote ≠ 0 := (inspect_some o R he).choose
      have hn' : remainder (run.val.map (CodedEntry.denote E.toScalarCoding)) ≠ 0 := fun hz => hn (hR.trans hz)
      let v := scaleCode R (fun _ => 0) (inverseHeadCodeOfInspect R e he)
      have hv : v.denote = State.normalized (o := o) R.denote hn := by
        unfold v
        rw [scaleCode_denote, inverseHeadCode_value R e he hn]
        have ha0 : _root_.JointGeometry.Exponent.toFinsupp (fun _ : Fin n => 0) = 0 := by
          ext l
          simp [exponent_apply]
        rw [ha0, MvPolynomial.monomial_zero', C_smul_vector]
        rfl
      have hm := normalizeMonic o (remainder (run.val.map (CodedEntry.denote E.toScalarCoding))) hn'
      have hveq := hv.trans (normalized_congr (o := o) hR hn hn')
      have hvm : isMonic o v.denote := hveq.symm ▸ hm
      let q := criticalCombination B i j (T.rows i) (T.rows j)
      have hq : evaluateRow (fun l => (G l).denote) q.denote = B.denote.critical i j h := by
        rw [criticalCombination_denote, evaluateRow_sub, evaluateRow_smul, evaluateRow_smul,
          T.rowIdentity, T.rowIdentity]
        rfl
      let coeffs := quotientRows T.rows run.val run.property.1
      have hcoeffs : evaluateRow (fun l => (G l).denote) coeffs.denote =
          ∑ l, quotients (run.val.map (CodedEntry.denote E.toScalarCoding)) l • B.denote.basis l := by
        simp only [coeffs, evaluateRow_quotientRows, T.rowIdentity]
        rfl
      let row := scaleCode (codedDifference q coeffs) (fun _ => 0) (inverseHeadCodeOfInspect R e he)
      have hrow : evaluateRow (fun l => (G l).denote) row.denote = v.denote := by
        have hdiv := (JointGeometry.GEO02.ModuleDivision.divisionCorrect o B.denote.basis
          B.denote.nonzero B.denote.monic _ _ hrun).1
        have hdiff : evaluateRow (fun l => (G l).denote) (codedDifference q coeffs).denote = R.denote := by
          rw [codedDifference_denote, evaluateRow_sub, hq, hcoeffs, hR]
          exact sub_eq_of_eq_add' hdiv
        simp only [row, v, scaleCode_denote, evaluateRow_smul, hdiff]
      refine ⟨trackedInsert T i j v hvm row hrow, ?_⟩
      change State.Step B.denote (codedInsert B i j v hvm).denote
      rw [codedInsert_denote B i j v hvm hm hveq]
      exact .add B.denote i j hp h (run.val.map (CodedEntry.denote E.toScalarCoding)) hrun hn' hm
  else
    exact ⟨trackedPop T i j, .skip B.denote i j hp h⟩

private def orderedPairs (s : ℕ) : List (Fin s × Fin s) :=
  (List.finRange s).flatMap fun i => (List.finRange s).map fun j => (i,j)

private theorem mem_orderedPairs (p : Fin s × Fin s) : p ∈ orderedPairs s :=
  List.mem_flatMap.mpr ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

private def completeTracked {G : Fin s → CodedVector E.toEffectiveRing storage r}
    (T : TrackedState G o) :
    {U : TrackedState G o //
      Relation.ReflTransGen State.Step T.state.denote U.state.denote ∧ U.state.pending = ∅} :=
  (InvImage.wf (fun X : TrackedState G o => X.state.denote) (termination o)).fix
    (C := fun X => {Y : TrackedState G o //
      Relation.ReflTransGen State.Step X.state.denote Y.state.denote ∧ Y.state.pending = ∅})
    (fun X recur =>
      match h : (orderedPairs X.state.size).find? (fun p => decide (p ∈ X.state.pending)) with
      | none => ⟨X, .refl, Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
          (List.find?_eq_none.mp h p (mem_orderedPairs p)) (decide_eq_true hp)⟩
      | some p =>
        have hp : p ∈ X.state.pending := of_decide_eq_true
          (List.find?_some (p := fun x => decide (x ∈ X.state.pending)) h)
        let N := processCodedPair X p.1 p.2 hp
        let C := recur N.val N.property
        ⟨C.val, (Relation.ReflTransGen.single N.property).trans C.property.1, C.property.2⟩)
    T

/-- Buchberger completion on sparse codes using the supplied field procedures. -/
def completeCoded (B : CodedState E storage o) :
    {C : CodedState E storage o //
      Relation.ReflTransGen State.Step B.denote C.denote ∧ C.pending = ∅} :=
  let T := completeTracked (trackStart B)
  ⟨T.val.state, T.property⟩

/-- Return both span certificates and rerun all eligible pairs on the final basis. -/
def completeCodedCertified : certifiedCompletionType := by
  intro k _ n r s E storage o G hG hm
  let initial : CodedState E storage o := ⟨s, G, hG, hm, Finset.univ⟩
  let T := completeTracked (trackStart initial)
  let B := T.val.state
  have correct := trace_correct T.property.1
  have hresolved : B.denote.Resolved := correct.2.1 (fun i j hp => (hp (Finset.mem_univ _)).elim)
  have hall : SamePositionPairs o B.denote.basis B.denote.nonzero
      (BoundedRepresentation o B.denote.basis B.denote.nonzero) :=
    fun i j => hresolved i j (by
      change (i,j) ∉ B.pending
      rw [T.property.2]
      exact Finset.notMem_empty _)
  have hGB := (boundedCriterion o B.denote.basis B.denote.nonzero B.denote.monic).mpr hall
  refine ⟨B, ?_, T.property.1, T.property.2, correct.1 ▸ hGB, correct.2.2⟩
  refine ⟨T.val.rows, fun j => unitRow (T.val.originalIndex j), T.val.rowIdentity, ?_, ?_⟩
  · intro j
    exact (evaluateRow_unit B.denote.basis (T.val.originalIndex j)).trans (T.val.originalIdentity j)
  · intro i j
    letI := decideSamePosition B i j
    if h : (B.denote.head i).2 = (B.denote.head j).2 then
      let run := JointGeometry.GEO02.ModuleDivision.divideCoded o B.basis B.nonzero B.monic
        (criticalCode B i j)
      have hrun : Runs o B.denote.basis B.denote.nonzero (B.denote.critical i j h)
          (run.val.map (CodedEntry.denote E.toScalarCoding)) :=
        (criticalCode_denote B i j h) ▸ run.property.2
      exact .zeroDivision h run.val run.property.1 hrun
        ((divisionCriterion o B.denote.basis B.denote.nonzero B.denote.monic).mp hGB i j h _ hrun)
    else
      exact .differentPosition h

theorem completeCodedCertified_state (G : Fin s → CodedVector E.toEffectiveRing storage r)
    (hG : ∀ i, (G i).denote ≠ 0)
    (hm : ∀ i, leadingCoefficient o (G i).denote (hG i) = 1) :
    (completeCodedCertified E storage o G hG hm).state =
      (completeCoded (⟨s, G, hG, hm, Finset.univ⟩ : CodedState E storage o)).val :=
  rfl

theorem codedCompletion : codedCompletionType := by
  intro k _ n r s E storage o G hG hm
  let C := completeCodedCertified E storage o G hG hm
  exact ⟨C.state, C.trace, C.finished, C.groebner⟩

end Coded

end JointGeometry.GEO02.ModuleBuchberger
