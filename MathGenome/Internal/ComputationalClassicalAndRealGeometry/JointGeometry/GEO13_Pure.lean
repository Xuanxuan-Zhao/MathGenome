import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Pure
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RCFFactors
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ComplexClosed

namespace JointGeometry.GEO13_Pure

open FirstOrder Set OrderedRing
open FirstOrder.Language (BoundedFormula orderRel)
open Specs.JointGeometry.GEO13_OMin

universe u i
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

private abbrev L := orderedRingLanguage
local instance : L.Structure F := orderedRingStructure F

private def fromTerm {α : Type i} {n : ℕ} (v : α → Term F n) : L.Term α → Term F n
  | .var a => v a
  | .func f ts => match (show ringFunc _ ⊕ Empty from f) with
    | .inl .add => .add (fromTerm v (ts 0)) (fromTerm v (ts 1))
    | .inl .mul => .mul (fromTerm v (ts 0)) (fromTerm v (ts 1))
    | .inl .neg => .neg (fromTerm v (ts 0))
    | .inl .zero => .const 0
    | .inl .one => .const 1
    | .inr e => e.elim

omit [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem eval_fromTerm {α : Type i} {n : ℕ} (v : α → Term F n)
    (x : Fin n → F) (t : L.Term α) :
    (fromTerm v t).eval id x = t.realize (fun a => (v a).eval id x) := by
  induction t with
  | var => rfl
  | func f ts ih =>
    change ringFunc _ ⊕ Empty at f
    rcases f with f | e
    · cases f <;> simp only [fromTerm, Term.eval, ih] <;> rfl
    · exact e.elim

private def fromBounded {α : Type i} {n : ℕ} (v : α → Term F n) :
    {k : ℕ} → L.BoundedFormula α k → Formula F (n + k)
  | _, .falsum => .falsum
  | k, .equal p q =>
    let args := Sum.elim (fun a => (v a).rename (Fin.castAdd k)) (.var ∘ Fin.natAdd n)
    .atom .zero (.add (fromTerm args p) (.neg (fromTerm args q)))
  | k, .rel r ts => match (show Empty ⊕ orderRel _ from r) with
    | .inl e => e.elim
    | .inr .le =>
      let args := Sum.elim (fun a => (v a).rename (Fin.castAdd k)) (.var ∘ Fin.natAdd n)
      .neg (.atom .positive (.add (fromTerm args (ts 0)) (.neg (fromTerm args (ts 1)))))
  | _, .imp p q => .disj (.neg (fromBounded v p)) (fromBounded v q)
  | _, .all p => .all (fromBounded v p)

private theorem eval_fromTerm_append {α : Type i} {n k : ℕ}
    (v : α → Term F n) (x : Fin n → F) (y : Fin k → F) (t : L.Term (α ⊕ Fin k)) :
    (fromTerm (Sum.elim (fun a => (v a).rename (Fin.castAdd k)) (.var ∘ Fin.natAdd n)) t).eval
      id (Fin.append x y) = t.realize (Sum.elim (fun a => (v a).eval id x) y) := by
  rw [eval_fromTerm]
  congr 1
  funext a
  cases a <;> simp [Term.eval_rename, Term.eval, Function.comp_def]

private theorem realize_fromBounded {α : Type i} {n k : ℕ}
    (v : α → Term F n) (x : Fin n → F) (y : Fin k → F) (p : L.BoundedFormula α k) :
    (fromBounded v p).interpret id (Fin.append x y) ↔
      p.Realize (fun a => (v a).eval id x) y := by
  classical
  induction p with
  | falsum => rfl
  | equal p q =>
    simp only [fromBounded, Formula.interpret, Sign.holds, Term.eval, eval_fromTerm_append,
      ← sub_eq_add_neg, sub_eq_zero]
    rfl
  | rel r ts =>
    change Empty ⊕ orderRel _ at r
    rcases r with e | r
    · exact e.elim
    · cases r
      simp only [fromBounded, Formula.interpret, Sign.holds, Term.eval, eval_fromTerm_append,
        ← sub_eq_add_neg, sub_pos, not_lt]
      rfl
  | imp p q hp hq =>
    simp only [fromBounded, Formula.interpret, hp, hq, BoundedFormula.realize_imp, imp_iff_not_or]
  | all p hp =>
    simp only [fromBounded, Formula.interpret, BoundedFormula.realize_all, ← Fin.append_snoc, hp]


private def toTerm {α : Type i} {n : ℕ} (c : F → α) (v : Fin n → α) :
    Term F n → L.Term α
  | .const a => .var (c a)
  | .var j => .var (v j)
  | .add p q => (show L.Functions 2 from Sum.inl ringFunc.add).apply₂
      (toTerm c v p) (toTerm c v q)
  | .mul p q => (show L.Functions 2 from Sum.inl ringFunc.mul).apply₂
      (toTerm c v p) (toTerm c v q)
  | .neg p => (show L.Functions 1 from Sum.inl ringFunc.neg).apply₁ (toTerm c v p)

omit [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem realize_toTerm {α : Type i} {n : ℕ}
    (c : F → α) (v : Fin n → α) (w : α → F) (p : Term F n) :
    (toTerm c v p).realize w = p.eval (w ∘ c) (w ∘ v) := by
  induction p with
  | const | var => rfl
  | add p q hp hq =>
    simp only [toTerm, Term.eval, ← hp, ← hq]
    rfl
  | mul p q hp hq =>
    simp only [toTerm, Term.eval, ← hp, ← hq]
    rfl
  | neg p hp =>
    simp only [toTerm, Term.eval, ← hp]
    rfl

private def toLE {α : Type i} (p q : L.Term α) : L.Formula α :=
  (show L.Relations 2 from Sum.inr orderRel.le).formula₂ p q

omit [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem realize_toLE {α : Type i} (p q : L.Term α) (w : α → F) :
    (toLE p q).Realize w ↔ p.realize w ≤ q.realize w := by
  rw [toLE, Language.Formula.realize_rel₂]
  rfl

private def toQF {α : Type i} {n : ℕ} (c : F → α) (v : Fin n → α) :
    Formula F n → L.Formula α
  | .atom .zero p => (toTerm c v p).equal (Language.Term.var (c 0))
  | .atom .negative p => (toLE (Language.Term.var (c 0)) (toTerm c v p)).not
  | .atom .positive p => (toLE (toTerm c v p) (Language.Term.var (c 0))).not
  | .falsum => ⊥
  | .verum => ⊤
  | .neg p => (toQF c v p).not
  | .conj p q => toQF c v p ⊓ toQF c v q
  | .disj p q => toQF c v p ⊔ toQF c v q
  | .ex _ | .all _ => ⊥

private theorem realize_toQF {α : Type i} {n : ℕ}
    (c : F → α) (v : Fin n → α) (w : α → F) (hc : w ∘ c = id)
    (p : Formula F n) (hp : p.IsQF) :
    (toQF c v p).Realize w ↔ p.interpret id (w ∘ v) := by
  have hz : w (c 0) = 0 := congrFun hc 0
  induction p with
  | atom s p =>
    cases s <;> simp [toQF, Formula.interpret, Sign.holds, realize_toLE, realize_toTerm, hc, hz]
  | falsum | verum => simp [toQF, Formula.interpret]
  | neg p ih =>
    simp only [toQF, Language.Formula.realize_not, Formula.interpret]
    exact not_congr (ih v hp)
  | conj p q ihp ihq =>
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hp
    simp only [toQF, Language.Formula.realize_inf, Formula.interpret]
    exact and_congr (ihp v hp) (ihq v hq)
  | disj p q ihp ihq =>
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hp
    simp only [toQF, Language.Formula.realize_sup, Formula.interpret]
    exact or_congr (ihp v hp) (ihq v hq)
  | ex | all => cases hp

theorem definableIffSemialgebraic : Specs.JointGeometry.GEO13_Pure.DefinableIffSemialgebraic.{u} := by
  intro F _ _ _ _ n S
  let A : Set F := Set.univ
  unfold Specs.JointGeometry.GEO13_OMin.Definable
  dsimp only [pureExpansion]
  change A.Definable L S ↔ IsSemialgebraic S
  rw [Set.definable_iff_exists_formula_sum]
  let c : F → A ⊕ Fin n := fun a => Sum.inl ⟨a, Set.mem_univ a⟩
  constructor
  · rintro ⟨p, rfl⟩
    let v : A ⊕ Fin n → Term F n := Sum.elim (fun a => .const a.val) .var
    obtain ⟨g, -, h⟩ := GEO13_QE.uniformElimination.{u, u}
    let q := fromBounded v p
    obtain ⟨hq, he⟩ := h q
    refine ⟨_, hq, fun x => Iff.trans ?_ (he (RingHom.id F) x).symm⟩
    have hh := realize_fromBounded v x (Fin.elim0 : Fin 0 → F) p
    have hv : (fun a => (v a).eval id x) = Sum.elim Subtype.val x := by
      funext a
      cases a <;> rfl
    change p.Realize (Sum.elim Subtype.val x) ↔ _
    unfold Language.Formula.Realize
    rw [show (default : Fin 0 → F) = Fin.elim0 from Subsingleton.elim _ _]
    simpa [q, hv, Fin.append_elim0, Formula.realize] using hh.symm
  · rintro ⟨p, hp, he⟩
    refine ⟨toQF c Sum.inr p, Set.ext fun x => (he x).trans ?_⟩
    exact (realize_toQF c Sum.inr (Sum.elim Subtype.val x) rfl p hp).symm

private theorem definable_reindex {α β : Type i} (e : α ≃ β) (S : Set (α → F)) :
    Specs.JointGeometry.GEO13_OMin.Definable (pureExpansion F) S ↔
      Specs.JointGeometry.GEO13_OMin.Definable (pureExpansion F) {z : β → F | z ∘ e ∈ S} := by
  change (Set.univ : Set F).Definable L S ↔
    (Set.univ : Set F).Definable L ((fun z : β → F => z ∘ e) ⁻¹' S)
  constructor
  · exact fun h => h.preimage_comp e
  · intro h
    convert h.preimage_comp (⇑e.symm) using 1
    ext z
    simp [Function.comp_assoc]

theorem definableMapIffSemialgebraicMap :
    Specs.JointGeometry.GEO13_Pure.DefinableMapIffSemialgebraicMap.{u} := by
  intro F _ _ _ _ n m S f
  unfold Specs.JointGeometry.GEO13_OMin.DefinableMap IsSemialgebraicMap
  rw [definable_reindex finSumFinEquiv, ← definableIffSemialgebraic (graphOn f)]
  apply Iff.of_eq
  congr 1
  ext z
  change (∃ x : S, (fun i => z (finSumFinEquiv (Sum.inl i))) = x.val ∧
    (fun i => z (finSumFinEquiv (Sum.inr i))) = f x) ↔ ∃ x : S, Fin.append x.val (f x) = z
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, by rw [← hx, ← hy, Fin.append_castAdd_natAdd]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by ext i; simp, by ext i; simp⟩

theorem definableFamilyIffSemialgebraic :
    Specs.JointGeometry.GEO13_Pure.DefinableFamilyIffSemialgebraic.{u} := by
  intro F _ _ _ _ k n S
  rw [definable_reindex finSumFinEquiv, definableIffSemialgebraic]
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, fun a x => ?_⟩
    simpa [Function.comp_def, Set.mem_ofPred_eq] using h (Fin.append a x)
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, fun z => ?_⟩
    have e : Fin.append (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd k j)) = z :=
      Fin.append_castAdd_natAdd
    simpa [Function.comp_def, Set.mem_ofPred_eq, e] using
      h (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd k j))

open Polynomial SignType

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem eval_polynomialTerm {n : ℕ} (v : Fin n → F[X]) (p : Term F n) (a : F) :
    (p.eval C v).eval a = p.eval id (fun j => (v j).eval a) := by
  induction p <;> simp [Term.eval, *]

/-- Outside a finite set of cuts, the formula is constant on each
root-free interval along a polynomial parametrization of its coordinates. -/
private theorem exists_cuts {n : ℕ} (p : Formula F n) (hp : p.IsQF) (v : Fin n → F[X]) :
    ∃ cuts : Finset F, ∀ I : Set F, I.OrdConnected → (∀ x ∈ I, x ∉ cuts) →
      ∀ a ∈ I, ∀ b ∈ I,
        p.interpret id (fun j => (v j).eval a) ↔ p.interpret id (fun j => (v j).eval b) := by
  classical
  have hclosed := GEO13.algClosedAdjoinIOfRealClosed (R := F)
  induction p with
  | atom s p =>
    let q := p.eval C v
    have he (a : F) : p.eval id (fun j => (v j).eval a) = q.eval a :=
      (eval_polynomialTerm v p a).symm
    by_cases hq : q = 0
    · exact ⟨∅, fun I hI hcut a ha b hb => by simp [Formula.interpret, he, hq]⟩
    refine ⟨q.roots.toFinset, fun I hI hcut a ha b hb => ?_⟩
    have hs := @GEO13.sign_eq_on_root_free_interval F _ _ _ hclosed q I hI
      (fun x hx hr => hcut x hx (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hr))) a ha b hb
    cases s <;> simp only [Formula.interpret, Sign.holds, he]
    · rw [← sign_eq_neg_one_iff (a := q.eval a), ← sign_eq_neg_one_iff (a := q.eval b), hs]
    · rw [← sign_eq_zero_iff (a := q.eval a), ← sign_eq_zero_iff (a := q.eval b), hs]
    · rw [← sign_eq_one_iff (a := q.eval a), ← sign_eq_one_iff (a := q.eval b), hs]
  | falsum | verum => exact ⟨∅, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | neg p ih =>
    obtain ⟨cuts, h⟩ := ih hp v
    exact ⟨cuts, fun I hI hc a ha b hb => not_congr (h I hI hc a ha b hb)⟩
  | conj p q ihp ihq =>
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨cp, ep⟩ := ihp hp v
    obtain ⟨cq, eq⟩ := ihq hq v
    refine ⟨cp ∪ cq, fun I hI hc a ha b hb => and_congr (ep I hI ?_ a ha b hb)
      (eq I hI ?_ a ha b hb)⟩
    · exact fun x hx h => hc x hx (Finset.mem_union_left _ h)
    · exact fun x hx h => hc x hx (Finset.mem_union_right _ h)
  | disj p q ihp ihq =>
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨cp, ep⟩ := ihp hp v
    obtain ⟨cq, eq⟩ := ihq hq v
    refine ⟨cp ∪ cq, fun I hI hc a ha b hb => or_congr (ep I hI ?_ a ha b hb)
      (eq I hI ?_ a ha b hb)⟩
    · exact fun x hx h => hc x hx (Finset.mem_union_left _ h)
    · exact fun x hx h => hc x hx (Finset.mem_union_right _ h)
  | ex | all => cases hp

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem openInterval_ordConnected (a : WithBot F) (b : WithTop F) :
    (openInterval a b).OrdConnected :=
  Set.ordConnected_def.mpr (by
    intro x hx y hy z hz
    exact ⟨hx.1.trans_le (WithBot.coe_le_coe.mpr hz.1),
      (WithTop.coe_le_coe.mpr hz.2).trans_lt hy.2⟩)

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem exists_cut_interval (cuts : Finset F) (x : F) (hx : x ∉ cuts) :
    ∃ a ∈ insert ⊥ (cuts.image ((↑) : F → WithBot F)),
      ∃ b ∈ insert ⊤ (cuts.image ((↑) : F → WithTop F)),
        x ∈ openInterval a b ∧ ∀ y ∈ openInterval a b, y ∉ cuts := by
  classical
  let lo := cuts.filter (· < x)
  let hi := cuts.filter (x < ·)
  have halo : lo.max ∈ insert ⊥ (cuts.image ((↑) : F → WithBot F)) := by
    apply Finset.mem_insert.mpr
    rcases lo.eq_empty_or_nonempty with he | he
    · exact Or.inl (Finset.max_eq_bot.mpr he)
    · exact Or.inr (Finset.image_subset_image (Finset.filter_subset _ _) (Finset.max_mem_image_coe he))
  have hahi : hi.min ∈ insert ⊤ (cuts.image ((↑) : F → WithTop F)) := by
    apply Finset.mem_insert.mpr
    rcases hi.eq_empty_or_nonempty with he | he
    · exact Or.inl (Finset.min_eq_top.mpr he)
    · exact Or.inr (Finset.image_subset_image (Finset.filter_subset _ _) (Finset.min_mem_image_coe he))
  refine ⟨lo.max, halo, hi.min, hahi, ⟨?_, ?_⟩, ?_⟩
  · rcases lo.eq_empty_or_nonempty with he | he
    · simp [he]
    · obtain ⟨a, ha⟩ := Finset.max_of_nonempty he
      rw [ha, WithBot.coe_lt_coe]
      exact (Finset.mem_filter.mp (Finset.mem_of_max ha)).2
  · rcases hi.eq_empty_or_nonempty with he | he
    · simp [he]
    · obtain ⟨b, hb⟩ := Finset.min_of_nonempty he
      rw [hb, WithTop.coe_lt_coe]
      exact (Finset.mem_filter.mp (Finset.mem_of_min hb)).2
  · intro y hy hcut
    rcases lt_trichotomy y x with h | rfl | h
    · exact hy.1.not_ge (Finset.le_max (Finset.mem_filter.mpr ⟨hcut, h⟩))
    · exact hx hcut
    · exact hy.2.not_ge (Finset.min_le (Finset.mem_filter.mpr ⟨hcut, h⟩))

theorem pureIsOMinimal : Specs.JointGeometry.GEO13_Pure.PureIsOMinimal.{u} := by
  classical
  intro F _ _ _ _ S hS
  change Specs.JointGeometry.GEO13_OMin.Definable (pureExpansion F)
      {z : Fin 1 → F | z 0 ∈ S} at hS
  obtain ⟨p, hp, he⟩ := (definableIffSemialgebraic _).mp hS
  have hm (a : F) : a ∈ S ↔ p.interpret id (fun _ => a) := he (fun _ => a)
  obtain ⟨cuts, hc⟩ := exists_cuts p hp (fun _ => X)
  have hconst (I : Set F) (hI : I.OrdConnected) (hfree : ∀ x ∈ I, x ∉ cuts)
      (a : F) (ha : a ∈ I) (b : F) (hb : b ∈ I) : a ∈ S ↔ b ∈ S := by
    simpa only [hm, eval_X] using hc I hI hfree a ha b hb
  let lower := insert ⊥ (cuts.image ((↑) : F → WithBot F))
  let upper := insert ⊤ (cuts.image ((↑) : F → WithTop F))
  let intervals := (lower ×ˢ upper).filter (fun ab => openInterval ab.1 ab.2 ⊆ S)
  refine ⟨cuts.filter (· ∈ S), intervals, Set.ext fun x => ⟨?_, ?_⟩⟩
  · intro hx
    by_cases hxcut : x ∈ cuts
    · exact Or.inl (Finset.mem_filter.mpr ⟨hxcut, hx⟩)
    · obtain ⟨a, ha, b, hb, hxI, hI⟩ := exists_cut_interval cuts x hxcut
      have hsub : openInterval a b ⊆ S :=
        fun y hy => (hconst _ (openInterval_ordConnected a b) hI x hxI y hy).mp hx
      exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hsub⟩, hxI⟩)
  · rintro (hx | hx)
    · exact (Finset.mem_filter.mp hx).2
    · obtain ⟨ab, hab, hx⟩ := Set.mem_iUnion₂.mp hx
      exact (Finset.mem_filter.mp hab).2 hx

end JointGeometry.GEO13_Pure
