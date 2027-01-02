import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TypeRecords

namespace PC2D1.FND06.TypeRecords
namespace API
abbrev World := @PC2D1.FND06.TypeRecords.World
abbrev inV := @PC2D1.FND06.TypeRecords.inV
abbrev Domain := @PC2D1.FND06.TypeRecords.Domain
abbrev Inacc := @PC2D1.FND06.TypeRecords.Inacc
abbrev Expr := @PC2D1.FND06.TypeRecords.Expr
abbrev Name := @PC2D1.FND06.TypeRecords.Name
abbrev nameCode := @PC2D1.FND06.TypeRecords.nameCode
abbrev vectorCode := @PC2D1.FND06.TypeRecords.vectorCode
abbrev code := @PC2D1.FND06.TypeRecords.code
abbrev allowed := @PC2D1.FND06.TypeRecords.allowed
abbrev legal := @PC2D1.FND06.TypeRecords.legal
abbrev Fields := @PC2D1.FND06.TypeRecords.Fields
abbrev pack := @PC2D1.FND06.TypeRecords.pack
abbrev Record := @PC2D1.FND06.TypeRecords.Record
abbrev Stage := @PC2D1.FND06.TypeRecords.Stage
abbrev truth := @PC2D1.FND06.TypeRecords.truth
abbrev assign := @PC2D1.FND06.TypeRecords.assign
abbrev completeType := @PC2D1.FND06.TypeRecords.completeType
abbrev Realizes := @PC2D1.FND06.TypeRecords.Realizes
abbrev slots := @PC2D1.FND06.TypeRecords.slots
abbrev pr := @PC2D1.FND06.TypeRecords.pr
abbrev Elastic := @PC2D1.FND06.TypeRecords.Elastic
abbrev Lower := @PC2D1.FND06.TypeRecords.Lower
abbrev Over := @PC2D1.FND06.TypeRecords.Over
abbrev Rep := @PC2D1.FND06.TypeRecords.Rep
abbrev seedMem := @PC2D1.FND06.TypeRecords.seedMem
abbrev Image := @PC2D1.FND06.TypeRecords.Image
abbrev ExactStrength := @PC2D1.FND06.TypeRecords.ExactStrength
abbrev Stretch := @PC2D1.FND06.TypeRecords.Stretch
abbrev LowerClause := @PC2D1.FND06.TypeRecords.LowerClause
abbrev ElasticClause := @PC2D1.FND06.TypeRecords.ElasticClause
abbrev Hierarchy := @PC2D1.FND06.TypeRecords.Hierarchy
abbrev Exceeds := @PC2D1.FND06.TypeRecords.Exceeds
abbrev InternalNatCode := @PC2D1.FND06.TypeRecords.Internal.NatCode
abbrev InternalVec := @PC2D1.FND06.TypeRecords.Internal.Vec
abbrev InternalGet := @PC2D1.FND06.TypeRecords.Internal.Get
abbrev InternalInj := @PC2D1.FND06.TypeRecords.Internal.Inj
abbrev InternalTuple := @PC2D1.FND06.TypeRecords.Internal.Tuple
abbrev InternalMatch := @PC2D1.FND06.TypeRecords.Internal.Match
abbrev Internalpack := @PC2D1.FND06.TypeRecords.Internal.pack
abbrev Internallegal := @PC2D1.FND06.TypeRecords.Internal.legal
abbrev InternalRecord := @PC2D1.FND06.TypeRecords.Internal.Record
abbrev InternalElastic := @PC2D1.FND06.TypeRecords.Internal.Elastic
abbrev InternalLower := @PC2D1.FND06.TypeRecords.Internal.Lower
abbrev Internalslots := @PC2D1.FND06.TypeRecords.Internal.slots
abbrev Internalpr := @PC2D1.FND06.TypeRecords.Internal.pr
abbrev InternalL := @PC2D1.FND06.TypeRecords.Internal.L
abbrev InternalD := @PC2D1.FND06.TypeRecords.Internal.D
abbrev Internaltruth := @PC2D1.FND06.TypeRecords.Internal.truth
abbrev InternalRealizes := @PC2D1.FND06.TypeRecords.Internal.Realizes
abbrev InternalcompleteType := @PC2D1.FND06.TypeRecords.Internal.completeType
abbrev InternalLowerClause := @PC2D1.FND06.TypeRecords.Internal.LowerClause
abbrev InternalElasticClause := @PC2D1.FND06.TypeRecords.Internal.ElasticClause
abbrev InternalExceeds := @PC2D1.FND06.TypeRecords.Internal.Exceeds
abbrev Internalrename := @PC2D1.FND06.TypeRecords.Internal.rename
abbrev InternalStretch := @PC2D1.FND06.TypeRecords.Internal.Stretch
abbrev displayedLegal := @PC2D1.FND06.TypeRecords.displayedLegal
abbrev displayedTruth := @PC2D1.FND06.TypeRecords.displayedTruth
end API

universe u
variable {M : Type u} {W : World M} {n m : ℕ} {A : M → Stage M}
  {η δ : M} {x : Fin n → M} {a : Fields M n}

theorem Internal.Realizes.mem_iff {i t κ b c : M}
    (h : Internal.Realizes W A η δ i t κ b) :
    W.r c b ↔ Internal.legal W i κ c ∧ Internal.truth W (A η) η i κ δ t c := by
  change c ∈ {z | W.r z b} ↔ _
  rw [h.2.2.2.2]
  rfl

theorem Internal.Realizes.record {i t κ b : M}
    (h : Internal.Realizes W A η δ i t κ b) : Internal.Record W i κ b :=
  ⟨h.2.2.2.1.1, h.1, fun _ hc => (h.mem_iff.mp hc).1⟩

theorem Realizes.record (h : Realizes W A η δ x a) : Record W a :=
  Internal.Realizes.record h

theorem Realizes.displayed_iff (h : Realizes W A η δ x a)
    (φ : Expr (Name M n)) :
    W.r (code W (nameCode W) φ) a.body ↔
      displayedLegal W a.dom φ ∧ displayedTruth W η (A η) a.dom δ x φ :=
  Internal.Realizes.mem_iff h

theorem Realizes.contains (h : Realizes W A η δ x a)
    {φ : Expr (Name M n)} (hl : displayedLegal W a.dom φ)
    (ht : displayedTruth W η (A η) a.dom δ x φ) :
    W.r (code W (nameCode W) φ) a.body :=
  (h.displayed_iff φ).mpr ⟨hl, ht⟩

theorem Realizes.elastic_iff (h : Realizes W A η δ x a) :
    Elastic W a ↔
      let φ : Expr (Name M n) := .elastic .delta .domain Name.slot
      displayedLegal W a.dom φ ∧ displayedTruth W η (A η) a.dom δ x φ :=
  h.displayed_iff (.elastic .delta .domain Name.slot)

theorem Realizes.lower_iff (h : Realizes W A η δ x a)
    (p : Fin n ↪ Fin m) (w : Fields M m) :
    Lower W p w a ↔ W.r w.dom a.dom ∧
      let φ : Expr (Name M n) := .lower p (.param (pack W w)) .delta Name.slot
      displayedLegal W a.dom φ ∧ displayedTruth W η (A η) a.dom δ x φ :=
  and_congr_right fun _ => h.displayed_iff (.lower p (.param (pack W w)) .delta Name.slot)

theorem pr_same (h : Domain W a.dom) (hirr : ¬ W.r a.dom a.dom) :
    pr W a.dom a = {c | W.r c a.body} := by
  ext c
  constructor
  · rintro ⟨_, (⟨_, hc⟩ | ⟨hlt, _⟩)⟩
    · exact hc
    · exact (hirr hlt).elim
  · exact fun hc => ⟨h, Or.inl ⟨rfl, hc⟩⟩


/-- Recover both entries directly from the specified members, without
requiring a global choice of projections. -/
theorem World.pair_injective (W : World M) {a b c d : M}
    (h : W.pair a b = W.pair c d) : a = c ∧ b = d := by
  obtain ⟨s, hs, p, hp, ht⟩ := W.pairs a b
  obtain ⟨u, hu, q, hq, hv⟩ := W.pairs c d
  rw [h] at ht
  have hs' := (hv s).mp ((ht s).mpr (.inl rfl))
  have hc : W.r c s := hs'.elim
    (fun e => e.symm ▸ (hu c).mpr (.inl rfl))
    (fun e => e.symm ▸ (hq c).mpr (.inl rfl))
  have hac := (or_self_iff.mp ((hs c).mp hc)).symm
  subst c
  refine ⟨rfl, ?_⟩
  have hb : b = a ∨ b = d := by
    have hpb := (hp b).mpr (.inr rfl)
    rcases (hv p).mp ((ht p).mpr (.inr rfl)) with e|e
    · rw [e] at hpb
      exact .inl (or_self_iff.mp ((hu b).mp hpb))
    · rw [e] at hpb
      exact (hq b).mp hpb
  rcases hb with rfl|e
  · have hqd := (hq d).mpr (.inr rfl)
    rcases (ht q).mp ((hv q).mpr (.inr rfl)) with e|e
    · rw [e] at hqd
      exact (or_self_iff.mp ((hs d).mp hqd)).symm
    · rw [e] at hqd
      exact (or_self_iff.mp ((hp d).mp hqd)).symm
  · exact e

theorem World.num_injective (W : World M) : Function.Injective W.num := by
  have ltmem : ∀ i j : ℕ, i < j → W.r (W.num i) (W.num j) := by
    intro i j hij
    induction j with
    | zero => exact (Nat.not_lt_zero i hij).elim
    | succ j ih =>
      apply (W.succ j _).mpr
      exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij)).imp ih (congrArg W.num)
  have irr : ∀ i : ℕ, ¬ W.r (W.num i) (W.num i) := by
    intro i
    suffices ∀ j, j ≤ i → ¬ W.r (W.num i) (W.num j) from this i le_rfl
    intro j
    induction j with
    | zero => exact fun _ => W.zero _
    | succ j ih =>
      intro h hm
      rcases (W.succ j _).mp hm with h'|e
      · exact ih (Nat.le_of_succ_le h) h'
      · have ht := ltmem j i h
        rw [e] at ht
        exact ih (Nat.le_of_succ_le h) (e.symm ▸ ht)
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · have hm := ltmem i j h
    rw [e] at hm
    exact (irr j hm).elim
  · exact h
  · have hm := ltmem j i h
    rw [e] at hm
    exact (irr j hm).elim

/-- On the two displayed predicate families, interpreting the atom
after substitution uses exactly the stage relation of external truth. -/
theorem holds_lower {α : Type u} (S : Stage M) (f : α → M) (p : Fin n ↪ Fin m)
    (w d : α) (t : Fin n → α) :
    Internal.holds W S (code W f (.lower p w d t)) ↔ truth W η S f (.lower p w d t) := by
  rw [code, truth]
  constructor
  · rintro (⟨k, y, z, e, hk⟩ | ⟨b, e, hb⟩ | ⟨b, e, _⟩)
    · have he := (W.pair_injective e).1
      rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases W.num_injective he
    · rw [← (W.pair_injective e).2] at hb
      exact hb
    · cases W.num_injective (W.pair_injective e).1
  · exact fun h => .inr (.inl ⟨_, rfl, h⟩)

theorem holds_elastic {α : Type u} (S : Stage M) (f : α → M)
    (d k : α) (t : Fin n → α) :
    Internal.holds W S (code W f (.elastic d k t)) ↔ truth W η S f (.elastic d k t) := by
  rw [code, truth]
  constructor
  · rintro (⟨i, y, z, e, hi⟩ | ⟨b, e, _⟩ | ⟨b, e, hb⟩)
    · have he := (W.pair_injective e).1
      rcases hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases W.num_injective he
    · cases W.num_injective (W.pair_injective e).1
    · rw [← (W.pair_injective e).2] at hb
      exact hb
  · exact fun h => .inr (.inr ⟨_, rfl, h⟩)
end PC2D1.FND06.TypeRecords
