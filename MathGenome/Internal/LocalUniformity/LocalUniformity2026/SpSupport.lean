import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpSupport
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.AnchorCover
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpFailures

namespace LocalUniformity.SpSupport

open SpRecordsSpec SpRelationSpec SpFailuresSpec SpSupportSpec Finset
open scoped BigOperators Classical

noncomputable section

universe i u v w z

private theorem card_biUnion_real {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) :
    ((s.biUnion f).card : ℝ) ≤ ∑ i ∈ s, ((f i).card : ℝ) := by
  exact_mod_cast Finset.card_biUnion_le (s := s) (t := f)

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
  (G : ComparisonGraph X d V E C)

private theorem record_labels (e : E) :
    G.incidence.p e ∈ bandPrimes G.T ∧ G.incidence.q e ∈ bandPrimes G.T := by
  have aux {p : ℕ} (hp : GridDSpec.PrimeInBand G.T p) : p ∈ bandPrimes G.T := by
    unfold bandPrimes
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.lt_ceil).2 hp.2.2), hp⟩
  exact ⟨aux (G.comparison e).1, aux (G.comparison e).2.1⟩

private theorem support_count (U : Finset V) (I : Finset ℕ)
    (cover : ℕ → Finset (Finset (V × ℕ))) (α : ℝ) (hα : 0 ≤ α) :
    (∑ ℓ ∈ bandPrimes G.T, ((supportDiscarded G U I cover α ℓ).card : ℝ)) ≤
      ((G.J₀ : ℝ) * α) * (primeCount G.T : ℝ) ^ 2 *
        (∑ j ∈ I, ∑ F ∈ cover j, (F.card : ℝ)) := by
  classical
  let P := bandPrimes G.T
  let f := fun (b : V × ℕ) (p q : ℕ) =>
    ((univ : Finset E).filter fun e =>
      G.incidence.src e = b.1 ∧ G.incidence.p e = p ∧ G.incidence.q e = q).image
        (fun e => (b.2, e))
  let charge := fun (F : Finset (V × ℕ)) (p q : ℕ) =>
    if ((supported G U p q F).card : ℝ) < α * F.card then
      (supported G U p q F).biUnion (fun b => f b p q)
    else ∅
  have hcharge (F) (p q) : ((charge F p q).card : ℝ) ≤ (G.J₀ : ℝ) * α * F.card := by
    by_cases h : ((supported G U p q F).card : ℝ) < α * F.card
    · rw [show charge F p q = (supported G U p q F).biUnion (fun b => f b p q) by
        simp [charge, h]]
      calc
        _ ≤ ∑ b ∈ supported G U p q F, ((f b p q).card : ℝ) :=
          card_biUnion_real _ _
        _ ≤ ∑ _b ∈ supported G U p q F, (G.J₀ : ℝ) := by
          apply sum_le_sum
          intro b _
          exact_mod_cast (card_image_le.trans (G.multiplicity_le b.1 p q) :
            (f b p q).card ≤ G.J₀)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          calc
            _ ≤ (α * F.card) * G.J₀ := by gcongr
            _ = _ := by ring
    · simp only [charge, ite_eq_right h, card_empty, Nat.cast_zero]
      positivity
  let deleted := P.biUnion fun ℓ => (supportDiscarded G U I cover α ℓ).image (fun e => (ℓ, e))
  have hdel : (deleted.card : ℝ) =
      ∑ ℓ ∈ P, ((supportDiscarded G U I cover α ℓ).card : ℝ) := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := deleted) (t := P) (f := Prod.fst)
      (fun x hx => by
        obtain ⟨ℓ, hℓ, hx⟩ := mem_biUnion.mp hx
        obtain ⟨e, _, rfl⟩ := mem_image.mp hx
        exact hℓ)
    rw [hfib, Nat.cast_sum]
    apply sum_congr rfl
    intro ℓ hℓ
    congr 1
    have hset : deleted.filter (fun a => a.1 = ℓ) =
        (supportDiscarded G U I cover α ℓ).image (fun e => (ℓ, e)) := by
      ext ⟨r, e⟩
      simp [deleted, eq_comm (a := ℓ)]
      rintro rfl
      simp [hℓ]
    rw [hset]
    exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have hsub : deleted ⊆ I.biUnion (fun j => (cover j).biUnion fun F =>
      P.biUnion fun p => P.biUnion fun q => charge F p q) := by
    intro x hx
    obtain ⟨ℓ, _, hx⟩ := mem_biUnion.mp hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    obtain ⟨heU, j, hj, F, hF, hb, hlt⟩ := mem_filter.mp he
    obtain ⟨hp, hq⟩ := record_labels G e
    refine mem_biUnion.mpr ⟨j, hj, mem_biUnion.mpr ⟨F, hF,
      mem_biUnion.mpr ⟨_, hp, mem_biUnion.mpr ⟨_, hq, ?_⟩⟩⟩⟩
    simp only [charge, ite_eq_left hlt]
    exact mem_biUnion.mpr ⟨(G.incidence.src e, ℓ),
      mem_filter.mpr ⟨hb, e, heU, rfl, rfl, rfl⟩,
      mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl, rfl, rfl⟩, rfl⟩⟩
  rw [← hdel]
  calc
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ∑ j ∈ I, ∑ F ∈ cover j, ∑ p ∈ P, ∑ q ∈ P, (G.J₀ : ℝ) * α * F.card := by
      refine (card_biUnion_real _ _).trans (sum_le_sum fun j _ => ?_)
      refine (card_biUnion_real _ _).trans (sum_le_sum fun F _ => ?_)
      refine (card_biUnion_real _ _).trans (sum_le_sum fun p _ => ?_)
      exact (card_biUnion_real _ _).trans (sum_le_sum fun q _ => hcharge F p q)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, Finset.mul_sum]
      simp only [P, primeCount]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro F _
      ring

set_option maxHeartbeats 1000000 in
private theorem cover_on (U : Finset V) (H D ζ : ℝ) (c A C₀ : ℕ)
    (hmodel : GridDSpec.ControlledModel X G.lattice G.basis H)
    (hD : 2 ≤ D) (hζ : 0 < ζ)
    (hprime : (H * D) ^ C₀ ≤ ζ ^ 2 * (primeCount G.T : ℝ))
    (hcover : ∀ {V' : Type w} [Fintype V'] (W : WindowFamily X.toFilteredLieGroup V'),
      W.length = G.windows.length →
      let P := bandPrimes G.T
      let U' : Finset (V' × ℕ) := univ ×ˢ P
      let eligible' := U'.powerset.filter fun F =>
        IsCluster W G.basis G.lattice G.T D F ∧ ζ * (P.card : ℝ) ≤ (F.card : ℝ)
      ∃ (cover : Finset (Finset (V' × ℕ))) (exceptional : Finset (V' × ℕ)),
        (∀ F ∈ cover, F ⊆ U' ∧ IsCluster W G.basis G.lattice G.T (H ^ c * D) F) ∧
        ((∑ F ∈ cover, F.card : ℕ) : ℝ) ≤
          3 * (Fintype.card V' : ℝ) * (P.card : ℝ) +
            (H * D) ^ A * (Fintype.card V' : ℝ) / ζ ^ 3 ∧
        (∀ F ∈ eligible', ∀ x ∈ F, ∃ F' ∈ cover, x ∈ F' ∧ F.card ≤ F'.card) ∧
        exceptional ⊆ U' ∧
        (exceptional.card : ℝ) ≤ (H * D) ^ A * (Fintype.card V' : ℝ) / ζ ^ 3 ∧
        ∀ x ∈ U', x ∉ exceptional →
          IsCluster W G.basis G.lattice G.T (H ^ c * D)
            ((eligible'.filter fun F => x ∈ F).biUnion id)) :
    ∃ (cover : Finset (Finset (V × ℕ))) (exceptional : Finset (V × ℕ)),
      coverAt G U ζ D (H ^ c * D) (3 + (H * D) ^ A / (ζ ^ 3 * primeCount G.T)) cover ∧
      exceptional ⊆ members G U ∧
      (exceptional.card : ℝ) ≤ (H * D) ^ A * (U.card : ℝ) / ζ ^ 3 ∧
      ∀ x ∈ members G U, x ∉ exceptional →
        IsCluster G.windows G.basis G.lattice G.T (H ^ c * D)
          (((eligible G U ζ D).filter fun F => x ∈ F).biUnion id) := by
  let W : WindowFamily X.toFilteredLieGroup ↥U :=
    ⟨fun v => G.windows.left v, G.windows.length, G.windows.length_pos,
      fun v w h => G.windows.separated v w (fun e => h (Subtype.ext e)),
      fun v => G.windows.trajectory v, fun v => G.windows.adapted v⟩
  let f : (↥U × ℕ) ↪ (V × ℕ) :=
    ⟨fun x => (x.1.val, x.2), fun x y h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (Prod.snd : V × ℕ → ℕ) h)⟩
  let P := bandPrimes G.T
  let U' : Finset (↥U × ℕ) := univ ×ˢ P
  let el := U'.powerset.filter fun F =>
    IsCluster W G.basis G.lattice G.T D F ∧ ζ * (P.card : ℝ) ≤ (F.card : ℝ)
  have hu : U'.map f = members G U := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact mem_product.mpr ⟨y.1.property, (mem_product.mp hy).2⟩
    · intro hx
      obtain ⟨hv, hp⟩ := mem_product.mp hx
      exact mem_map.mpr ⟨(⟨x.1, hv⟩, x.2), mem_product.mpr ⟨mem_univ _, hp⟩, rfl⟩
  have hcl (F : Finset (↥U × ℕ)) (b : ℝ) :
      IsCluster W G.basis G.lattice G.T b F ↔
        IsCluster G.windows G.basis G.lattice G.T b (F.map f) := by
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
      exact h.2 x' hx' y' hy'
    · intro h
      exact ⟨h.1, fun x hx y hy =>
        h.2 (f x) (mem_map_of_mem f hx) (f y) (mem_map_of_mem f hy)⟩
  have liftF (F : Finset (V × ℕ)) (hF : F ⊆ members G U) :
      ∃ F' : Finset (↥U × ℕ), F' ⊆ U' ∧ F'.map f = F := by
    refine ⟨U'.filter fun x => f x ∈ F, filter_subset _ _, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp ha).2
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp (hu ▸ hF hx)
      exact mem_map_of_mem f (mem_filter.mpr ⟨ha, hx⟩)
  have elLift {F : Finset (V × ℕ)} (hF : F ∈ eligible G U ζ D) :
      ∃ F' ∈ el, F'.map f = F := by
    obtain ⟨hsub, hclF, hs⟩ := mem_filter.mp hF
    obtain ⟨F', hsub', hmap⟩ := liftF F (mem_powerset.mp hsub)
    have hcard : F'.card = F.card := by rw [← hmap, card_map]
    exact ⟨F', mem_filter.mpr ⟨mem_powerset.mpr hsub',
      (hcl F' D).2 (hmap ▸ hclF), by simpa [hcard, P, primeCount] using hs⟩, hmap⟩
  obtain ⟨cov, exc, hc, hcount, heach, hexc, hnum, hucl⟩ := hcover W rfl
  let cov' := cov.image (Finset.map f)
  have hm : 0 < (P.card : ℝ) := by
    have hp : 0 < (H * D) ^ C₀ := by have := hmodel.1; positivity
    by_contra! hbad
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ζ) hbad))
      (hp.trans_le hprime)
  refine ⟨cov', exc.map f, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨F', hF', rfl⟩ := mem_image.mp hF
    exact ⟨hu ▸ map_subset_map.mpr (hc F' hF').1, (hcl F' _).1 (hc F' hF').2⟩
  · dsimp [cov']
    rw [sum_image (fun _ _ _ _ h => map_injective f h)]
    simp_rw [card_map]
    have hh := hcount
    rw [Fintype.card_coe] at hh
    refine hh.trans_eq ?_
    change _ = (3 + (H * D) ^ A / (ζ ^ 3 * (P.card : ℝ))) * (U.card : ℝ) * P.card
    field_simp
    <;> ring
  · intro F hF x hx
    obtain ⟨F', hF', rfl⟩ := elLift hF
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    obtain ⟨J, hJ, hxJ, hs⟩ := heach F' hF' x' hx'
    exact ⟨J.map f, mem_image_of_mem _ hJ, mem_map_of_mem f hxJ, by simpa using hs⟩
  · exact hu ▸ map_subset_map.mpr hexc
  · simpa using hnum
  · intro x hx hxe
    obtain ⟨x', hx', rfl⟩ := mem_map.mp (hu ▸ hx)
    have hxc : x' ∉ exc := fun h => hxe (mem_map_of_mem f h)
    have h := hucl x' hx' hxc
    refine ⟨h.1, ?_⟩
    intro y hy z hz
    have lift_member {y : V × ℕ}
        (hy : y ∈ ((eligible G U ζ D).filter fun F => f x' ∈ F).biUnion id) :
        ∃ y' : ↥U × ℕ, (∃ F' ∈ el, x' ∈ F' ∧ y' ∈ F') ∧ f y' = y := by
      obtain ⟨F, hF, hyF⟩ := mem_biUnion.mp hy
      obtain ⟨F', hF', rfl⟩ := elLift (mem_filter.mp hF).1
      have hxF : x' ∈ F' := by
        obtain ⟨t, ht, heq⟩ := mem_map.mp (mem_filter.mp hF).2
        exact f.injective heq ▸ ht
      obtain ⟨y', hy', rfl⟩ := mem_map.mp hyF
      exact ⟨y', ⟨F', hF', hxF, hy'⟩, rfl⟩
    obtain ⟨y', hy', rfl⟩ := lift_member hy
    obtain ⟨z', hz', rfl⟩ := lift_member hz
    exact h.2 y' (by simpa only [el, U', P, mem_biUnion, mem_filter, id_eq, and_assoc] using hy')
      z' (by simpa only [el, U', P, mem_biUnion, mem_filter, id_eq, and_assoc] using hz')


private theorem threshold_count {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (t : ℝ) (ht : 0 < t) (b : ℝ)
    (hs : ∑ a ∈ s, f a ≤ t * b) :
    (((s.filter fun a => t < f a).card : ℕ) : ℝ) ≤ b := by
  classical
  let bad := s.filter fun a => t < f a
  apply (mul_le_mul_iff_of_pos_left ht).mp
  calc
    t * (bad.card : ℝ) = ∑ _a ∈ bad, t := by simp [mul_comm]
    _ ≤ ∑ a ∈ bad, f a := sum_le_sum fun a ha => (mem_filter.mp ha).2.le
    _ ≤ ∑ a ∈ s, f a := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a ha _ => hf a ha
    _ ≤ _ := hs

private theorem exception_fibers (U : Finset V) (exc : Finset (V × ℕ))
    (hexc : exc ⊆ members G U) :
    (∑ ell ∈ bandPrimes G.T, ((U.filter fun v => (v, ell) ∈ exc).card : ℝ)) =
      (exc.card : ℝ) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := bandPrimes G.T)
    (fun x hx => (mem_product.mp (hexc hx)).2), Nat.cast_sum]
  apply sum_congr rfl
  intro ell _
  congr 1
  let f : V ↪ V × ℕ := ⟨fun v => (v, ell), fun v w h => congrArg Prod.fst h⟩
  have hmap : (U.filter fun v => (v, ell) ∈ exc).map f = exc.filter fun x => x.2 = ell := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hv).2, rfl⟩
    · intro hx
      obtain ⟨hx, hxq⟩ := mem_filter.mp hx
      exact mem_map.mpr ⟨x.1, mem_filter.mpr ⟨(mem_product.mp (hexc hx)).1,
        by simpa only [← hxq] using hx⟩, Prod.ext rfl hxq.symm⟩
  rw [← hmap, card_map]

private theorem irregular_records (U : Finset V) (bad : Finset V) :
    (((recordsBetween G.incidence U U).filter (fun e => G.incidence.src e ∈ bad)).card : ℝ)
      ≤ (bad.card : ℝ) * (primeCount G.T : ℝ) ^ 2 * G.J₀ := by
  classical
  let P := bandPrimes G.T
  let I := G.incidence
  let f := fun (v : V) (p q : ℕ) =>
    (univ : Finset E).filter fun e => I.src e = v ∧ I.p e = p ∧ I.q e = q
  have hsub : (recordsBetween I U U).filter (fun e => I.src e ∈ bad) ⊆
      bad.biUnion (fun v => P.biUnion fun p => P.biUnion fun q => f v p q) := by
    intro e he
    obtain ⟨hp, hq⟩ := record_labels G e
    exact mem_biUnion.mpr ⟨I.src e, (mem_filter.mp he).2,
      mem_biUnion.mpr ⟨I.p e, hp, mem_biUnion.mpr ⟨I.q e, hq,
        mem_filter.mpr ⟨mem_univ _, rfl, rfl, rfl⟩⟩⟩⟩
  calc
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ∑ v ∈ bad, ∑ p ∈ P, ∑ q ∈ P, (G.J₀ : ℝ) := by
      refine (card_biUnion_real _ _).trans (sum_le_sum fun v _ => ?_)
      refine (card_biUnion_real _ _).trans (sum_le_sum fun p _ => ?_)
      exact (card_biUnion_real _ _).trans (sum_le_sum fun q _ => by
        exact_mod_cast G.multiplicity_le v p q)
    _ = _ := by simp [P, primeCount, pow_two, mul_assoc]

private theorem retain (U : Finset V) (I : Finset ℕ)
    (covers : ℕ → Finset (Finset (V × ℕ))) (Dcover : ℕ → ℝ)
    (exc : Finset (V × ℕ)) (K α : ℝ) (ell : Label G.T) :
    ∃ R : Finset E, goodRecords G U I covers Dcover exc K α ell R ∧
      ((recordsBetween G.incidence U U).card : ℝ) - R.card ≤
        2 * (((supportDiscarded G U I covers α ell).card : ℝ) +
          (discarded G I Dcover K ell).card +
          ((U.filter fun v => (v, (ell : ℕ)) ∈ exc).card : ℝ) *
            (primeCount G.T : ℝ) ^ 2 * G.J₀) := by
  classical
  let all := recordsBetween G.incidence U U
  let I₀ := G.incidence
  let srcBad := all.filter fun e => I₀.src e ∈ U.filter fun v => (v, (ell : ℕ)) ∈ exc
  let supBad := supportDiscarded G U I covers α ell
  let failBad := discarded G I Dcover K ell
  let bad := (supBad ∪ failBad) ∪ srcBad
  let deleted := bad ∪ bad.image I₀.reverse
  let R := all \ deleted
  have hr (e) : I₀.reverse e ∈ deleted ↔ e ∈ deleted := by
    simp only [deleted, mem_union, mem_image]
    constructor
    · rintro (h | ⟨f, hf, h⟩)
      · exact Or.inr ⟨_, h, I₀.reverse_involutive e⟩
      · exact Or.inl (I₀.reverse_involutive.injective h ▸ hf)
    · rintro (h | ⟨f, hf, rfl⟩)
      · exact Or.inr ⟨_, h, rfl⟩
      · exact Or.inl (by simpa only [I₀.reverse_involutive f] using hf)
  have hR : R ⊆ all := sdiff_subset
  have hreverse (e) (he : e ∈ R) : I₀.reverse e ∈ R := by
    obtain ⟨he, hne⟩ := mem_sdiff.mp he
    have h : I₀.src e ∈ U ∧ I₀.dst e ∈ U := (mem_filter.mp he).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
      rw [I₀.reverse_src, I₀.reverse_dst]; exact ⟨h.2, h.1⟩⟩, fun hh => hne ((hr e).mp hh)⟩
  have hgood (e) (he : e ∈ R) :
      (I₀.src e, (ell : ℕ)) ∉ exc ∧ e ∉ supBad ∧ e ∉ failBad := by
    obtain ⟨he, hne⟩ := mem_sdiff.mp he
    have hnb : e ∉ bad := fun h => hne (mem_union_left _ h)
    exact ⟨fun h => hnb (mem_union_right _ (mem_filter.mpr ⟨he,
      mem_filter.mpr ⟨(mem_filter.mp he).2.1, h⟩⟩)),
      fun h => hnb (mem_union_left _ (mem_union_left _ h)),
      fun h => hnb (mem_union_left _ (mem_union_right _ h))⟩
  refine ⟨R, ⟨hR, hreverse, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨hs, hsup, hf⟩ := hgood e he
    have hd := (hgood _ (hreverse e he)).1
    rw [I₀.reverse_src] at hd
    exact ⟨hs, hd, hsup, hf⟩
  · have hunion := card_union_le bad (bad.image I₀.reverse)
    have hbad := (card_union_le (supBad ∪ failBad) srcBad).trans
      (Nat.add_le_add_right (card_union_le supBad failBad) _)
    have him : (bad.image I₀.reverse).card ≤ bad.card := card_image_le
    have hdel : all \ R ⊆ deleted := by
      intro e he
      obtain ⟨ha, hn⟩ := mem_sdiff.mp he
      by_contra h
      exact hn (mem_sdiff.mpr ⟨ha, h⟩)
    have hcard := card_le_card hdel
    rw [card_sdiff_of_subset hR] at hcard
    have hc : (all.card : ℝ) - R.card ≤ (deleted.card : ℝ) := by
      rw [← Nat.cast_sub (card_le_card hR)]
      exact_mod_cast hcard
    have hdel' : (deleted.card : ℝ) ≤ 2 * (bad.card : ℝ) := by
      exact_mod_cast (show deleted.card ≤ 2 * bad.card by dsimp [deleted]; omega)
    have hb' : (bad.card : ℝ) ≤ supBad.card + failBad.card + srcBad.card := by
      exact_mod_cast hbad
    have hsrc := irregular_records G U (U.filter fun v => (v, (ell : ℕ)) ∈ exc)
    change (srcBad.card : ℝ) ≤ _ at hsrc
    linarith

private theorem neg_power (x : ℝ) (hx : 0 ≤ x) (r : ℕ) :
    x ^ (-(r : ℝ)) = (x ^ r)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

private theorem le_two_pow (l : ℕ) : (l : ℝ) + 4 ≤ (2 : ℝ) ^ (l + 3) := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [Nat.cast_succ, show l + 1 + 3 = (l + 3) + 1 by omega, pow_succ]
    linarith

set_option maxHeartbeats 500000 in
private theorem select_labels (U : Finset V) (I : Finset ℕ)
    (covers : ℕ → Finset (Finset (V × ℕ))) (Dout : ℕ → ℝ)
    (exceptional : Finset (V × ℕ)) (K R M S B c₀ β : ℝ)
    (labels : Finset ℕ) (seeds : ℕ → Finset V)
    (hR : 2 ≤ R) (hM4 : 4 ≤ M) (hRM : R ≤ M) (hMS : M ≤ S)
    (hB : B = M ^ (20 : ℕ)) (hJ : (G.J₀ : ℝ) ≤ R)
    (hc₀ : R⁻¹ ≤ c₀) (hβ : R⁻¹ ≤ β)
    (hn0 : 0 < (U.card : ℝ))
    (hmS : S ^ (1000 : ℕ) ≤ (primeCount G.T : ℝ))
    (hlabels : labels ⊆ bandPrimes G.T)
    (hlabelCard : (primeCount G.T : ℝ) / R ≤ (labels.card : ℝ))
    (hseeds : ∀ ell ∈ labels, seeds ell ⊆ U ∧
      2 * c₀ * (U.card : ℝ) ≤ ((seeds ell).card : ℝ))
    (hexc : exceptional ⊆ members G U)
    (hExcCard : (exceptional.card : ℝ) ≤ M * (U.card : ℝ) * S ^ (90 : ℕ))
    (supBound : ∀ α : ℝ, 0 ≤ α →
      (∑ ell ∈ bandPrimes G.T, ((supportDiscarded G U I covers α ell).card : ℝ)) ≤
        M ^ 4 * α * (U.card : ℝ) * (primeCount G.T : ℝ) ^ 3)
    (hfbound : ∀ ell : Label G.T, ((discarded G I Dout K ell).card : ℝ) ≤
        (U.card : ℝ) * (primeCount G.T : ℝ) ^ 2 / S ^ (200 : ℕ)) :
    let n : ℝ := U.card
    let m : ℝ := primeCount G.T
    ∃ θ : ℝ, B⁻¹ ≤ θ ∧ θ ≤ 1 ∧
      ∃ good : Finset ℕ, good ⊆ labels ∧ m / B ≤ (good.card : ℝ) ∧
        ∀ ell ∈ good, ∃ he : ell ∈ bandPrimes G.T,
          c₀ * n ≤ (((seeds ell).filter fun v => (v, ell) ∉ exceptional).card : ℝ) ∧
          ∀ α ∈ ({θ, S ^ (-(10 : ℝ))} : Finset ℝ), ∃ retained : Finset E,
            goodRecords G U I covers Dout exceptional K α ⟨ell, he⟩ retained ∧
            ((recordsBetween G.incidence U U).card : ℝ) - retained.card ≤
              (B * α + S ^ (-(100 : ℝ))) * n * m ^ 2 ∧
            (α = θ → ((recordsBetween G.incidence U U).card : ℝ) - retained.card ≤
              β * n * m ^ 2) := by
  classical
  intro n m
  have hR0 : 0 < R := by linarith only [hR]
  have hM0 : 0 < M := by linarith only [hM4]
  have hM1 : 1 ≤ M := by linarith only [hM4]
  have hS1 : 1 ≤ S := by linarith only [hMS, hM4]
  have hS0 : 0 < S := by linarith only [hS1]
  have hm0 : 0 < m := (pow_pos hS0 _).trans_le hmS
  let θ := (M ^ (10 : ℕ))⁻¹
  let αfine := S ^ (-(10 : ℝ))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hFine : 0 < αfine := Real.rpow_pos_of_pos hS0 _
  let bSup := fun (ell : ℕ) (α : ℝ) => ((supportDiscarded G U I covers α ell).card : ℝ)
  let bExc := fun ell : ℕ => (((U.filter fun v => (v, ell) ∈ exceptional).card : ℕ) : ℝ)
  let tSup := fun α : ℝ => M ^ 7 * α * n * m ^ 2
  let tExc := n / S ^ (300 : ℕ)
  have hR8 : 8 * R ≤ M ^ 3 := by
    calc
      _ ≤ M ^ 2 * M := by
        apply mul_le_mul (by nlinarith) hRM (by positivity) (by positivity)
      _ = _ := by ring
  have hmarkSup (α : ℝ) (hα : 0 < α) :
      ((labels.filter fun ell => tSup α < bSup ell α).card : ℝ) ≤ m / (8 * R) := by
    apply threshold_count labels (fun ell => bSup ell α)
      (fun ell _ => by dsimp [bSup]; positivity) (tSup α) (by dsimp [tSup]; positivity)
    calc
      _ ≤ ∑ ell ∈ bandPrimes G.T, bSup ell α :=
        sum_le_sum_of_subset_of_nonneg hlabels (fun ell _ _ => by dsimp [bSup]; positivity)
      _ ≤ _ := supBound α hα.le
      _ ≤ _ := by
        dsimp only [tSup]
        have hp : (8 * R) * (M ^ 4 * α * n * m ^ 3) ≤ M ^ 7 * α * n * m ^ 3 := calc
          _ ≤ M ^ 3 * (M ^ 4 * α * n * m ^ 3) := by gcongr
          _ = _ := by ring
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (show 0 < 8 * R by positivity)).mpr
        linarith only [show (M ^ 4 * α * n * m ^ 3) * (8 * R) ≤
          M ^ 7 * α * n * m ^ 2 * m by linarith only [hp]]
  have hmarkExc :
      ((labels.filter fun ell => tExc < bExc ell).card : ℝ) ≤ m / (8 * R) := by
    apply threshold_count labels bExc (fun ell _ => by dsimp [bExc]; positivity)
      tExc (by dsimp [tExc]; positivity)
    calc
      _ ≤ ∑ ell ∈ bandPrimes G.T, bExc ell :=
        sum_le_sum_of_subset_of_nonneg hlabels (fun ell _ _ => by dsimp [bExc]; positivity)
      _ = (exceptional.card : ℝ) := exception_fibers G U exceptional hexc
      _ ≤ M * n * S ^ (90 : ℕ) := hExcCard
      _ ≤ _ := by
        have hp : (8 * R) * M * S ^ (390 : ℕ) ≤ m := calc
          _ ≤ (S ^ (3 : ℕ)) * S * S ^ (390 : ℕ) := by
            gcongr
            exact hR8.trans (by gcongr)
          _ = S ^ (394 : ℕ) := by rw [← pow_succ, ← pow_add]
          _ ≤ m := (pow_le_pow_right₀ hS1 (by decide : 394 ≤ 1000)).trans hmS
        dsimp only [tExc]
        rw [div_mul_div_comm]
        apply (le_div_iff₀ (by positivity)).mpr
        have hh := mul_le_mul_of_nonneg_left hp hn0.le
        rw [show (390 : ℕ) = 90 + 300 by decide, pow_add] at hh
        linarith only [hh]
  let bad₁ := labels.filter fun ell => tSup θ < bSup ell θ
  let bad₂ := labels.filter fun ell => tSup αfine < bSup ell αfine
  let bad₃ := labels.filter fun ell => tExc < bExc ell
  let bad := (bad₁ ∪ bad₂) ∪ bad₃
  let good := labels \ bad
  have hbad : bad ⊆ labels :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hbadCard : (bad.card : ℝ) ≤ 3 * (m / (8 * R)) := by
    have hi : bad.card ≤ bad₁.card + bad₂.card + bad₃.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have hi' : (bad.card : ℝ) ≤ bad₁.card + bad₂.card + bad₃.card := by exact_mod_cast hi
    linarith only [hi', hmarkSup θ hθ, hmarkSup αfine hFine, hmarkExc]
  have hgoodCard : m / (2 * R) ≤ (good.card : ℝ) := by
    dsimp only [good]
    rw [card_sdiff_of_subset hbad, Nat.cast_sub (card_le_card hbad)]
    rw [show m / (2 * R) = 4 * (m / (8 * R)) by ring]
    have h := hlabelCard
    rw [show m / R = 8 * (m / (8 * R)) by ring] at h
    linarith only [h, hbadCard, show 0 ≤ m / (8 * R) by positivity]
  have hpowS (i : ℕ) : M ^ i ≤ S ^ i := by gcongr
  have hθ₁ : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hM1)
  have hθB : B⁻¹ ≤ θ := by
    rw [hB]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hM1 (by decide))
  refine ⟨θ, hθB, hθ₁, good, sdiff_subset, ?_, ?_⟩
  · refine le_trans ?_ hgoodCard
    apply div_le_div_of_nonneg_left hm0.le (by positivity)
    exact (show 2 * R ≤ M ^ 3 by linarith only [hR8, hR0]).trans
      (hB ▸ pow_le_pow_right₀ hM1 (by decide))
  intro ell hgood
  obtain ⟨hℓ, hnBad⟩ := mem_sdiff.mp hgood
  have hel := hlabels hℓ
  have hn₁ : bSup ell θ ≤ tSup θ :=
    le_of_not_gt fun h => hnBad (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hℓ, h⟩)))
  have hn₂ : bSup ell αfine ≤ tSup αfine :=
    le_of_not_gt fun h => hnBad (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hℓ, h⟩)))
  have hn₃ : bExc ell ≤ tExc :=
    le_of_not_gt fun h => hnBad (mem_union_right _ (mem_filter.mpr ⟨hℓ, h⟩))
  obtain ⟨hseedSub, hseedNum⟩ := hseeds ell hℓ
  have hExcSeed : bExc ell ≤ c₀ * n := calc
    _ ≤ _ := hn₃
    _ ≤ n / R := by
      apply div_le_div_of_nonneg_left hn0.le hR0
      exact hRM.trans (hMS.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hS1 (by decide : 1 ≤ 300)))
    _ ≤ _ := by rw [div_eq_inv_mul]; gcongr
  refine ⟨hel, ?_, ?_⟩
  · let Sbad := (seeds ell).filter fun v => (v, ell) ∈ exceptional
    have hsub : Sbad ⊆ U.filter fun v => (v, ell) ∈ exceptional := by
      intro v hv
      obtain ⟨hv, hh⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hseedSub hv, hh⟩
    have hc : (Sbad.card : ℝ) ≤ bExc ell := Nat.cast_le.mpr (card_le_card hsub)
    have heq : (seeds ell).filter (fun v => (v, ell) ∉ exceptional) = seeds ell \ Sbad := by
      ext v
      simp only [Sbad, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [heq, card_sdiff_of_subset (filter_subset _ _),
      Nat.cast_sub (card_le_card (filter_subset _ _))]
    linarith only [hseedNum, hc, hExcSeed]
  · intro α hα
    have hα' : α = θ ∨ α = αfine := by simpa only [mem_insert, mem_singleton] using hα
    have hα0 : 0 ≤ α := by rcases hα' with rfl | rfl <;> positivity
    have hsup : bSup ell α ≤ tSup α := hα'.elim (fun e => e ▸ hn₁) (fun e => e ▸ hn₂)
    obtain ⟨retained, hg, hloss⟩ := retain G U I covers Dout exceptional K α ⟨ell, hel⟩
    have hJ' : (G.J₀ : ℝ) ≤ S := (hJ.trans hRM).trans hMS
    have hExcLoss : bExc ell * m ^ 2 * G.J₀ ≤ n * m ^ 2 / S ^ (200 : ℕ) := calc
      _ ≤ (n / S ^ (300 : ℕ)) * m ^ 2 * S := by gcongr
      _ = (n * m ^ 2) * (S / S ^ (300 : ℕ)) := by ring
      _ ≤ (n * m ^ 2) * (1 / S ^ (200 : ℕ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_div_iff₀ (pow_pos hS0 _) (pow_pos hS0 _), one_mul,
          ← pow_succ']
        exact pow_le_pow_right₀ hS1 (by decide)
      _ = _ := by ring
    have err : 4 / S ^ (200 : ℕ) ≤ (S ^ (100 : ℕ))⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hS0 _) (pow_pos hS0 _)]
      rw [show (200 : ℕ) = 100 + 100 by decide, pow_add]
      have hp : 4 ≤ S ^ (100 : ℕ) :=
        (hM4.trans hMS).trans (by
          simpa only [pow_one] using pow_le_pow_right₀ hS1 (by decide : 1 ≤ 100))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (pow_nonneg hS0.le 100)
    have loss : ((recordsBetween G.incidence U U).card : ℝ) - retained.card ≤
        (M ^ 8 * α + (S ^ (100 : ℕ))⁻¹) * n * m ^ 2 := by
      have hfail := hfbound ⟨ell, hel⟩
      have hsum : 2 * (bSup ell α + ((discarded G I Dout K ⟨ell, hel⟩).card : ℝ) +
          bExc ell * m ^ 2 * G.J₀) ≤
            2 * tSup α + (4 / S ^ (200 : ℕ)) * n * m ^ 2 := by
        linarith only [hsup, hfail, hExcLoss, show
          (4 / S ^ (200 : ℕ)) * n * m ^ 2 = 4 * (n * m ^ 2 / S ^ (200 : ℕ)) by ring]
      refine hloss.trans (hsum.trans ?_)
      dsimp only [tSup]
      have hcoe : 2 * M ^ 7 ≤ M ^ 8 := by
        rw [show M ^ (8 : ℕ) = M ^ (7 : ℕ) * M from pow_succ M 7, mul_comm (2 : ℝ) (M ^ (7 : ℕ))]
        exact mul_le_mul_of_nonneg_left (by linarith only [hM4]) (pow_nonneg hM0.le _)
      have h := mul_le_mul_of_nonneg_right hcoe
        (show 0 ≤ α * n * m ^ 2 by positivity)
      have h' := mul_le_mul_of_nonneg_right err (show 0 ≤ n * m ^ 2 by positivity)
      linarith only [h, h']
    refine ⟨retained, hg, loss.trans ?_, ?_⟩
    · have hneg : S ^ (-(100 : ℝ)) = (S ^ (100 : ℕ))⁻¹ := neg_power S hS0.le 100
      rw [hneg, hB]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hM1 (by decide : 8 ≤ 20)) hα0) le_rfl) hn0.le) (sq_nonneg m)
    · rintro rfl
      apply loss.trans
      have hθcoef : M ^ (8 : ℕ) * θ = (M ^ (2 : ℕ))⁻¹ := by
        dsimp only [θ]
        rw [show (10 : ℕ) = 8 + 2 by decide, pow_add, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt (pow_pos hM0 _)), one_mul]
      rw [hθcoef]
      have hp : (S ^ (100 : ℕ))⁻¹ ≤ (M ^ (2 : ℕ))⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact (hpowS 2).trans (pow_le_pow_right₀ hS1 (by decide))
      have hsum : (M ^ (2 : ℕ))⁻¹ + (S ^ (100 : ℕ))⁻¹ ≤ R⁻¹ := by
        calc
          _ ≤ 2 / M ^ (2 : ℕ) := by rw [div_eq_mul_inv]; linarith only [hp]
          _ ≤ M⁻¹ := by
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hM0]
            nlinarith
          _ ≤ R⁻¹ := inv_anti₀ hR0 hRM
      gcongr
      exact hsum.trans hβ

set_option maxHeartbeats 700000 in
theorem selectSupport :
    SpSupportSpec.supportStatement.{u,v,w,z} := by
  classical
  intro k d q₀
  obtain ⟨a, cf, hf⟩ := SpFailures.failureCounts.{u,v,w,z,0} k d
  obtain ⟨cc, c, ac, _, hc⟩ := AnchorCover.cover.{u,v,w} k d
  let q := q₀ + c + a
  let s := (q + 2 * c + 2) * (cc + ac + cf + 1) + 10
  refine ⟨20 * s, q, c, a, by dsimp [s]; omega, le_rfl, ?_⟩
  intro N X V E instV instE C G U H D₀ R c₀ c₂ β L₀ labels seeds n m S B
    hmodel hU hT hR hHR hinit hD₀ hJ hV hc₀ hc₂ hβ hBS hmS hlen
    hlabels hlabelCard hseeds
  unfold SupportSelection
  intro _ _ _ ζ Kc K D Dstar I Dbase Dout
  let M := R ^ (s * (L₀ + 3))
  have hB : B = M ^ 20 := by
    dsimp only [B, M]
    rw [← pow_mul]
    exact congrArg (fun t : ℕ => R ^ t) (by ac_rfl)
  have hR1 : 1 ≤ R := by linarith only [hR]
  have hR0 : 0 < R := by linarith only [hR]
  have hs10 : 10 ≤ s := by dsimp only [s]; omega
  have hsL : s ≤ s * (L₀ + 3) := by
    simpa only [mul_one] using (Nat.mul_le_mul_left s (show 1 ≤ L₀ + 3 by omega))
  have hs2 : 2 ≤ s * (L₀ + 3) := by omega
  have hM4 : 4 ≤ M := by
    calc
      _ = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ R ^ (2 : ℕ) := by gcongr
      _ ≤ _ := pow_le_pow_right₀ hR1 hs2
  have hM1 : 1 ≤ M := by linarith only [hM4]
  have hM0 : 0 < M := by linarith only [hM4]
  have hRM : R ≤ M := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hR1 (show 1 ≤ s * (L₀ + 3) by omega))
  have hMB : M ≤ B := by
    rw [hB]
    simpa only [pow_one] using (pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ (20 : ℕ)))
  have hMS := hMB.trans hBS
  have hS1 : 1 ≤ S := by linarith only [hM4, hMS]
  have hS0 : 0 < S := by linarith only [hS1]
  have hn0 : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hU)
  have hm0 : 0 < m := (pow_pos hS0 _).trans_le hmS
  have hH := hmodel.1
  have hH1 : 1 ≤ H := by linarith only [hH]
  have hH0 : 0 ≤ H := by linarith only [hH]
  have hDmin : 2 ≤ D₀ := G.diameter_ge.trans hinit
  have hKc : 1 ≤ Kc := one_le_pow₀ hH1
  have hD (j : ℕ) : D₀ ≤ D j :=
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ (one_le_pow₀ hH1))
  have hDbase (j : ℕ) : D₀ ≤ Dbase j := by
    dsimp only [Dbase]
    split
    · apply hD
    · exact (hD (L₀ + 2)).trans (le_mul_of_one_le_left (by linarith [hD (L₀ + 2)]) hKc)
  have hDmax (j : ℕ) : Dout j ≤ Kc * Dstar := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    dsimp only [Dbase]
    split
    · rename_i hj
      apply le_trans _ (le_mul_of_one_le_left (by linarith [hD (L₀ + 2)]) hKc)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hH1) hj) (by linarith only [hDmin])
    · exact le_rfl
  let e := (q + 2 * c + 2) * (L₀ + 3)
  have hbudget (r : ℕ) (hr : r ≤ cc + ac + cf + 1) :
      (H * (Kc * Dstar)) ^ r ≤ M := by
    have hsize : H * (Kc * Dstar) ≤ R ^ e := by
      calc
        _ = H * (H ^ c * (H ^ c * (D₀ * (H ^ q) ^ (L₀ + 2)))) := rfl
        _ ≤ R * (R ^ c * (R ^ c * (R * (R ^ q) ^ (L₀ + 2)))) := by gcongr
        _ = R ^ (1 + (c + (c + (1 + q * (L₀ + 2))))) := by
          simp only [pow_add, pow_mul, pow_one]
        _ ≤ R ^ e := by
          apply pow_le_pow_right₀ hR1
          calc
            _ = (2 * c + 2) * 1 + q * (L₀ + 2) := by ring
            _ ≤ (q + 2 * c + 2) * 1 + (q + 2 * c + 2) * (L₀ + 2) := by gcongr <;> omega
            _ = e := by dsimp only [e]; ring
    calc
      _ ≤ (R ^ e) ^ r := by gcongr
      _ = R ^ (e * r) := (pow_mul R e r).symm
      _ ≤ M := by
        apply pow_le_pow_right₀ hR1
        dsimp only [M, e, s]
        calc
          ((q + 2 * c + 2) * (L₀ + 3)) * r ≤
              ((q + 2 * c + 2) * (L₀ + 3)) * (cc + ac + cf + 1) := by gcongr
          _ ≤ _ := by
            rw [mul_right_comm (q + 2 * c + 2)]
            gcongr
            omega
  have hmaxM : Kc * Dstar ≤ M := calc
    _ ≤ H * (Kc * Dstar) := le_mul_of_one_le_left (by positivity) hH1
    _ ≤ M := by simpa only [pow_one] using hbudget 1 (by omega)
  have hcoverM (j r : ℕ) (hr : r ≤ cc + ac + cf + 1) :
      (H * Dbase j) ^ r ≤ M := by
    apply le_trans _ (hbudget r hr)
    have hbase_le : Dbase j ≤ Dout j :=
      le_mul_of_one_le_left (by linarith [hDbase j]) hKc
    gcongr
    exact hbase_le.trans (hDmax j)
  have hIq : (I.card : ℝ) ≤ M := calc
    _ = (L₀ : ℝ) + 4 := by simp [I]
    _ ≤ (2 : ℝ) ^ (L₀ + 3) := le_two_pow L₀
    _ ≤ R ^ (L₀ + 3) := by gcongr
    _ ≤ _ := pow_le_pow_right₀ hR1 (by simpa only [one_mul] using Nat.mul_le_mul_right (L₀ + 3) (show 1 ≤ s by omega))
  have hqM : H ^ q ≤ M := calc
    _ ≤ R ^ q := by gcongr
    _ ≤ M := by
      apply pow_le_pow_right₀ hR1
      have hqs : q ≤ s := calc
        _ ≤ q + 2 * c + 2 := by omega
        _ ≤ (q + 2 * c + 2) * (cc + ac + cf + 1) := by
          simpa only [mul_one] using Nat.mul_le_mul_left (q + 2 * c + 2) (show 1 ≤ cc + ac + cf + 1 by omega)
        _ ≤ s := by dsimp only [s]; omega
      exact hqs.trans hsL
  refine ⟨⟨hqM.trans hMB, fun j _ =>
    ⟨(le_mul_of_one_le_left (by linarith [hDbase j]) hKc : Dbase j ≤ Dout j)
      |>.trans ((hDmax j).trans (hmaxM.trans hMB)),
      (hDmax j).trans (hmaxM.trans hMB)⟩⟩, ?_⟩
  have hζeq : ζ = (S ^ (30 : ℕ))⁻¹ := neg_power S hS0.le 30
  have hζ0 : 0 < ζ := by rw [hζeq]; positivity
  have hζle : ζ ≤ 1 := by
    rw [hζeq]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hζ2 : ζ ^ 2 = (S ^ (60 : ℕ))⁻¹ := by
    rw [hζeq, inv_pow, ← pow_mul]
  have hζ3 : ζ ^ 3 = (S ^ (90 : ℕ))⁻¹ := by
    rw [hζeq, inv_pow, ← pow_mul]
  have hpowers (r : ℕ) (hr : r + 1 ≤ 1000) : M * S ^ r ≤ m := calc
    _ ≤ S * S ^ r := by gcongr
    _ = S ^ (r + 1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := (pow_le_pow_right₀ hS1 hr).trans hmS
  have hpband : ∀ p ∈ bandPrimes G.T, GridDSpec.PrimeInBand G.T p := by
    intro p hp
    unfold bandPrimes at hp
    exact (mem_filter.mp hp).2
  have hcovers (j : ℕ) : ∃ cov exc,
      coverAt G U ζ (Dbase j) (Dout j) 4 cov ∧
      exc ⊆ members G U ∧ (exc.card : ℝ) ≤ M * n * S ^ (90 : ℕ) ∧
      ∀ x ∈ members G U, x ∉ exc →
        IsCluster G.windows G.basis G.lattice G.T (Dout j)
          (((eligible G U ζ (Dbase j)).filter fun F => x ∈ F).biUnion id) := by
    have h₂ := hDmin.trans (hDbase j)
    have hₗ : (H * Dbase j) ^ cc * G.T ^ 3 ≤ G.windows.length := by
      apply le_trans _ hlen
      gcongr
      exact (hcoverM j cc (by omega)).trans hMB
    have hₚ : (H * Dbase j) ^ cc ≤ ζ ^ 2 * m := by
      rw [hζ2, inv_mul_eq_div]
      exact (hcoverM j cc (by omega)).trans
        ((le_div_iff₀ (pow_pos hS0 _)).mpr (hpowers 60 (by decide)))
    obtain ⟨cov, exc, hcov, hsub, hcard, hcluster⟩ :=
      cover_on G U H (Dbase j) ζ c ac cc hmodel h₂ hζ0 hₚ
        (fun W hW => hc cc le_rfl X W G.lattice G.basis H (Dbase j) G.T ζ
          (bandPrimes G.T) hmodel h₂ G.T_pos hζ0 hζle hpband (by rwa [hW]) hₚ)
    obtain ⟨hcov, htotal, heach⟩ := hcov
    have hpow := hcoverM j ac (by omega)
    have hfrac : (H * Dbase j) ^ ac / (ζ ^ 3 * m) ≤ 1 := by
      rw [hζ3, inv_mul_eq_div, div_le_one (by positivity)]
      exact hpow.trans ((le_div_iff₀ (pow_pos hS0 _)).mpr (hpowers 90 (by decide)))
    refine ⟨cov, exc, ⟨hcov, htotal.trans ?_, heach⟩, hsub, hcard.trans ?_, hcluster⟩
    · gcongr
      linarith
    · rw [hζ3, div_inv_eq_mul]
      gcongr
  choose covers exc hcov heU heCard heCluster using hcovers
  let exceptional := exc (L₀ + 3)
  have hmaxbase : Dbase (L₀ + 3) = Dstar := ite_eq_right (by omega)
  have hmaxout : Dout (L₀ + 3) = Kc * Dstar := by dsimp only [Dout]; rw [hmaxbase]
  have supBound (α : ℝ) (hα : 0 ≤ α) :
      (∑ ell ∈ bandPrimes G.T, ((supportDiscarded G U I covers α ell).card : ℝ)) ≤
        M ^ 4 * α * n * m ^ 3 := by
    have htot : (∑ j ∈ I, ∑ F ∈ covers j, (F.card : ℝ)) ≤ M * (4 * n * m) := by
      calc
        _ ≤ ∑ _j ∈ I, 4 * n * m := by
          apply sum_le_sum
          intro j _
          simpa only [Nat.cast_sum] using (hcov j).2.1
        _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr
    have hb := support_count G U I covers α hα
    change _ ≤ ((G.J₀ : ℝ) * α) * m ^ 2 *
      (∑ j ∈ I, ∑ F ∈ covers j, (F.card : ℝ)) at hb
    refine hb.trans ?_
    have h₄M : 4 ≤ M ^ (2 : ℕ) := by
      calc
        _ = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hM4]) _
    calc
      _ ≤ (M * α) * m ^ 2 * (M * (4 * n * m)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hJ.trans hRM) hα) (sq_nonneg m)) htot
            (sum_nonneg fun j _ => sum_nonneg fun F _ => Nat.cast_nonneg _) (by positivity)
      _ = (4 * M ^ 2) * α * n * m ^ 3 := by ring
      _ ≤ _ := by
        have hh : 4 * M ^ (2 : ℕ) ≤ M ^ (4 : ℕ) := by
          rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
          exact mul_le_mul_of_nonneg_right h₄M (sq_nonneg M)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh hα) hn0.le) (pow_nonneg hm0.le _)
  refine ⟨covers, exceptional, ?_, heU _, (heCard _).trans ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨h₁, h₂, h₃⟩ := hcov j
    exact ⟨h₁, h₂.trans (by gcongr; linarith), h₃⟩
  · gcongr
  · intro x hx hxe
    simpa only [hmaxbase, hmaxout] using heCluster (L₀ + 3) x hx hxe
  · intro α hα
    refine (supBound α hα).trans ?_
    gcongr
    rw [hB]
    exact pow_le_pow_right₀ hM1 (by decide)
  ·
    have hfbound (ell : Label G.T) : ((discarded G I Dout K ell).card : ℝ) ≤
        n * m ^ 2 / S ^ (200 : ℕ) := by
      have hh : (H * (Kc * Dstar)) ^ cf * G.T ^ 3 ≤ G.windows.length := by
        apply le_trans _ hlen
        gcongr
        exact (hbudget cf (by omega)).trans hMB
      have hdiam : G.diameter ≤ Kc * Dstar := hinit.trans
        ((hDbase 0).trans ((le_mul_of_one_le_left (by linarith [hDbase 0]) hKc :
          Dbase 0 ≤ Dout 0).trans (hDmax 0)))
      have count := (hf G H (Kc * Dstar) hmodel hdiam hT hh ell I Dout
        (fun j _ => ⟨hinit.trans ((hDbase j).trans
          (le_mul_of_one_le_left (by linarith [hDbase j]) hKc)), hDmax j⟩)).2
      have hsqrt : S ^ (500 : ℕ) ≤ m ^ (1 / 2 : ℝ) := calc
        _ = (S ^ (1000 : ℕ)) ^ (1 / 2 : ℝ) := by
          have h : (S ^ (1000 : ℝ)) ^ (1 / 2 : ℝ) = S ^ (500 : ℝ) := by
            rw [← Real.rpow_mul hS0.le, show (1000 : ℝ) * (1 / 2) = 500 by norm_num]
          simpa only [Real.rpow_ofNat] using h.symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hmS (by norm_num)
      have hm32 : m ^ (3 / 2 : ℝ) * S ^ (500 : ℕ) ≤ m ^ (2 : ℕ) := calc
        _ ≤ m ^ (3 / 2 : ℝ) * m ^ (1 / 2 : ℝ) := by gcongr
        _ = _ := by
          rw [← Real.rpow_add hm0, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
      have hJ' : (G.J₀ : ℝ) ≤ M := hJ.trans hRM
      have hV' : (Fintype.card V : ℝ) ≤ M * n := hV.trans (by gcongr)
      have hFailureRaw : ((discarded G I Dout K ell).card : ℝ) ≤ M ^ 5 * n * m ^ (3 / 2 : ℝ) := calc
        _ ≤ _ := count
        _ ≤ M * M * (M * M) * (M * n) * m ^ (3 / 2 : ℝ) := by
          change 2 * (I.card : ℝ) * ((G.J₀ : ℝ) * (H * (Kc * Dstar)) ^ cf) *
            (Fintype.card V : ℝ) * m ^ (3 / 2 : ℝ) ≤ _
          have h2 : (2 : ℝ) ≤ M := by linarith only [hM4]
          have hp := hbudget cf (by omega)
          gcongr
        _ = _ := by ring
      refine hFailureRaw.trans ((le_div_iff₀ (pow_pos hS0 _)).mpr ?_)
      calc
        _ ≤ S ^ (5 : ℕ) * n * m ^ (3 / 2 : ℝ) * S ^ (200 : ℕ) := by gcongr
        _ = n * (m ^ (3 / 2 : ℝ) * S ^ (205 : ℕ)) := by
          rw [show (205 : ℕ) = 5 + 200 by decide, pow_add]
          ring
        _ ≤ n * (m ^ (3 / 2 : ℝ) * S ^ (500 : ℕ)) := by gcongr <;> norm_num
        _ ≤ _ := by gcongr
    exact select_labels G U I covers Dout exceptional K R M S B c₀ β labels seeds
      hR hM4 hRM hMS hB hJ hc₀ hβ hn0 hmS hlabels hlabelCard
      (fun ell h => ⟨(hseeds ell h).1, (hseeds ell h).2.1⟩)
      (heU _) (heCard _) supBound hfbound

private theorem support_budget_envelope (A L₀ : ℕ) (C P t R : ℝ)
    (ht1 : 1 ≤ t) (htA : 4 * (A : ℝ) ≤ t) (hP : 0 < P)
    (hR : 2 ≤ R) (hRe : R ≤ Real.exp (t ^ C)) (hL : (L₀ : ℝ) ≤ t ^ P) :
    R ^ (A * (L₀ + 3)) ≤ Real.exp (t ^ (C + P + 1)) := by
  let Q := C + P + 1
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hP1 : 1 ≤ t ^ P := Real.one_le_rpow ht1 hP.le
  have hbExp : ((A * (L₀ + 3) : ℕ) : ℝ) * t ^ C ≤ t ^ Q := by
    push_cast
    calc
      _ ≤ (A : ℝ) * (4 * t ^ P) * t ^ C := by
        have h : (L₀ : ℝ) + 3 ≤ 4 * t ^ P := by linarith only [hP1, hL]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
          (Real.rpow_nonneg ht0 _)
      _ = (4 * (A : ℝ)) * t ^ P * t ^ C := by ring
      _ ≤ t * t ^ P * t ^ C := by gcongr
      _ = _ := by
        have htpos : 0 < t := zero_lt_one.trans_le ht1
        calc
          _ = t ^ (1 : ℝ) * t ^ P * t ^ C := by rw [Real.rpow_one]
          _ = t ^ (1 + P + C) := by rw [← Real.rpow_add htpos, ← Real.rpow_add htpos]
          _ = t ^ Q := by
            exact congrArg (fun x : ℝ => t ^ x) (by dsimp [Q]; ring)
  calc
    _ ≤ Real.exp (t ^ C) ^ (A * (L₀ + 3)) :=
      pow_le_pow_left₀ (by linarith only [hR]) hRe _
    _ = Real.exp (((A * (L₀ + 3) : ℕ) : ℝ) * t ^ C) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hbExp

theorem supportBudget : SpSupportSpec.supportBudgetStatement := by
  intro A C P hC hP
  let Q := C + P + 1
  let m := ⌈Q⌉₊
  let t₀ : ℝ := max 1 (max (4 * (A : ℝ)) (2 * ((m + 1).factorial : ℝ)))
  refine ⟨Q, t₀, by dsimp [Q]; linarith only [hC, hP], ?_⟩
  intro t R S T h L₀ ht hR hRe hL hS hT hh B
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have htA : 4 * (A : ℝ) ≤ t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htF : 2 * ((m + 1).factorial : ℝ) ≤ t :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hB : B ≤ Real.exp (t ^ Q) :=
    support_budget_envelope A L₀ C P t R ht1 htA hP hR hRe hL
  have hexp : t ^ Q ≤ Real.exp t / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have hQm : Q ≤ (m : ℝ) := Nat.le_ceil Q
    have hF : 0 < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc
      _ ≤ t ^ m * 2 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le ht1 hQm
      _ ≤ t ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        apply (le_div_iff₀ hF).mpr
        rw [mul_assoc, pow_succ]
        exact mul_le_mul_of_nonneg_left htF (pow_nonneg ht0 _)
      _ ≤ _ := Real.pow_div_factorial_le_exp t ht0 _
  have hBS : B ≤ S := hB.trans ((Real.exp_le_exp.mpr hexp).trans hS)
  have hT1 : 1 ≤ T := by
    have htExp : 1 ≤ Real.exp (Real.exp t / 2) := Real.one_le_exp (by positivity)
    exact htExp.trans (hS.trans hT)
  refine ⟨hB, hBS, ?_⟩
  calc
    _ ≤ T * T ^ (3 : ℕ) := mul_le_mul_of_nonneg_right (hBS.trans hT) (by positivity)
    _ = T ^ (4 : ℕ) := (pow_succ' T 3).symm
    _ ≤ _ := (pow_le_pow_right₀ hT1 (by decide : 4 ≤ 10)).trans hh

open Filter in
/-- Apply finite failure counting at each model before bounding the loss
uniformly in the scale. -/
theorem spectralSupport : SpSupportSpec.spectralSupportStatement.{u,v,w,z,i} := by
  classical
  intro k d q₀
  obtain ⟨A, q, c, a, hA, hq, finite⟩ := selectSupport.{u,v,w,z} k d q₀
  refine ⟨A, q, c, a, hA, hq, ?_⟩
  intro ι l x N X V E _ _ C G U H D₀ R c₀ c₂ β L₀ P labels seeds hx hY hh hR hP hdata
  obtain ⟨Q₀, hQ₀, hR⟩ := hR
  let Q := Q₀ + P + 1
  have hQ : 0 < Q := by dsimp [Q]; linarith
  refine ⟨Q, hQ, ?_⟩
  let S := fun i => SpScaleSpec.S (G i).Y (G i).windows.length
  let B := fun i => R i ^ (A * (L₀ i + 3))
  have hlog := Budget.logarithmicBudget l x (fun i => (G i).Y)
    (fun i => (G i).windows.length) hx hY hh
  have hS : Tendsto S l atTop := Real.tendsto_log_atTop.comp hlog.1
  have hStar : Tendsto (fun i => SpScaleSpec.tStar (x i)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hx))
  have hB : ∀ᶠ i in l, B i ≤ SpScaleSpec.spectralEnvelope Q (x i) := by
    filter_upwards [hdata, hR, hStar.eventually_ge_atTop 1,
      hStar.eventually_ge_atTop (4 * (A : ℝ))] with i hi hRi ht htA
    obtain ⟨_, _, hRmin, _, _, _, _, _, _, _, _, hL, _⟩ := hi
    exact support_budget_envelope A (L₀ i) Q₀ P _ _ ht htA hP hRmin
      ((le_abs_self _).trans hRi) hL
  have habs : SpScaleSpec.IsSpectralBound l x B := by
    refine ⟨Q, hQ, ?_⟩
    filter_upwards [hB, hdata] with i hi hd
    obtain ⟨_, _, hr, _⟩ := hd
    rwa [abs_of_nonneg (pow_nonneg (show 0 ≤ R i by linarith only [hr]) _)]
  have hBS := hlog.2.2.1 B habs 1 zero_lt_one
  filter_upwards [hdata, hB, hBS, hS.eventually_ge_atTop 1] with i hi hb hbs hs
  obtain ⟨hm, hn, hr, hH, hd, hd₀, hJ, hV, hc₀, hc₂, hβ, _, hST, hTh, hp, hsub, hcard, hseeds⟩ := hi
  rw [Real.rpow_one] at hbs
  have hbs' : B i ≤ S i := (le_abs_self _).trans hbs
  have hT : 1 ≤ (G i).T := hs.trans hST
  have hlen : B i * (G i).T ^ (3 : ℕ) ≤ (G i).windows.length := calc
    _ ≤ (G i).T * (G i).T ^ (3 : ℕ) :=
      mul_le_mul_of_nonneg_right (hbs'.trans hST) (by positivity)
    _ = (G i).T ^ (4 : ℕ) := (pow_succ' _ 3).symm
    _ ≤ _ := (pow_le_pow_right₀ hT (by decide : 4 ≤ 10)).trans hTh
  exact ⟨hb, finite (G i) (U i) (H i) (D₀ i) (R i) (c₀ i) (c₂ i) (β i)
    (L₀ i) (labels i) (seeds i) hm hn hT hr hH hd hd₀ hJ hV
    hc₀ hc₂ hβ hbs' hp hlen hsub hcard hseeds⟩

theorem coarseReach : SpSupportSpec.coarseReachStatement.{u,v,w,z} := by
  classical
  intro N k d X V E _ _ C G U c₀ t₀ c₁ L₀ seeds retained hU hseeds hregular hlayers
    hretained hreverse β hcut
  have hn : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hU)).ne'
  have hnormalize :
      β * (U.card : ℝ) * (primeCount G.T : ℝ) ^ 2 =
        SpReachSpec.cutConstant * density G U * c₁ * SpExpandSpec.graphScale G *
          (primeCount G.T : ℝ) ^ 2 / 4 := by
    dsimp only [β]
    field_simp
  rw [hnormalize] at hcut
  exact (hlayers retained hretained hreverse hcut).2 seeds hseeds hregular

end

end LocalUniformity.SpSupport
