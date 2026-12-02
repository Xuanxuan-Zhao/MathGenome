import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Find
import Mathlib.Order.Preorder.Finite
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CyclicEndpointRelations
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AbsorberRules
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CyclicObstruction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LinkedAbsorber

/-! The endpoint relations in the proof of the prime-arity cyclic term theorem. -/

namespace TopicsUA.CSP

open UniversalAlgebra Relation

universe s u v

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B} {P : Set (A × B)}
  {p n : ℕ} {R : Set (Fin p → A)} {I : Set A}

private theorem map_fin_reflTransGen {r : B → B → Prop} (hr : ∀ x, r x x)
    {m : ℕ} (f : (Fin m → B) → B)
    (hf : ∀ a b, (∀ i, r (a i) (b i)) → r (f a) (f b))
    (a b : Fin m → B) (hab : ∀ i, ReflTransGen r (a i) (b i)) :
    ReflTransGen r (f a) (f b) := by
  induction m with
  | zero =>
    have : a = b := funext fun i => i.elim0
    subst b
    exact .refl
  | succ m ih =>
    have head : ReflTransGen r (f (Fin.cons (a 0) (Fin.tail a)))
        (f (Fin.cons (b 0) (Fin.tail a))) := by
      refine ReflTransGen.lift (fun x => f (Fin.cons x (Fin.tail a))) ?_ _ _ (hab 0)
      intro x y hxy
      apply hf
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hxy
      · simpa only [Fin.cons_succ] using hr (Fin.tail a j)
    have tail : ReflTransGen r (f (Fin.cons (b 0) (Fin.tail a)))
        (f (Fin.cons (b 0) (Fin.tail b))) := by
      refine ih (fun rest => f (Fin.cons (b 0) rest)) ?_ _ _ (fun i => hab i.succ)
      intro x y hxy
      apply hf
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hr (b 0)
      · simpa only [Fin.cons_succ] using hxy j
    simpa only [Fin.cons_self_tail] using head.trans tail

/-- In a subdirect compatible relation with a simple right factor, a fork forces linkedness. -/
theorem isLinked_of_fork {S : Signature.{s}} {A : Type u} {B : Type v} [Nonempty B]
    {M : Algebra S A} {N : Algebra S B} {P : Set (A × B)}
    (hP : IsCompatibleRelation M N P)
    (hsub : IsSubdirect P) (hsimple : N.IsSimple)
    (hfork : ∃ a b c, b ≠ c ∧ (a, b) ∈ P ∧ (a, c) ∈ P) :
    IsLinked P := by
  classical
  obtain ⟨hleft, hright⟩ := (isSubdirect_iff P).mp hsub
  let r (b c : B) := ∃ a, (a, b) ∈ P ∧ (a, c) ∈ P
  have hrefl : ∀ b, r b b := fun b => (hright b).imp fun _ hb => ⟨hb, hb⟩
  have hsymm {x y : B} (hxy : ReflTransGen r x y) : ReflTransGen r y x := by
    induction hxy with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨a, hx, hy⟩ := hstep
      exact (ReflTransGen.single ⟨a, hy, hx⟩).trans ih
  have hcompat : Compatible N r := by
    intro σ b c hbc
    choose a hb hc using hbc
    exact ⟨M.op σ a, hP σ (fun i => (a i, b i)) hb, hP σ (fun i => (a i, c i)) hc⟩
  let θ : Congruence N :=
    ⟨⟨ReflTransGen r, ⟨fun _ => .refl, fun h => hsymm h, fun h h' => h.trans h'⟩⟩,
      fun σ => map_fin_reflTransGen hrefl (N.op σ) (hcompat σ)⟩
  obtain ⟨a, b, c, hne, hb, hc⟩ := hfork
  have hbc : θ b c := ReflTransGen.single ⟨a, hb, hc⟩
  have htop : θ = ⊤ := (hsimple.2 θ).resolve_left fun hbot =>
    hne ((Congruence.bot_rel_iff b c).mp (hbot ▸ hbc))
  let G := bipartiteGraph P
  have rightReach {x y : B} (hxy : ReflTransGen r x y) :
      G.Reachable (.inr x) (.inr y) := by
    induction hxy with
    | refl => exact .rfl
    | tail _ hstep ih =>
      obtain ⟨w, hw₁, hw₂⟩ := hstep
      exact ih.trans ((show G.Adj (.inr _) (.inl w) from hw₁).reachable.trans
        (show G.Adj (.inl w) (.inr _) from hw₂).reachable)
  change G.Connected
  refine G.connected_iff_exists_forall_reachable.mpr ⟨.inr b, ?_⟩
  have reachableRight (d : B) : G.Reachable (.inr b) (.inr d) := by
    apply rightReach
    change θ b d
    rw [htop]
    exact Congruence.top_rel b d
  intro x
  cases x with
  | inl x =>
    obtain ⟨d, hxd⟩ := hleft x
    exact (reachableRight d).trans (show G.Adj (.inr d) (.inl x) from hxd).reachable
  | inr x => exact reachableRight x

private theorem add_nsmul_surjective (hp : p.Prime) [NeZero p] {d : Fin p} (hd : d ≠ 0)
    (x : Fin p) : Function.Surjective (fun k : ℕ => x + k • d) := by
  let : Fact p.Prime := ⟨hp⟩
  let e := ZMod.finEquiv p
  have he : e d ≠ 0 := fun h => hd (e.injective (h.trans e.map_zero.symm))
  intro y
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective ((e y - e x) / e d)
  refine ⟨k, e.injective ?_⟩
  change e (x + k • d) = e y
  rw [map_add, map_nsmul, nsmul_eq_mul, hk, div_mul_cancel₀ _ he, add_sub_cancel]

private theorem endpointPair_mem_at [Finite A] [NeZero p] (hR : IsCyclicObstruction M R)
    (h : n + 1 ≤ p) {a : Fin p → A} (ha : a ∈ R) (i : Fin p) :
    (a i, a (i + ⟨n, by omega⟩)) ∈ cyclicEndpointPairs R h := by
  let b := cyclicBlock i h a
  have hb : b ∈ cyclicPrefix R h := by
    rw [← cyclicBlock_image_eq_prefix hR.rotate_mem h i]
    exact ⟨a, ha, rfl⟩
  refine ⟨b, hb, ?_, ?_⟩
  · change a (0 + i) = a i
    rw [zero_add]
  · change a ((⟨n, by omega⟩ : Fin p) + i) = _
    rw [add_comm]

private theorem endpointPairs_hasFork [Finite A] (hR : IsCyclicObstruction M R)
    (hn : 0 < n) (h : n + 1 ≤ p) :
    ∃ a b c, b ≠ c ∧ (a, b) ∈ cyclicEndpointPairs R h ∧
      (a, c) ∈ cyclicEndpointPairs R h := by
  classical
  let : NeZero p := ⟨hR.prime.ne_zero⟩
  obtain ⟨a, ha⟩ := hR.nonempty
  have hnotinj : ¬ Function.Injective a := by
    intro hi
    have hcard := Nat.card_le_card_of_injective a hi
    rw [Nat.card_fin] at hcard
    exact (Nat.not_le_of_lt hR.card_lt) hcard
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnotinj
  let d : Fin p := ⟨n, by omega⟩
  have hd : d ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    change n = 0 at this
    omega
  by_contra hno
  have step (x y : Fin p) (hxy : a x = a y) : a (x + d) = a (y + d) := by
    by_contra hneq
    exact hno ⟨a x, a (x + d), a (y + d), hneq,
      endpointPair_mem_at hR h ha x, hxy.symm ▸ endpointPair_mem_at hR h ha y⟩
  have iterate (k : ℕ) : a (i + k • d) = a (j + k • d) := by
    induction k with
    | zero => simpa using hij
    | succ k ih => simpa only [succ_nsmul, ← add_assoc] using step _ _ ih
  let e := j - i
  have he : e ≠ 0 := fun hz => hne (sub_eq_zero.mp hz).symm
  have same (x : Fin p) : a x = a (x + e) := by
    obtain ⟨k, rfl⟩ := add_nsmul_surjective hR.prime hd i x
    have hji : i + e = j := by simp [e]
    simpa only [add_right_comm i (k • d) e, hji] using iterate k
  apply hR.no_constant (a i)
  have constant (k : ℕ) : a (i + k • e) = a i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc, ← same, ih]
  have : a = fun _ => a i := funext fun x => by
    obtain ⟨k, rfl⟩ := add_nsmul_surjective hR.prime he i x
    exact constant k
  exact this ▸ ha

theorem IsCyclicObstruction.endpointPairs_linked {S : Signature.{s}} {A : Type u}
    [Finite A] [Nonempty A] {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)}
    (hR : IsCyclicObstruction M R) (hsimple : M.IsSimple)
    (hn : 0 < n) (h : n + 1 ≤ p) :
    IsLinked (cyclicEndpointPairs R h) :=
  isLinked_of_fork (cyclicEndpointPairs_compatible hR.subuniverse h)
    (hR.endpointPairs_subdirect h) hsimple (endpointPairs_hasFork hR hn h)

private theorem left_subset_restrictedEndpoints (hn : 0 < n) (h : n + 1 ≤ p)
    (hfull : ∀ a : Fin n → A, (∀ i, a i ∈ I) → a ∈ cyclicPrefix R (by omega : n ≤ p)) :
    I ⊆ Prod.fst '' cyclicRestrictedEndpointPairs R h I := by
  intro b hb
  obtain ⟨a, ha, hab⟩ := hfull (fun _ => b) (fun _ => hb)
  let c (i : Fin (n + 1)) := a (Fin.castLE h i)
  have hc (i : Fin (n + 1)) (hi : i.val < n) : c i = b :=
    (hab ⟨i.val, hi⟩).symm
  exact ⟨(b, c (Fin.last n)), ⟨c, ⟨a, ha, fun _ => rfl⟩,
    hc 0 hn, rfl, fun i _ hi => hc i hi ▸ hb⟩, rfl⟩

private theorem right_subset_restrictedEndpoints [Finite A] (hR : IsCyclicObstruction M R)
    (hn : 0 < n) (h : n + 1 ≤ p)
    (hfull : ∀ a : Fin n → A, (∀ i, a i ∈ I) → a ∈ cyclicPrefix R (by omega : n ≤ p)) :
    I ⊆ Prod.snd '' cyclicRestrictedEndpointPairs R h I := by
  intro b hb
  have hmem := hfull (fun _ => b) (fun _ => hb)
  rw [← cyclicPrefix_subblock hR.rotate_mem h (show 1 + n ≤ n + 1 by omega) hn] at hmem
  obtain ⟨c, hc, hcb⟩ := hmem
  have heq (i : Fin (n + 1)) (hi : 0 < i.val) : c i = b := by
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have hidx : Fin.castLE (by omega : 1 + n ≤ n + 1) (Fin.natAdd 1 j) = i :=
      Fin.ext (by change 1 + (i.val - 1) = i.val; omega)
    have hj := congrFun hcb j
    change c (Fin.castLE _ (Fin.natAdd 1 j)) = b at hj
    rwa [hidx] at hj
  exact ⟨(c 0, b), ⟨c, hc, rfl, heq (Fin.last n) hn,
    fun i hi _ => heq i hi ▸ hb⟩, rfl⟩

theorem IsCyclicObstruction.restrictedEndpointProperties {S : Signature.{s}} {A : Type u}
    [Finite A] [Nonempty A] {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)} {I : Set A}
    (hR : IsCyclicObstruction M R) (hsimple : M.IsSimple)
    (hn : 0 < n) (h : n + 1 ≤ p) (hI : IsMinimalAbsorber M I)
    (hfull : ∀ a : Fin n → A, (∀ i, a i ∈ I) → a ∈ cyclicPrefix R (by omega : n ≤ p))
    (hP : IsCompatibleRelation M M (cyclicEndpointPairs R h)) :
    Absorbs hP.algebra (Subtype.val ⁻¹' cyclicRestrictedEndpointPairs R h I) ∧
      IsLinked (relationOnProjections (cyclicRestrictedEndpointPairs R h I)) ∧
      Absorbs M (Prod.fst '' cyclicRestrictedEndpointPairs R h I) ∧
      Absorbs M (Prod.snd '' cyclicRestrictedEndpointPairs R h I) ∧
      I ⊆ Prod.fst '' cyclicRestrictedEndpointPairs R h I ∧
      I ⊆ Prod.snd '' cyclicRestrictedEndpointPairs R h I := by
  let P := cyclicEndpointPairs R h
  let Q := cyclicRestrictedEndpointPairs R h I
  let hC := cyclicPrefix_isSubuniverse hR.subuniverse h
  let J : Set (Fin (n + 1)) := {i | 0 < i.val ∧ i.val < n}
  let U : Set (cyclicPrefix R h) := {c | ∀ j : J, c.val j.val ∈ I}
  let L : Set P := Subtype.val ⁻¹' Q
  let f : Hom hC.algebra hP.algebra :=
    { toFun := fun c => ⟨(c.val 0, c.val (Fin.last n)), c.val, c.property, rfl, rfl⟩
      map_op' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨c, hc, hfirst, hlast⟩ := z.property
    exact ⟨⟨c, hc⟩, Subtype.ext (Prod.ext hfirst hlast)⟩
  have hfImage : f '' U = L := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c.val, c.property, rfl, rfl, fun i hi h'n => hc ⟨i, hi, h'n⟩⟩
    · rintro ⟨c, hc, hfirst, hlast, hinside⟩
      exact ⟨⟨c, hc⟩, fun j => hinside j.val j.property.1 j.property.2,
        Subtype.ext (Prod.ext hfirst hlast)⟩
  have hleft : I ⊆ Prod.fst '' Q := left_subset_restrictedEndpoints hn h hfull
  have hright : I ⊆ Prod.snd '' Q := right_subset_restrictedEndpoints hR hn h hfull
  have hUne : U.Nonempty := by
    obtain ⟨b, hb⟩ := hI.1.2.1
    obtain ⟨_, ⟨c, hc, _, _, hinside⟩, _⟩ := hleft hb
    exact ⟨⟨c, hc⟩, fun j => hinside j.val j.property.1 j.property.2⟩
  have hU : Absorbs hC.algebra U :=
    absorbs_product_restrict hC J (fun _ => I) (fun _ => hI.1) hUne
  have hL : Absorbs hP.algebra L := hfImage ▸ hU.map f hf
  have hQImage : Subtype.val '' L = Q := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, cyclicRestrictedEndpointPairs_subset R h I hz⟩, hz, rfl⟩
  have hsub := hR.endpointPairs_subdirect h
  have hlink := (isLinked_relationOnProjections_iff P hsub).mpr (hR.endpointPairs_linked hsimple hn h)
  have hlinkQ : IsLinked (relationOnProjections Q) :=
    hQImage ▸ isLinked_absorber hP hR.idempotent hR.idempotent hlink hL
  let fl := (Hom.prodFst M M).comp hP.inclusion
  let fr := (Hom.prodSnd M M).comp hP.inclusion
  have hfl : Function.Surjective fl := hsub.1
  have hfr : Function.Surjective fr := hsub.2
  have hflImage : fl '' L = Prod.fst '' Q := by rw [← hQImage, Set.image_image]; rfl
  have hfrImage : fr '' L = Prod.snd '' Q := by rw [← hQImage, Set.image_image]; rfl
  exact ⟨hL, hlinkQ, hflImage ▸ hL.map fl hfl, hfrImage ▸ hL.map fr hfr, hleft, hright⟩

private theorem exists_minimalAbsorber_subset [Finite A] {U : Set A} (hU : Absorbs M U) :
    ∃ J : Set A, IsMinimalAbsorber M J ∧ J ⊆ U := by
  let candidates : Set (Set A) := {V | Absorbs M V ∧ V ⊆ U}
  obtain ⟨J, hJ⟩ := candidates.toFinite.exists_minimal ⟨U, hU, Set.Subset.rfl⟩
  refine ⟨J, ⟨hJ.prop.1, ?_⟩, hJ.prop.2⟩
  intro V hV hVA
  exact hJ.le_of_le ⟨hVA, hV.trans hJ.prop.2⟩ hV

/-- At the first coordinate past a longest feasible run in the given order, the
possible values form an absorber disjoint from (I). -/
private theorem exists_absorber_at_run_boundary [Finite A] (hR : IsCyclicObstruction M R)
    (hI : Absorbs M I) (hproper : I ≠ Set.univ) (hnp : n ≤ p)
    (e : Equiv.Perm (Fin p))
    (hseed : ∃ a ∈ R, ∀ i : Fin p, i.val < n → a (e i) ∈ I) :
    ∃ (k : ℕ) (_ : n ≤ k) (hkp : k < p) (J : Set A),
      IsMinimalAbsorber M J ∧ J ≠ I ∧
      ∃ a ∈ R, (∀ i : Fin p, i.val < k → a (e i) ∈ I) ∧ a (e ⟨k, hkp⟩) ∈ J := by
  classical
  let feasible (m : ℕ) := ∃ a ∈ R, ∀ i : Fin p, i.val < m → a (e i) ∈ I
  let k := Nat.findGreatest feasible p
  have hnk : n ≤ k := Nat.le_findGreatest hnp hseed
  have hk : feasible k := Nat.findGreatest_spec hnp hseed
  have hkp : k < p := by
    by_contra! hlt
    obtain ⟨a, ha, hkI⟩ := hk
    exact hR.no_proper_subalgebra hI.1 hproper ha fun j => by
      have hj := hkI (e.symm j) ((e.symm j).isLt.trans_le hlt)
      simpa only [Equiv.apply_symm_apply] using hj
  let coord : Fin p := e ⟨k, hkp⟩
  let Jcoords : Set (Fin p) := {i | (e.symm i).val < k}
  let U : Set R := {a | ∀ j : Jcoords, a.val j.val ∈ I}
  let f := (Hom.piProj (fun _ : Fin p => M) coord).comp hR.subuniverse.inclusion
  have hUne : U.Nonempty := by
    obtain ⟨a, ha, hka⟩ := hk
    refine ⟨⟨a, ha⟩, fun j => ?_⟩
    simpa only [Equiv.apply_symm_apply] using hka (e.symm j.val) j.property
  have hU : Absorbs hR.subuniverse.algebra U :=
    absorbs_product_restrict hR.subuniverse Jcoords (fun _ => I) (fun _ => hI) hUne
  have hX : Absorbs M (f '' U) := hU.map f (hR.coordinate_surjective coord)
  have memRun (a : R) (ha : a ∈ U) (i : Fin p) (hi : i.val < k) : a.val (e i) ∈ I :=
    ha ⟨e i, by simpa [Jcoords] using hi⟩
  have havoid : ∀ b ∈ f '' U, b ∉ I := by
    rintro _ ⟨a, ha, rfl⟩ hb
    have hmore : feasible (k + 1) := by
      refine ⟨a.val, a.property, fun i hi => ?_⟩
      by_cases hil : i.val < k
      · exact memRun a ha i hil
      · have heq : i = ⟨k, hkp⟩ := Fin.ext (by change i.val = k; omega)
        exact heq.symm ▸ hb
    have := Nat.le_findGreatest (show k + 1 ≤ p by omega) hmore
    change k + 1 ≤ k at this
    omega
  obtain ⟨J, hJ, hJX⟩ := exists_minimalAbsorber_subset hX
  obtain ⟨b, hb⟩ := hJ.1.2.1
  have hne : J ≠ I := fun heq => havoid b (hJX hb) (heq ▸ hb)
  obtain ⟨a, ha, hab⟩ := hJX hb
  refine ⟨k, hnk, hkp, J, hJ, hne, a.val, a.property, fun i hi => memRun a ha i hi, ?_⟩
  change f a ∈ J
  rwa [hab]

private theorem cyclicPrefix_of_linear_block [Finite A] (hR : IsCyclicObstruction M R)
    {m t : ℕ} (ht : t + m ≤ p) (hm : 0 < m) {a : Fin p → A} (ha : a ∈ R) :
    (fun i : Fin m => a ⟨t + i.val, by omega⟩) ∈ cyclicPrefix R (by omega : m ≤ p) := by
  let start : Fin p := ⟨t, by omega⟩
  rw [← cyclicBlock_image_eq_prefix hR.rotate_mem _ start]
  refine ⟨a, ha, funext fun i => congrArg a (Fin.ext ?_)⟩
  change (i.val + t) % p = t + i.val
  rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]

theorem IsCyclicObstruction.restrictedEndpointEdges {S : Signature.{s}} {A : Type u}
    [Finite A] {p n : ℕ} {M : Algebra S A} {R : Set (Fin p → A)} {I : Set A}
    (hR : IsCyclicObstruction M R)
    (hn : 0 < n) (h : n + 1 ≤ p) (hI : IsMinimalAbsorber M I) (hproper : I ≠ Set.univ)
    (hfull : ∀ a : Fin n → A, (∀ i, a i ∈ I) → a ∈ cyclicPrefix R (by omega : n ≤ p)) :
    ∃ J J' : Set A, IsMinimalAbsorber M J ∧ IsMinimalAbsorber M J' ∧ J ≠ I ∧ J' ≠ I ∧
      (cyclicRestrictedEndpointPairs R h I ∩ (I ×ˢ J)).Nonempty ∧
      (cyclicRestrictedEndpointPairs R h I ∩ (J' ×ˢ I)).Nonempty := by
  obtain ⟨b, hb⟩ := hI.1.2.1
  have hmem := hfull (fun _ => b) (fun _ => hb)
  have hforward : ∃ a ∈ R, ∀ i : Fin p, i.val < n → a (Equiv.refl _ i) ∈ I := by
    obtain ⟨a, ha, hab⟩ := hmem
    refine ⟨a, ha, fun i hi => ?_⟩
    exact hab ⟨i.val, hi⟩ ▸ hb
  have hreverse : ∃ a ∈ R, ∀ i : Fin p, i.val < n → a (Fin.revPerm i) ∈ I := by
    let start : Fin p := ⟨p - n, by omega⟩
    rw [← cyclicBlock_image_eq_prefix hR.rotate_mem _ start] at hmem
    obtain ⟨a, ha, hab⟩ := hmem
    refine ⟨a, ha, fun i hi => ?_⟩
    let j : Fin n := ⟨n - 1 - i.val, by omega⟩
    have hidx : finCycle start (Fin.castLE (by omega : n ≤ p) j) = Fin.revPerm i := by
      apply Fin.ext
      change ((n - 1 - i.val) + (p - n)) % p = p - (i.val + 1)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hj := congrFun hab j
    change a (finCycle start (Fin.castLE _ j)) = b at hj
    rw [hidx] at hj
    exact hj.symm ▸ hb
  obtain ⟨k, hnk, hkp, J, hJ, hJne, a, ha, hrun, hboundary⟩ :=
    exists_absorber_at_run_boundary hR hI.1 hproper (by omega) (Equiv.refl _) hforward
  obtain ⟨k', hnk', hkp', J', hJ', hJ'ne, a', ha', hrun', hboundary'⟩ :=
    exists_absorber_at_run_boundary hR hI.1 hproper (by omega) Fin.revPerm hreverse
  refine ⟨J, J', hJ, hJ', hJne, hJ'ne, ?_, ?_⟩
  · let c (i : Fin (n + 1)) := a ⟨k - n + i.val, by omega⟩
    have hc : c ∈ cyclicPrefix R h :=
      cyclicPrefix_of_linear_block hR (t := k - n) (by omega) (by omega) ha
    have hcin (i : Fin (n + 1)) (hi : i.val < n) : c i ∈ I :=
      hrun ⟨k - n + i.val, by omega⟩ (by change k - n + i.val < k; omega)
    have hclast : c (Fin.last n) ∈ J := by
      have hidx : (⟨k - n + (Fin.last n).val, by omega⟩ : Fin p) = ⟨k, hkp⟩ :=
        Fin.ext (by change k - n + n = k; omega)
      change a ⟨k - n + (Fin.last n).val, by omega⟩ ∈ J
      rw [hidx]
      exact hboundary
    exact ⟨(c 0, c (Fin.last n)), ⟨c, hc, rfl, rfl, fun i _ hi => hcin i hi⟩,
      hcin 0 hn, hclast⟩
  · let c (i : Fin (n + 1)) := a' ⟨p - (k' + 1) + i.val, by omega⟩
    have hc : c ∈ cyclicPrefix R h :=
      cyclicPrefix_of_linear_block hR (t := p - (k' + 1)) (by omega) (by omega) ha'
    have hcin (i : Fin (n + 1)) (hi : 0 < i.val) : c i ∈ I := by
      let j : Fin p := ⟨k' - i.val, by omega⟩
      have hidx : Fin.revPerm j = ⟨p - (k' + 1) + i.val, by omega⟩ :=
        Fin.ext (by change p - (k' - i.val + 1) = p - (k' + 1) + i.val; omega)
      change a' ⟨p - (k' + 1) + i.val, by omega⟩ ∈ I
      rw [← hidx]
      exact hrun' j (by change k' - i.val < k'; omega)
    have hcfirst : c 0 ∈ J' := by
      change a' (Fin.revPerm ⟨k', hkp'⟩) ∈ J'
      exact hboundary'
    exact ⟨(c 0, c (Fin.last n)), ⟨c, hc, rfl, rfl, fun i hi _ => hcin i hi⟩,
      hcfirst, hcin (Fin.last n) hn⟩

end TopicsUA.CSP
