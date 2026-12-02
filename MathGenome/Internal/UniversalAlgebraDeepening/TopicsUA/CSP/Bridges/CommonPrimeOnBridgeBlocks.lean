import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.CommonPrimeOnBridgeBlocks
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.FullBridgeAffineGroup

/-! A common prime field for the equivalence blocks of a normalized bridge. -/

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra
open CommonPrimeOnBridgeBlocksSpec (Block BlockEquations)

universe u

variable {A Q : Type u} {m : ℕ} {w : (Fin m → A) → A}

private theorem oneException_map {X Y : Type*} (f : X → Y) (i : Fin m) (x y : X) :
    (fun j => f (oneException i x y j)) = oneException i (f x) (f y) := by
  funext j
  by_cases h : j = i <;> simp [oneException, h]

private theorem quotient_specialWNU (σ : Congruence (oneOperationAlgebra w))
    (hw : IsSpecialWNU w) : IsSpecialWNU (σ.quotientAlgebra.op ()) := by
  let v : (Fin m → Quotient σ.toSetoid) → Quotient σ.toSetoid := σ.quotientAlgebra.op ()
  have hlift (x : Fin m → A) : v (fun i => σ.quotientMap (x i)) = σ.quotientMap (w x) :=
    (σ.quotientMap.map_op () x).symm
  have hex (i : Fin m) (x y : A) :
      v (oneException i (σ.quotientMap x) (σ.quotientMap y)) =
        σ.quotientMap (w (oneException i x y)) := by
    rw [← oneException_map (fun a => σ.quotientMap a), hlift]
  refine ⟨⟨hw.1.1, ⟨hw.1.2.1.1, ?_⟩, ?_⟩, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := σ.quotientMap_surjective x
    change v (fun _ => σ.quotientMap a) = σ.quotientMap a
    rw [hlift (fun _ => a), hw.1.2.1.2]
  · intro x y i j
    change Fin m at i j
    obtain ⟨a, rfl⟩ := σ.quotientMap_surjective x
    obtain ⟨b, rfl⟩ := σ.quotientMap_surjective y
    change v (oneException i (σ.quotientMap a) (σ.quotientMap b)) =
      v (oneException j (σ.quotientMap a) (σ.quotientMap b))
    rw [hex, hex, hw.1.2.2 a b i j]
  · intro i x y
    change Fin m at i
    obtain ⟨a, rfl⟩ := σ.quotientMap_surjective x
    obtain ⟨b, rfl⟩ := σ.quotientMap_surjective y
    change v (oneException i (σ.quotientMap a)
      (v (oneException i (σ.quotientMap a) (σ.quotientMap b)))) =
      v (oneException i (σ.quotientMap a) (σ.quotientMap b))
    rw [hex i a b, hex, hw.2]

private theorem quotient_equivalence (σ : Congruence (oneOperationAlgebra w))
    {ω : Set (A × A)} (hsat : IsSaturated σ σ ω)
    (heq : Equivalence (fun a b => (a, b) ∈ ω)) :
    Equivalence (fun a b => (a, b) ∈ quotientPairMap σ σ '' ω) := by
  have hp (a b : A) :
      (σ.quotientMap a, σ.quotientMap b) ∈ quotientPairMap σ σ '' ω ↔ (a, b) ∈ ω :=
    Set.ext_iff.mp hsat.preimage_image_eq (a, b)
  refine ⟨?_, ?_, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := σ.quotientMap_surjective a
    exact (hp x x).2 (heq.refl x)
  · intro a b
    obtain ⟨x, rfl⟩ := σ.quotientMap_surjective a
    obtain ⟨y, rfl⟩ := σ.quotientMap_surjective b
    exact fun h => (hp y x).2 (heq.symm ((hp x y).1 h))
  · intro a b c
    obtain ⟨x, rfl⟩ := σ.quotientMap_surjective a
    obtain ⟨y, rfl⟩ := σ.quotientMap_surjective b
    obtain ⟨z, rfl⟩ := σ.quotientMap_surjective c
    exact fun h h' => (hp x z).2 (heq.trans ((hp x y).1 h) ((hp y z).1 h'))

section Blocks

variable {v : (Fin m → Q) → Q} {U : Set (Q × Q)}
  {N : Set ((Q × Q) × (Q × Q))}

private theorem block_affine [Finite Q] (hm : 3 ≤ m) (hv : IsSpecialWNU v)
    (hU : IsCompatibleRelation (oneOperationAlgebra v) (oneOperationAlgebra v) U)
    (heq : Equivalence (fun a b => (a, b) ∈ U))
    (hN : IsBridge (⊥ : Congruence (oneOperationAlgebra v))
      (⊥ : Congruence (oneOperationAlgebra v)) N)
    (hrefl : IsPairwiseReflexive N U) (hdiag : U ⊆ diagonal N) (q : Q) :
    ∃ G : AddCommGroup (Block U q), @BlockEquations Q m v U N q G := by
  let : Nonempty (Block U q) := ⟨⟨q, heq.refl q⟩⟩
  let vB (x : Fin m → Block U q) : Block U q :=
    ⟨v (fun i => (x i).val), by
      have h := hU () (fun i => (q, (x i).val)) (fun i => (x i).property)
      change (v (fun _ => q), v (fun i => (x i).val)) ∈ U at h
      rwa [hv.1.2.1.2] at h⟩
  have hexval (i : Fin m) (x y : Block U q) :
      (vB (oneException i x y)).val = v (oneException i x.val y.val) :=
    congrArg v (oneException_map Subtype.val i x y)
  have hvB : IsSpecialWNU vB := by
    refine ⟨⟨hv.1.1, ⟨hv.1.2.1.1, fun x => Subtype.ext (hv.1.2.1.2 x.val)⟩, ?_⟩, ?_⟩
    · intro x y i j
      apply Subtype.ext
      rw [hexval, hexval, hv.1.2.2]
    · intro i x y
      apply Subtype.ext
      rw [hexval, hexval, hv.2]
  let NB : Set ((Block U q × Block U q) × (Block U q × Block U q)) :=
    {r | ((r.1.1.val, r.1.2.val), (r.2.1.val, r.2.2.val)) ∈ N}
  have hpair (a b : Block U q) : (a.val, b.val) ∈ U :=
    heq.trans (heq.symm a.property) b.property
  have hNB : IsFullBridgeRelation vB NB := by
    refine ⟨?_, fun a b => hrefl _ (hpair a b), ?_, ?_⟩
    · intro s x hx
      cases s
      exact hN.2.2.1 () (fun i => (((x i).1.1.val, (x i).1.2.val),
        ((x i).2.1.val, (x i).2.2.val))) hx
    · apply Set.eq_univ_of_forall
      rintro ⟨a, b⟩
      exact hdiag (hpair a b)
    · intro a b c d h
      have ht := hN.2.2.2.2.2.2 (a.val, b.val) (c.val, d.val) h
      rw [Congruence.bot_rel_iff, Congruence.bot_rel_iff] at ht
      exact ⟨fun e => Subtype.ext (ht.1 (congrArg Subtype.val e)),
        fun e => Subtype.ext (ht.2 (congrArg Subtype.val e))⟩
  obtain ⟨G, hsum, heqdiff⟩ := fullBridge_affineGroup hm hvB hNB
  let := G
  exact ⟨G, fun x => congrArg Subtype.val (hsum x), heqdiff⟩

/-- A closed chain of `k` equal differences inside a single block. -/
private def closedChains (U : Set (Q × Q)) (N : Set ((Q × Q) × (Q × Q)))
    (k : ℕ) : Set (Q × Q) :=
  {ab | ab ∈ U ∧ ∃ t : ℕ → Q, t 0 = ab.2 ∧ t k = ab.2 ∧
    (∀ j, (ab.1, t j) ∈ U) ∧ ∀ j < k, (ab, (t (j + 1), t j)) ∈ N}

private theorem closedChains_compatible (k : ℕ)
    (hU : IsCompatibleRelation (oneOperationAlgebra v) (oneOperationAlgebra v) U)
    (hN : IsCompatibleRelation ((oneOperationAlgebra v).prod (oneOperationAlgebra v))
      ((oneOperationAlgebra v).prod (oneOperationAlgebra v)) N) :
    IsCompatibleRelation (oneOperationAlgebra v) (oneOperationAlgebra v) (closedChains U N k) := by
  classical
  intro s x hx
  cases s
  have hx' : ∀ i, x i ∈ U ∧ ∃ t : ℕ → Q, t 0 = (x i).2 ∧ t k = (x i).2 ∧
      (∀ j, ((x i).1, t j) ∈ U) ∧ ∀ j < k, (x i, (t (j + 1), t j)) ∈ N := hx
  choose t h₀ hk hblock hstep using fun i => (hx' i).2
  refine ⟨hU () x (fun i => (hx' i).1), fun j => v (fun i => t i j), ?_, ?_, ?_, ?_⟩
  · exact congrArg v (funext h₀)
  · exact congrArg v (funext hk)
  · intro j
    exact hU () (fun i => ((x i).1, t i j)) (fun i => hblock i j)
  · intro j hj
    exact hN () (fun i => (x i, (t i (j + 1), t i j))) (fun i => hstep i j hj)

private theorem closedChains_iff {q : Q} [AddCommGroup (Block U q)]
    (heq : Equivalence (fun a b => (a, b) ∈ U))
    (h : BlockEquations v U N q) (k : ℕ) (a b : Block U q) :
    (a.val, b.val) ∈ closedChains U N k ↔ k • (a - b) = 0 := by
  constructor
  · rintro ⟨_, t, h₀, hk, ht, hs⟩
    let T (j : ℕ) : Block U q := ⟨t j, heq.trans a.property (ht j)⟩
    have T₀ : T 0 = b := Subtype.ext h₀
    have Tk : T k = b := Subtype.ext hk
    have formula (j : ℕ) (hj : j ≤ k) : T j = j • (a - b) + b := by
      induction j with
      | zero => simpa using T₀
      | succ j ih =>
        have step : T (j + 1) - T j = a - b :=
          ((h.2 a b (T (j + 1)) (T j)).mp (hs j (by omega))).symm
        calc
          T (j + 1) = (a - b) + T j := by rw [← step, sub_add_cancel]
          _ = (j + 1) • (a - b) + b := by
            rw [ih (by omega), succ_nsmul]
            ac_rfl
    have hf : k • (a - b) + b = 0 + b :=
      (formula k le_rfl).symm.trans (Tk.trans (zero_add b).symm)
    exact add_right_cancel hf
  · intro hk
    let T (j : ℕ) : Block U q := j • (a - b) + b
    refine ⟨heq.trans (heq.symm a.property) b.property, fun j => (T j).val,
      congrArg Subtype.val (show T 0 = b by simp [T]),
      congrArg Subtype.val (show T k = b by simp [T, hk]), ?_, ?_⟩
    · intro j
      exact heq.trans (heq.symm a.property) (T j).property
    · intro j _
      apply (h.2 a b (T (j + 1)) (T j)).2
      dsimp [T]
      rw [succ_nsmul, add_right_comm, add_sub_cancel_left]

private theorem exists_prime_addOrderOf [Finite Q] [AddCommGroup Q] {a : Q}
    (ha : a ≠ 0) : ∃ p : ℕ, p.Prime ∧ ∃ y : Q, addOrderOf y = p := by
  obtain ⟨p, hp, ⟨k, hk⟩⟩ := Nat.exists_prime_and_dvd
    (n := addOrderOf a) (fun h => ha (AddMonoid.addOrderOf_eq_one_iff.mp h))
  have hy : p • (k • a) = 0 := by
    rw [smul_smul, ← hk, addOrderOf_nsmul_eq_zero]
  have hne : k • a ≠ 0 := by
    intro hz
    have hpos : 0 < k := by
      by_contra! hk₀
      have hz' : k = 0 := by omega
      rw [hz', mul_zero] at hk
      exact (addOrderOf_pos a).ne' hk
    have hle := Nat.le_of_dvd hpos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
    have hlt : k < p * k := by
      have h := Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
      simpa only [one_mul] using h
    omega
  have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hy
  exact ⟨p, hp, k • a, (Nat.dvd_prime hp).1 hdvd |>.resolve_left
    (fun h => hne (AddMonoid.addOrderOf_eq_one_iff.mp h))⟩

/-- In arity two the bridge equality test forces all pairs in `U` to be diagonal. -/
private theorem binaryBridge_pair_eq {v : (Fin 2 → Q) → Q} (hv : IsSpecialWNU v)
    (hU : IsCompatibleRelation (oneOperationAlgebra v) (oneOperationAlgebra v) U)
    (heq : Equivalence (fun a b => (a, b) ∈ U))
    (hN : IsBridge (⊥ : Congruence (oneOperationAlgebra v))
      (⊥ : Congruence (oneOperationAlgebra v)) N)
    (hrefl : IsPairwiseReflexive N U) (hdiag : U ⊆ diagonal N)
    {a b : Q} (hab : (a, b) ∈ U) : a = b := by
  let op (x y : Q) := v ![x, y]
  have map_vec {X Y : Type u} (f : X → Y) (r s : X) :
      (fun i => f (![r, s] i)) = ![f r, f s] := by
    funext i
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨rfl, rfl⟩
  have exception_right (x y : Q) : oneException (1 : Fin 2) x y = ![x, y] := by
    funext i
    revert i
    rw [Fin.forall_fin_two]
    simp [oneException]
  have exception_left (x y : Q) : oneException (0 : Fin 2) x y = ![y, x] := by
    funext i
    revert i
    rw [Fin.forall_fin_two]
    simp [oneException]
  have hcomm (x y : Q) : op x y = op y x := by
    simpa only [op, exception_right, exception_left] using hv.1.2.2 x y 1 0
  have hidem (x : Q) : op x x = x := by
    have h : (![x, x] : Fin 2 → Q) = fun _ => x := by
      funext i
      revert i
      rw [Fin.forall_fin_two]
      exact ⟨rfl, rfl⟩
    simpa only [op, h] using hv.1.2.1.2 x
  have hspecial (x y : Q) : op x (op x y) = op x y := by
    simpa only [op, exception_right] using hv.2 1 x y
  have combine {a b c d a' b' c' d' : Q}
      (h : ((a, b), (c, d)) ∈ N) (h' : ((a', b'), (c', d')) ∈ N) :
      ((op a a', op b b'), (op c c', op d d')) ∈ N := by
    let t : Fin 2 → (Q × Q) × (Q × Q) := ![((a, b), (c, d)), ((a', b'), (c', d'))]
    have hout := hN.2.2.1 () t
      (Fin.forall_fin_two.mpr ⟨h, h'⟩)
    change ((v (fun i => (t i).1.1), v (fun i => (t i).1.2)),
      (v (fun i => (t i).2.1), v (fun i => (t i).2.2))) ∈ N at hout
    dsimp only [t] at hout
    rw [map_vec (fun p : (Q × Q) × (Q × Q) => p.1.1),
      map_vec (fun p : (Q × Q) × (Q × Q) => p.1.2),
      map_vec (fun p : (Q × Q) × (Q × Q) => p.2.1),
      map_vec (fun p : (Q × Q) × (Q × Q) => p.2.2)] at hout
    exact hout
  have equality_test {a b c d : Q} (h : ((a, b), (c, d)) ∈ N) : a = b ↔ c = d := by
    simpa only [Congruence.bot_rel_iff] using hN.2.2.2.2.2.2 (a, b) (c, d) h
  let c := op a b
  have hac : (a, c) ∈ U := by
    let t : Fin 2 → Q × Q := ![(a, a), (a, b)]
    have hout := hU () t (Fin.forall_fin_two.mpr ⟨heq.refl a, hab⟩)
    change (v (fun i => (t i).1), v (fun i => (t i).2)) ∈ U at hout
    dsimp only [t] at hout
    rw [map_vec Prod.fst, map_vec Prod.snd] at hout
    change (op a a, c) ∈ U at hout
    rwa [hidem] at hout
  have hba : op b a = c := hcomm b a
  have hop_ac : op a c = c := hspecial a b
  have hbc : op b c = c := by
    simpa only [hba] using hspecial b a
  have h₁ : ((a, b), (a, b)) ∈ N := hrefl _ hab
  have h₂ : ((a, a), (b, b)) ∈ N := hdiag hab
  have h₃ : ((c, c), (a, a)) ∈ N := hdiag (heq.symm hac)
  have h₄ : ((a, c), (c, b)) ∈ N := by
    simpa only [hidem, hba] using combine h₁ h₂
  have h₅ : ((c, c), (a, c)) ∈ N := by
    simpa only [hidem, hbc, hop_ac, hba] using combine h₁ h₃
  have ha_eq_c : a = c := (equality_test h₅).mp rfl
  exact ha_eq_c.trans ((equality_test h₄).mp ha_eq_c)

private theorem commonPrime_of_normalized [Finite Q] (hv : IsSpecialWNU v)
    (hU : IsLeastExtension (⊥ : Congruence (oneOperationAlgebra v)) U)
    (heq : Equivalence (fun a b => (a, b) ∈ U))
    (hN : IsBridge (⊥ : Congruence (oneOperationAlgebra v))
      (⊥ : Congruence (oneOperationAlgebra v)) N)
    (hrefl : IsPairwiseReflexive N U) (hdiag : U ⊆ diagonal N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
      ∀ q : Q, ∃ G : AddCommGroup (Block U q),
        letI : AddCommGroup (Block U q) := G
        Nonempty (Module (ZMod p) (Block U q)) ∧ BlockEquations v U N q := by
  classical
  have hbot : Spec.congruenceGraph (⊥ : Congruence (oneOperationAlgebra v)) =
      Set.diagonal Q := congruenceGraph_bot (oneOperationAlgebra v)
  have hneq : ¬ U ⊆ Set.diagonal Q :=
    (lt_iff_le_not_ge.mp (hbot ▸ hU.1.2.2)).2
  obtain ⟨⟨a, b⟩, hab, hnab⟩ := Set.not_subset.mp hneq
  have hm : 3 ≤ m := by
    by_contra h
    have hm₂ : m = 2 := by
      have := hv.1.1
      omega
    subst m
    exact hnab (binaryBridge_pair_eq hv hU.1.1 heq hN hrefl hdiag hab)
  choose groups eqs using block_affine hm hv hU.1.1 heq hN hrefl hdiag
  let := groups a
  let x : Block U a := ⟨a, heq.refl a⟩
  let y : Block U a := ⟨b, hab⟩
  have hxy : x - y ≠ 0 := by
    intro h
    exact hnab (congrArg Subtype.val (sub_eq_zero.mp h) : a = b)
  obtain ⟨p, hp, z, hz⟩ := exists_prime_addOrderOf hxy
  have hzp : p • z = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (hz ▸ dvd_rfl)
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hz
    exact hp.ne_one hz.symm
  -- The prime-order witness gives a strict extension of equality.
  have hstrict : closedChains U N p ∈
      strictExtensions (⊥ : Congruence (oneOperationAlgebra v)) := by
    refine ⟨closedChains_compatible p hU.1.1 hN.2.2.1, ?_, ?_⟩
    · intro a a' b b' ha hb h
      cases (Congruence.bot_rel_iff a a').mp ha
      cases (Congruence.bot_rel_iff b b').mp hb
      exact h
    · refine hbot.symm ▸ lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
      · rintro ⟨c, d⟩ (h : c = d)
        subst d
        exact ⟨heq.refl c, fun _ => c, rfl, rfl, fun _ => heq.refl c,
          fun _ _ => hrefl _ (heq.refl c)⟩
      · intro hall
        have hmem : (z.val, (0 : Block U a).val) ∈ closedChains U N p :=
          (closedChains_iff heq (eqs a) p z 0).2 (by simpa using hzp)
        exact hz₀ (Subtype.ext (hall hmem))
  -- Leastness places every within-block pair in the chain relation.
  have hann (q : Q) :
      letI : AddCommGroup (Block U q) := groups q
      ∀ t : Block U q, p • t = 0 := by
    let := groups q
    intro t
    have ht : (t.val, (0 : Block U q).val) ∈ U :=
      heq.trans (heq.symm t.property) (0 : Block U q).property
    have hc := (closedChains_iff heq (eqs q) p t 0).1 (hU.2 hstrict ht)
    simpa using hc
  have hmz : m • z = z := by
    have hs := (eqs a).1 (fun _ => z)
    rw [hv.1.2.1.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
    exact (Subtype.ext hs).symm
  have hsub : (m - 1) • z = 0 := by
    apply add_right_cancel (b := z)
    calc
      (m - 1) • z + z = ((m - 1) + 1) • z := by rw [add_nsmul, one_nsmul]
      _ = 0 + z := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m), hmz, zero_add]
  have hdvd : p ∣ m - 1 := hz ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsub
  refine ⟨p, hp, hdvd, fun q => ⟨groups q, ?_, eqs q⟩⟩
  let := groups q
  exact ⟨AddCommGroup.zmodModule (hann q)⟩

end Blocks

/-- Normalize the quotient bridge by sharing a right pair. All equivalence blocks
then carry vector spaces over one prime field, with the same arity constraint. -/
theorem commonPrimeOnBridgeBlocks {A : Type u} [Finite A] {m : ℕ} {w : (Fin m → A) → A}
    (σ : Congruence (oneOperationAlgebra w))
    (ω : Set (A × A)) (R : Set ((A × A) × (A × A)))
    (hw : IsSpecialWNU w)
    (hω : IsLeastExtension σ ω) (heq : Equivalence (fun a b => (a, b) ∈ ω))
    (hR : IsBridge σ σ R) (hleft : leftProjection R = ω) (hdiag : ω ⊆ diagonal R) :
    let U := quotientPairMap σ σ '' ω
    let N := commonRight (quotientBridgeMap σ σ '' R)
    ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
      ∀ q : Quotient σ.toSetoid, ∃ G : AddCommGroup (Block U q),
        letI : AddCommGroup (Block U q) := G
        Nonempty (Module (ZMod p) (Block U q)) ∧
          BlockEquations (σ.quotientAlgebra.op ()) U N q := by
  let U := quotientPairMap σ σ '' ω
  let Rq := quotientBridgeMap σ σ '' R
  let v : (Fin m → Quotient σ.toSetoid) → Quotient σ.toSetoid := σ.quotientAlgebra.op ()
  have halg : oneOperationAlgebra v = σ.quotientAlgebra := by
    change Algebra.ofOperations _ _ (fun _ => σ.quotientAlgebra.op ()) = _
    cases σ.quotientAlgebra
    congr
  have hpre : quotientPairMap σ σ ⁻¹' U = ω := IsSaturated.preimage_image_eq hω.1.2.1
  have hU : IsLeastExtension (⊥ : Congruence σ.quotientAlgebra) U :=
    (isLeastExtension_quotient_iff σ U).2 (hpre.symm ▸ hω)
  have hRq : IsBridge (⊥ : Congruence σ.quotientAlgebra) ⊥ Rq :=
    (isBridge_quotient_image_iff hR.2.2.2.1).2 hR
  have hlq : leftProjection Rq = U := by
    rw [leftProjection_quotientBridge_image, hleft]
  have hdq : U ⊆ diagonal Rq := by
    change U ⊆ diagonal (quotientBridgeMap σ σ '' R)
    rw [diagonal_quotientBridge_image hR.2.2.2.1]
    exact Set.image_mono hdiag
  obtain ⟨hN, _, _, hpairs, hNd, _⟩ := normalizeRight hRq
  have heqU := quotient_equivalence σ hω.1.2.1 heq
  have hdN : U ⊆ diagonal (commonRight Rq) := by
    rw [hNd]
    intro ab hab
    exact ⟨ab.2, hdq hab, hdq (heqU.refl ab.2)⟩
  change ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧ _
  apply commonPrime_of_normalized (v := v) (quotient_specialWNU σ hw) (U := U)
  · rw [halg]
    exact hU
  · exact heqU
  · rw [halg]
    exact hN
  · rwa [hlq] at hpairs
  · exact hdN

end TopicsUA.CSP.Bridges
