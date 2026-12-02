import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.FullCoverQuotients
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.Steps
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Domains.StructuralAlternatives
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.PreservedTables
import Mathlib.Algebra.Field.ZMod
import Batteries.Tactic.OpenPrivate

/-! Dividing quotients at a full cover (SA15). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra Bridges
open scoped BigOperators

universe s u

variable {S : UniversalAlgebra.Signature.{s}} {A : Type u} {M : UniversalAlgebra.Algebra S A}

private theorem eval_prod_parameters {B : Type*} (M : UniversalAlgebra.Algebra S A) (N : UniversalAlgebra.Algebra S B)
    {k l : ℕ} (t : Term S (Fin k ⊕ Fin l)) (x : Fin k → A × B) (c : Fin l → A × B) :
    t.eval (M.prod N) (Sum.elim x c) =
      (t.eval M (Sum.elim (fun i => (x i).1) (fun i => (c i).1)),
        t.eval N (Sum.elim (fun i => (x i).2) (fun i => (c i).2))) := by
  apply Prod.ext
  · refine ((Hom.prodFst M N).map_eval (Sum.elim x c) t).trans ?_
    congr 1
    funext j
    cases j <;> rfl
  · refine ((Hom.prodSnd M N).map_eval (Sum.elim x c) t).trans ?_
    congr 1
    funext j
    cases j <;> rfl

private theorem polynomial_mem_binary {R : Set (A × A)} (hR : IsCompatibleRelation M M R)
    (hdiag : Set.diagonal A ⊆ R) {k : ℕ} {f : (Fin k → A) → A}
    (hf : Tame.IsPolynomial M f) (x : Fin k → A × A) (hx : ∀ i, x i ∈ R) :
    (f (fun i => (x i).1), f (fun i => (x i).2)) ∈ R := by
  obtain ⟨l, t, c, he⟩ := hf
  have h := hR.eval_mem t (Sum.elim x (fun i => (c i, c i)))
    (Sum.rec hx (fun i => hdiag rfl))
  simpa only [eval_prod_parameters, ← he] using h

private theorem polynomial_mem_bridge {R : Set ((A × A) × (A × A))}
    (hR : IsCompatibleRelation (M.prod M) (M.prod M) R)
    (hdiag : Set.diagonal A ⊆ diagonal R) {k : ℕ} {f : (Fin k → A) → A}
    (hf : Tame.IsPolynomial M f) (x : Fin k → (A × A) × (A × A))
    (hx : ∀ i, x i ∈ R) :
    ((f (fun i => (x i).1.1), f (fun i => (x i).1.2)),
      (f (fun i => (x i).2.1), f (fun i => (x i).2.2))) ∈ R := by
  obtain ⟨l, t, c, he⟩ := hf
  have h := hR.eval_mem t (Sum.elim x (fun i => ((c i, c i), (c i, c i))))
    (Sum.rec hx (fun i => show (c i, c i) ∈ diagonal R from hdiag rfl))
  simpa only [eval_prod_parameters, ← he] using h

private theorem binary_extension_full_of_pc (hpc : IsPolynomiallyComplete M)
    {U : Set (A × A)} (hU : IsCompatibleRelation M M U) (hstrict : Set.diagonal A ⊂ U) :
    U = Set.univ := by
  classical
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Set.exists_of_ssubset hstrict
  apply Set.eq_univ_of_forall
  rintro ⟨x, y⟩
  let f (v : Fin 1 → A) := if v 0 = a then x else y
  have h := polynomial_mem_binary hU hstrict.1 (hpc 1 (by decide) f) (fun _ => (a, b))
    (fun _ => hab)
  change a ≠ b at hne
  simpa [f, hne.symm] using h

private theorem no_strict_diagonal_bridge_of_pc (hpc : IsPolynomiallyComplete M) :
    ¬ HasStrictDiagonalSelfBridge (⊥ : Congruence M) := by
  classical
  rintro ⟨R, hR, hstrict⟩
  have hstrict' : Set.diagonal A ⊂ diagonal R := by
    simpa only [congruenceGraph_bot] using hstrict
  obtain ⟨_, _, hcompat, _, hleft, _, hagree⟩ := hR
  have hfull := binary_extension_full_of_pc hpc (diagonal_compatible hcompat) hstrict'
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Set.exists_of_ssubset hleft
  obtain ⟨⟨c, d⟩, hmem⟩ := mem_leftProjection.mp hab
  have hcd : c ≠ d := by
    have h := hagree (a, b) (c, d) hmem
    exact fun he => hne (h.mpr ((Congruence.bot_rel_iff c d).mpr he))
  let u := a
  let v := b
  have huv : u ≠ v := fun h => hne ((Congruence.bot_rel_iff a b).mpr h)
  have huvR : ((u, u), (v, v)) ∈ R :=
    show (u, v) ∈ diagonal R by rw [hfull]; trivial
  let f (x : Fin 2 → A) := if x 1 = v then x 0 else u
  have h := polynomial_mem_bridge hcompat hstrict'.1 (hpc 2 (by decide) f)
    ![((a, b), (c, d)), ((u, u), (v, v))] (Fin.forall_fin_two.mpr ⟨hmem, huvR⟩)
  have hf : ((u, u), (c, d)) ∈ R := by simpa [f, huv] using h
  exact hcd ((Congruence.bot_rel_iff c d).mp
    ((hagree (u, u) (c, d) hf).mp ((Congruence.bot_rel_iff u u).mpr rfl)))

private theorem strict_diagonal_quotient_iff (σ : Congruence M) :
    HasStrictDiagonalSelfBridge (⊥ : Congruence σ.quotientAlgebra) ↔
      HasStrictDiagonalSelfBridge σ := by
  have strict (R : Set (((Quotient σ.toSetoid) × (Quotient σ.toSetoid)) ×
      ((Quotient σ.toSetoid) × (Quotient σ.toSetoid)))) :
      congruenceGraph (⊥ : Congruence σ.quotientAlgebra) ⊂ diagonal R ↔
        congruenceGraph σ ⊂ diagonal (quotientBridgeMap σ σ ⁻¹' R) := by
    rw [congruenceGraph_bot, congruenceGraph_eq_preimage σ, diagonal_quotientBridge_preimage]
    simp only [lt_iff_le_not_ge, (quotientPairMap_surjective σ σ).preimage_subset_preimage_iff]
  constructor
  · rintro ⟨R, hR, hd⟩
    exact ⟨_, (isBridge_quotient_preimage_iff σ σ R).mp hR, (strict R).mp hd⟩
  · rintro ⟨R, hR, hd⟩
    have hsat : IsBridgeSaturated σ σ R := hR.2.2.2.1
    refine ⟨_, (isBridge_quotient_image_iff hsat).mpr hR, (strict _).mpr ?_⟩
    rwa [IsBridgeSaturated.preimage_image_eq hsat]

private theorem bot_proper [Nontrivial A] : ProperCongruence (⊥ : Congruence M) := by
  change congruenceGraph (⊥ : Congruence M) ≠ Set.univ
  rw [congruenceGraph_bot]
  exact fun h => not_subsingleton A (Set.diagonal_eq_univ_iff.mp h)

private theorem proper_of_nontrivial_quotient (σ : Congruence M)
    [Nontrivial (Quotient σ.toSetoid)] : ProperCongruence σ :=
  (properCongruence_quotient_iff σ).mp bot_proper

private theorem fullCover_quotient_iff (σ : Congruence M) :
    IsLeastExtension (⊥ : Congruence σ.quotientAlgebra) Set.univ ↔
      IsLeastExtension σ Set.univ := by
  simpa only [Set.preimage_univ] using isLeastExtension_quotient_iff σ Set.univ

private theorem bot_fullCover [Nontrivial A]
    (hfull : ∀ U : Set (A × A), IsCompatibleRelation M M U →
      Set.diagonal A ⊂ U → U = Set.univ) :
    IsLeastExtension (⊥ : Congruence M) Set.univ := by
  refine ⟨⟨fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ _ _ => Set.mem_univ _,
    Set.ssubset_univ_iff.mpr bot_proper⟩, ?_⟩
  · rintro U ⟨hc, _, hs⟩
    rw [hfull U hc (by simpa only [congruenceGraph_bot] using hs)]

private theorem leastExtension_eq_univ (σ : Congruence M)
    (h : IsLeastExtension σ Set.univ) : leastExtension σ = Set.univ :=
  ((isLeastExtension_iff_eq_sInter.mp h).2).symm

/-- A nontrivial PC quotient has full cover and the polynomial bridge type. -/
theorem fullCoverOfPCQuotient {A : Type u} [Finite A] {m : ℕ} {w : (Fin m → A) → A}
    (σ : Congruence (oneOperationAlgebra w)) (_hw : IsSpecialWNU w)
    (h : IsPCQuotient () σ) :
    leastExtension σ = Set.univ ∧ IsPolynomialType σ := by
  obtain ⟨hnt, hpc, _, _⟩ := h
  let := hnt
  have hleast := (fullCover_quotient_iff σ).mp (bot_fullCover (M := σ.quotientAlgebra)
    fun _ hU hstrict => binary_extension_full_of_pc hpc hU hstrict)
  exact ⟨leastExtension_eq_univ σ hleast, ⟨⟨proper_of_nontrivial_quotient σ, _, hleast⟩,
    fun hbridge => no_strict_diagonal_bridge_of_pc hpc ((strict_diagonal_quotient_iff σ).mpr hbridge)⟩⟩

open private subgroup_of_sum_closed from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.PreservedTables

private abbrev primeSum (m p : ℕ) : UniversalAlgebra.Algebra (oneOperationSignature m) (ZMod p) :=
  oneOperationAlgebra (fun x => ∑ i, x i)

private theorem primeSum_binary_extension_full {m p : ℕ} [Fact p.Prime] (hm : 3 ≤ m)
    {U : Set (ZMod p × ZMod p)} (hU : IsCompatibleRelation (primeSum m p) (primeSum m p) U)
    (hstrict : Set.diagonal (ZMod p) ⊂ U) : U = Set.univ := by
  have hclosure : (AddSubgroup.closure U : Set (ZMod p × ZMod p)) = U := by
    apply subgroup_of_sum_closed (by omega : 2 ≤ m) U (hstrict.1 rfl)
    intro v hv
    have h := hU () v hv
    change (∑ i, (v i).1, ∑ i, (v i).2) ∈ U at h
    have hsum : (∑ i, v i) = (∑ i, (v i).1, ∑ i, (v i).2) := Prod.ext
      (map_sum (AddMonoidHom.fst (ZMod p) (ZMod p)) v Finset.univ)
      (map_sum (AddMonoidHom.snd (ZMod p) (ZMod p)) v Finset.univ)
    rwa [hsum]
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Set.exists_of_ssubset hstrict
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
  apply Set.eq_univ_of_forall
  rintro ⟨x, y⟩
  let t := (x - y) / (a - b)
  have ht : (t * a, t * b) ∈ AddSubgroup.closure U := by
    have h := (AddSubgroup.closure U).nsmul_mem (AddSubgroup.subset_closure hab) t.val
    change (t.val • a, t.val • b) ∈ AddSubgroup.closure U at h
    simpa only [nsmul_eq_mul, ZMod.natCast_zmod_val] using h
  have hyy : (y - t * b, y - t * b) ∈ AddSubgroup.closure U :=
    AddSubgroup.subset_closure (hstrict.1 rfl)
  have hmem := (AddSubgroup.closure U).add_mem ht hyy
  have hfirst : t * a + (y - t * b) = x := by
    rw [← add_sub_assoc, add_comm (t * a) y, add_sub_assoc, ← mul_sub]
    change y + ((x - y) / (a - b)) * (a - b) = x
    rw [div_mul_cancel₀ _ hab', add_comm y, sub_add_cancel]
  change (t * a + (y - t * b), t * b + (y - t * b)) ∈ AddSubgroup.closure U at hmem
  rw [hfirst, add_sub_cancel] at hmem
  rwa [← hclosure]

private theorem binary_extension_full_of_primeSum {m p : ℕ} [Fact p.Prime] (hm : 3 ≤ m)
    {X : Type u} {N : UniversalAlgebra.Algebra (oneOperationSignature m) X} (e : AlgIso N (primeSum m p))
    {U : Set (X × X)} (hU : IsCompatibleRelation N N U) (hs : Set.diagonal X ⊂ U) :
    U = Set.univ := by
  let g := productHom e.symm.toHom e.symm.toHom
  have hg : Function.Surjective g := productHom_surjective
    e.toEquiv.symm.surjective e.toEquiv.symm.surjective
  have hdiag : g ⁻¹' Set.diagonal X = Set.diagonal (ZMod p) := by
    ext ⟨a, b⟩
    change e.symm a = e.symm b ↔ a = b
    exact e.toEquiv.symm.injective.eq_iff
  have hstrict : Set.diagonal (ZMod p) ⊂ g ⁻¹' U := by
    rw [← hdiag]
    refine lt_iff_le_not_ge.mpr ⟨Set.preimage_mono hs.le, fun h => hs.not_ge ?_⟩
    exact hg.preimage_subset_preimage_iff.mp h
  exact hg.preimage_injective (primeSum_binary_extension_full hm
    (g.isSubuniverse_preimage hU) hstrict)

private def equalDifferences (p : ℕ) : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
  {x | x.1.1 - x.1.2 = x.2.1 - x.2.2}

private theorem equalDifferences_compatible (m p : ℕ) :
    IsCompatibleRelation ((primeSum m p).prod (primeSum m p))
      ((primeSum m p).prod (primeSum m p)) (equalDifferences p) := by
  intro _ x hx
  change (∑ i, (x i).1.1) - (∑ i, (x i).1.2) =
    (∑ i, (x i).2.1) - (∑ i, (x i).2.2)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => hx i)

private theorem strict_diagonal_bridge_of_primeSum {m p : ℕ} [Fact p.Prime] {X : Type u}
    {N : UniversalAlgebra.Algebra (oneOperationSignature m) X} (e : AlgIso N (primeSum m p)) :
    HasStrictDiagonalSelfBridge (⊥ : Congruence N) := by
  have : Nontrivial X := e.toEquiv.symm.injective.nontrivial
  let f := productHom e.toHom e.toHom
  let R := (productHom f f) ⁻¹' equalDifferences p
  have hmem (a b c d : X) :
      ((a, b), (c, d)) ∈ R ↔ e a - e b = e c - e d := Iff.rfl
  have hproper : ProperCongruence (⊥ : Congruence N) := bot_proper
  have hstrict : congruenceGraph (⊥ : Congruence N) ⊂ (Set.univ : Set (X × X)) :=
    Set.ssubset_univ_iff.mpr hproper
  have hleft : leftProjection R = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨a, b⟩
    exact mem_leftProjection.mpr ⟨(a, b), (hmem a b a b).mpr rfl⟩
  have hright : rightProjection R = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨a, b⟩
    exact mem_rightProjection.mpr ⟨(a, b), (hmem a b a b).mpr rfl⟩
  have hdiag : diagonal R = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨a, b⟩
    exact (hmem a a b b).mpr (by simp)
  refine ⟨R, ⟨hproper, hproper, (productHom f f).isSubuniverse_preimage
    (equalDifferences_compatible m p), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b a' b' c d c' d' ha hb hc hd hr
    cases (Congruence.bot_rel_iff _ _).mp ha
    cases (Congruence.bot_rel_iff _ _).mp hb
    cases (Congruence.bot_rel_iff _ _).mp hc
    cases (Congruence.bot_rel_iff _ _).mp hd
    exact hr
  · change congruenceGraph (⊥ : Congruence N) ⊂ leftProjection R
    rwa [hleft]
  · change congruenceGraph (⊥ : Congruence N) ⊂ rightProjection R
    rwa [hright]
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Congruence.bot_rel_iff]
    rw [← e.toEquiv.injective.eq_iff (a := a) (b := b),
      ← e.toEquiv.injective.eq_iff (a := c) (b := d)]
    change e a = e b ↔ e c = e d
    rw [← sub_eq_zero, (hmem a b c d).mp h, sub_eq_zero]
  · rwa [hdiag]

/-- A prime-sum quotient has full cover and the linear bridge type. -/
theorem fullCoverOfPrimeSumQuotient {A : Type u} [Finite A] {m : ℕ}
    {w : (Fin m → A) → A} (σ : Congruence (oneOperationAlgebra w))
    (hw : IsSpecialWNU w)
    (h : ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧ Nonempty (AlgIso σ.quotientAlgebra
      (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)))) :
    leastExtension σ = Set.univ ∧ IsLinear σ := by
  obtain ⟨p, hp, hd, ⟨e⟩⟩ := h
  have hm : 3 ≤ m := by
    have hm₂ := hw.1.1
    by_contra! h
    have heq : m = 2 := by omega
    subst m
    exact hp.ne_one (Nat.dvd_one.mp hd)
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (Quotient σ.toSetoid) := e.toEquiv.symm.injective.nontrivial
  have hleast := (fullCover_quotient_iff σ).mp (bot_fullCover (M := σ.quotientAlgebra)
    fun _ hU hstrict => binary_extension_full_of_primeSum hm e hU hstrict)
  exact ⟨leastExtension_eq_univ σ hleast, ⟨⟨proper_of_nontrivial_quotient σ, _, hleast⟩,
    (strict_diagonal_quotient_iff σ).mp (strict_diagonal_bridge_of_primeSum e)⟩⟩

private theorem quotientMap_injective_of_fullCover (θ : Congruence M)
    [Nontrivial (Quotient θ.toSetoid)] (hfull : IsLeastExtension (⊥ : Congruence M) Set.univ) :
    Function.Injective θ.quotientMap := by
  intro a b hab
  by_contra hne
  have hlt : congruenceGraph (⊥ : Congruence M) ⊂ congruenceGraph θ := by
    rw [congruenceGraph_bot]
    refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ (hxy : x = y)
      subst y
      exact θ.toSetoid.refl' x
    · intro h
      exact hne (h ((θ.quotientMap_eq_iff a b).mp hab) : (a, b) ∈ Set.diagonal A)
  have hsat : Bridges.IsSaturated (⊥ : Congruence M) (⊥ : Congruence M) (congruenceGraph θ) := by
    intro x x' y y' hx hy h
    cases (Congruence.bot_rel_iff _ _).mp hx
    cases (Congruence.bot_rel_iff _ _).mp hy
    exact h
  have hall := hfull.2 ⟨congruenceGraph_compatible θ, hsat, hlt⟩
  exact proper_of_nontrivial_quotient θ (Set.eq_univ_of_forall fun x => hall (Set.mem_univ x))

private theorem oneOperationAlgebra_of_op {m : ℕ}
    (N : UniversalAlgebra.Algebra (oneOperationSignature m) A) :
    oneOperationAlgebra (N.op ()) = N := by
  cases N
  rfl

open private binaryAbsorber_preimage center_preimage polynomiallyComplete_of_iso
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Domains.StructuralAlternatives

private abbrev binaryValue {X : Type*} (w : (Fin 2 → X) → X) (x y : X) : X :=
  w ![x, y]

/-- A special binary WNU operation extends to a special ternary term operation. -/
private def ternaryOfBinary {X : Type*} (w : (Fin 2 → X) → X) (a : Fin 3 → X) : X :=
  let b := binaryValue w
  b (b (a 0) (a 1)) (b (b (a 1) (a 2)) (b (a 2) (a 0)))

private theorem binaryValue_idem {w : (Fin 2 → A) → A} (hw : IsSpecialWNU w) (x : A) :
    binaryValue w x x = x := by
  have h : ![x, x] = fun _ : Fin 2 => x :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [binaryValue, h, hw.1.2.1.2]

private theorem binaryValue_comm {w : (Fin 2 → A) → A} (hw : IsSpecialWNU w) (x y : A) :
    binaryValue w x y = binaryValue w y x := by
  have h₁ : ![x, y] = oneException 1 x y :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have h₀ : ![y, x] = oneException 0 x y :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  change w ![x, y] = w ![y, x]
  rw [h₁, h₀]
  exact hw.1.2.2 x y 1 0

private theorem binaryValue_special {w : (Fin 2 → A) → A} (hw : IsSpecialWNU w) (x y : A) :
    binaryValue w x (binaryValue w x y) = binaryValue w x y := by
  have h (z : A) : ![x, z] = oneException 1 x z :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  simpa only [binaryValue, h] using hw.2 1 x y

private theorem ternaryOfBinary_recover {w : (Fin 2 → A) → A}
    (hw : IsSpecialWNU w) (x y : A) :
    ternaryOfBinary w ![x, x, y] = binaryValue w x y := by
  change binaryValue w (binaryValue w x x) (binaryValue w (binaryValue w x y)
    (binaryValue w y x)) = _
  rw [binaryValue_idem hw x, binaryValue_comm hw y x,
    binaryValue_idem hw, binaryValue_special hw]

private theorem ternaryOfBinary_special {w : (Fin 2 → A) → A} (hw : IsSpecialWNU w) :
    IsSpecialWNU (ternaryOfBinary w) := by
  have hex (i : Fin 3) (x y : A) :
      ternaryOfBinary w (oneException i x y) = binaryValue w x y := by
    fin_cases i
    · change binaryValue w (binaryValue w y x) (binaryValue w (binaryValue w x x)
        (binaryValue w x y)) = _
      rw [binaryValue_comm hw y x, binaryValue_idem hw x, binaryValue_special hw,
        binaryValue_idem hw]
    · change binaryValue w (binaryValue w x y) (binaryValue w (binaryValue w y x)
        (binaryValue w x x)) = _
      rw [binaryValue_comm hw y x, binaryValue_idem hw x,
        binaryValue_comm hw (binaryValue w x y) x, binaryValue_special hw,
        binaryValue_idem hw]
    · exact ternaryOfBinary_recover hw x y
  refine ⟨⟨by decide, ⟨by decide, ?_⟩, fun x y i j => (hex i x y).trans (hex j x y).symm⟩, ?_⟩
  · intro x
    change binaryValue w (binaryValue w x x) (binaryValue w (binaryValue w x x)
      (binaryValue w x x)) = x
    simp only [binaryValue_idem hw]
  · intro i x y
    simp only [hex, binaryValue_special hw]

private theorem binaryCompatible_of_ternary {w : (Fin 2 → A) → A}
    (hw : IsSpecialWNU w) {R : Set (A × A)}
    (hR : IsCompatibleRelation (oneOperationAlgebra (ternaryOfBinary w))
      (oneOperationAlgebra (ternaryOfBinary w)) R) :
    IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra w) R := by
  intro _ a ha
  change Fin 2 → A × A at a
  have h := hR () ![a 0, a 0, a 1] (by
    intro i
    fin_cases i <;> exact ha _)
  change (ternaryOfBinary w ![(a 0).1, (a 0).1, (a 1).1],
    ternaryOfBinary w ![(a 0).2, (a 0).2, (a 1).2]) ∈ R at h
  simp only [ternaryOfBinary_recover hw] at h
  have heta (v : Fin 2 → A) : ![v 0, v 1] = v :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  change (w (fun i => (a i).1), w (fun i => (a i).2)) ∈ R
  rw [← heta (fun i => (a i).1), ← heta (fun i => (a i).2)]
  exact h

private theorem polynomial_eval_of_basic_operations {T : UniversalAlgebra.Signature} {N : UniversalAlgebra.Algebra T A}
    (hop : ∀ j, Tame.IsPolynomial N (M.op j)) {k l : ℕ} (c : Fin l → A)
    (t : Term S (Fin k ⊕ Fin l)) :
    Tame.IsPolynomial N (fun x => t.eval M (Sum.elim x c)) := by
  induction t with
  | var j =>
    cases j with
    | inl i => exact Tame.IsPolynomial.proj N i
    | inr i => exact Tame.IsPolynomial.const N (c i)
  | app j _ ih => exact Tame.IsPolynomial.comp (hop j) ih

private theorem polynomiallyComplete_binary_of_ternary {w : (Fin 2 → A) → A}
    (h : IsPolynomiallyComplete (oneOperationAlgebra (ternaryOfBinary w))) :
    IsPolynomiallyComplete (oneOperationAlgebra w) := by
  have hop (j : (oneOperationSignature 3).Symbol) :
      Tame.IsPolynomial (oneOperationAlgebra w) ((oneOperationAlgebra (ternaryOfBinary w)).op j) := by
    change Tame.IsPolynomial (oneOperationAlgebra w) (ternaryOfBinary w)
    let b (p q : Term (oneOperationSignature 2) (Fin 3 ⊕ Fin 0)) :
        Term (oneOperationSignature 2) (Fin 3 ⊕ Fin 0) := .app () ![p, q]
    let v (i : Fin 3) : Term (oneOperationSignature 2) (Fin 3 ⊕ Fin 0) :=
      .var (.inl i)
    have hb (x : Fin 3 → A) (p q : Term (oneOperationSignature 2) (Fin 3 ⊕ Fin 0)) :
        (b p q).eval (oneOperationAlgebra w) (Sum.elim x Fin.elim0) =
          binaryValue w (p.eval (oneOperationAlgebra w) (Sum.elim x Fin.elim0))
            (q.eval (oneOperationAlgebra w) (Sum.elim x Fin.elim0)) := by
      change w (fun i => (![p, q] i).eval (oneOperationAlgebra w) (Sum.elim x Fin.elim0)) = _
      apply congrArg w
      exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    refine ⟨0, b (b (v 0) (v 1)) (b (b (v 1) (v 2)) (b (v 2) (v 0))), Fin.elim0, ?_⟩
    intro x
    simp only [ternaryOfBinary, hb, v, Term.eval_var, Sum.elim_inl]
  intro k hk f
  obtain ⟨l, t, c, he⟩ := h k hk f
  rw [funext he]
  exact polynomial_eval_of_basic_operations hop c t

open private omitCoordinate preserves_of_binary_singletons sum_of_equalSums fullRows_ne_univ
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Domains.StructuralAlternatives

private theorem binaryPolynomiallyComplete_of_fullCover [Finite A] [Nontrivial A]
    {w : (Fin 2 → A) → A} (hw : IsSpecialWNU w)
    (hba : HasNoProperBinaryAbsorber (oneOperationAlgebra w))
    (hc : HasNoProperCenter (oneOperationAlgebra w) ())
    (hcover : IsLeastExtension (⊥ : Congruence (oneOperationAlgebra w)) Set.univ) :
    IsPolynomiallyComplete (oneOperationAlgebra w) := by
  classical
  let v := ternaryOfBinary w
  have hv : IsSpecialWNU v := ternaryOfBinary_special hw
  -- Square relations obtained using the ternary term are still compatible with w.
  have noFullRow (B : Set (A × A)) (hproper : B ≠ Set.univ)
      (hB : IsCompatibleRelation (oneOperationAlgebra v) (oneOperationAlgebra v) B)
      (hsub : IsSubdirect B) (hne : (fullRows B).Nonempty) : False := by
    have hC : IsOneOperationCenter w (fullRows B) := (isOneOperationCenter_iff w _).mpr
      ⟨hw, A, inferInstance, inferInstance, w, B, hw, hba,
        binaryCompatible_of_ternary hw hB, hsub, rfl⟩
    exact fullRows_ne_univ hproper (hc _ hC hne)
  have simple : ¬ ∃ θ : Congruence (oneOperationAlgebra v), ⊥ < θ ∧ θ < ⊤ := by
    rintro ⟨θ, hbot, htop⟩
    have hstrict : Set.diagonal A ⊂ congruenceGraph θ := by
      rw [← congruenceGraph_bot (oneOperationAlgebra v), lt_iff_le_not_ge]
      exact ⟨fun _ hp => hbot.le hp, fun h => hbot.not_ge (Congruence.le_iff.mpr fun a b hxy =>
        show (a, b) ∈ congruenceGraph ⊥ from h hxy)⟩
    have hsat : Bridges.IsSaturated (⊥ : Congruence (oneOperationAlgebra w))
        (⊥ : Congruence (oneOperationAlgebra w)) (congruenceGraph θ) := by
      intro a a' b b' ha hb h
      cases (Congruence.bot_rel_iff _ _).mp ha
      cases (Congruence.bot_rel_iff _ _).mp hb
      exact h
    have hall := hcover.2 ⟨binaryCompatible_of_ternary hw (congruenceGraph_compatible θ),
      hsat, by simpa only [congruenceGraph_bot] using hstrict⟩
    exact htop.ne (Congruence.ext fun a b =>
      ⟨fun _ => Congruence.top_rel a b, fun _ => hall (Set.mem_univ (a, b))⟩)
  apply polynomiallyComplete_binary_of_ternary
  by_contra hpc
  obtain ⟨n, R, hn, _, hproper, hpres, _, hconst, hproj, k, f, _, hf⟩ :=
    existsPolynomialObstruction v (by decide) hv.1.2.1 hpc
  have hR : IsSubuniverse (Algebra.pi fun _ : Fin n => oneOperationAlgebra v) R :=
    fun _ => hpres
  have homit (i : Fin n) (a : Fin n → A) := omitCoordinate hproj i a
  by_cases hmultiple : ∃ (i : Fin n) (a b : Fin n → A), a ∈ R ∧ b ∈ R ∧
      a i ≠ b i ∧ ∀ j ≠ i, a j = b j
  · rcases multipleFiber v R (by decide) hn hv.1.2.1.2 hR hproper homit hmultiple with
      hex | ⟨B, hB, hcompat, hsub, hne⟩
    · exact simple hex
    · exact noFullRow B hB hcompat hsub hne
  have hsingle (i : Fin n) (a : Fin n → A) :
      ∃! b, b ∈ R ∧ ∀ j ≠ i, b j = a j := by
    obtain ⟨b, hb, hba⟩ := homit i a
    refine ⟨b, ⟨hb, hba⟩, fun c ⟨hc, hca⟩ => ?_⟩
    have hagree j (hj : j ≠ i) := (hca j hj).trans (hba j hj).symm
    funext j
    by_cases hj : j = i
    · subst j
      exact not_not.mp fun hne => hmultiple ⟨i, c, b, hc, hb, hne, hagree⟩
    · exact hagree j hj
  have hn₃ : 3 ≤ n := by
    by_contra! h
    have heq : n = 2 := by omega
    subst n
    exact hf (preserves_of_binary_singletons hconst hsingle f)
  have hproj' (I : Set (Fin n)) (hI : I ≠ Set.univ) (a : Fin n → A) :
      ∃ b ∈ R, ∀ j ∈ I, b j = a j := by
    obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem I).mp hI
    obtain ⟨b, hb, hba⟩ := homit i a
    exact ⟨b, hb, fun j hj => hba j (fun h => hi (h ▸ hj))⟩
  rcases singletonFibersAlternatives v R (by decide) hv.1.2.1.2 hn₃ hR hproper hproj' hsingle with
    ⟨B, hB, hcompat, hsub, hne⟩ | ⟨G, hG⟩
  · exact noFullRow B hB hcompat hsub hne
  · let _ := G
    -- Ternary summation would give w(x,y) = x + x + y, contradicting commutativity.
    have hsum := sum_of_equalSums hv hG
    have hbinary (x y : A) : binaryValue w x y = x + x + y := by
      rw [← ternaryOfBinary_recover hw x y]
      simpa [Fin.sum_univ_three, add_assoc] using hsum ![x, x, y]
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    have heq := binaryValue_comm hw a 0
    rw [hbinary, hbinary, add_zero, zero_add, zero_add] at heq
    exact ha (add_right_cancel (show a + a = 0 + a by simpa using heq))

/-- The dividing test on the whole carrier classifies the quotient according to its bridge type. -/
theorem dividingFullCoverQuotient {A : Type u} [Finite A] {m : ℕ} {w : (Fin m → A) → A}
    (σ : Congruence (oneOperationAlgebra w)) (hdiv : Divides () σ Set.univ) :
    (IsPolynomialType σ → IsPolynomiallyComplete σ.quotientAlgebra) ∧
    (IsLinear σ → ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
      Nonempty (AlgIso σ.quotientAlgebra
        (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)))) := by
  obtain ⟨hW, hirr, hcover, hB, hnt, hba, hc⟩ := hdiv
  have hfull : leastExtension σ = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨a, b⟩
    exact hcover (show (a, b) ∈ (Set.univ : Set A) ×ˢ Set.univ by simp)
  have hleast := leastExtension_isLeast hirr
  rw [hfull] at hleast
  have hQfull := (fullCover_quotient_iff σ).mpr hleast
  let P := quotientImageAlgebra σ hB
  let Q := σ.quotientAlgebra
  let f : Hom P Q := (quotientImage_isSubuniverse σ hB).inclusion
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨a, rfl⟩ := σ.quotientMap_surjective q
    exact ⟨⟨_, a, Set.mem_univ _, rfl⟩, rfl⟩
  let := hnt
  have : Nontrivial (Quotient σ.toSetoid) :=
    (Subtype.val_injective (p := fun q => q ∈ quotientImage σ Set.univ)).nontrivial
  have hwQ := (hW.of_surjective σ.quotientMap σ.quotientMap_surjective).2
  have hbaQ : HasNoProperBinaryAbsorber Q := by
    intro U hU
    exact hf.preimage_injective (hba _ (binaryAbsorber_preimage f hf hU))
  have hcQ : HasNoProperCenter Q () := by
    intro C hC hne
    let f' : Hom (oneOperationAlgebra (P.op ())) (oneOperationAlgebra (Q.op ())) :=
      ⟨f, fun j x => by cases j; exact f.map_op () x⟩
    have hC' : IsOneOperationCenter (Q.op ()) C := by
      change IsCenter (oneOperationAlgebra (Q.op ())) () C
      rwa [oneOperationAlgebra_of_op]
    have hP := (hW.quotientImage σ hB).2
    have hp := center_preimage f' hf hP hC'
    change IsCenter (oneOperationAlgebra (P.op ())) () (f ⁻¹' C) at hp
    rw [oneOperationAlgebra_of_op] at hp
    exact hf.preimage_injective (hc _ hp (hne.preimage hf))
  by_cases hm : m < 3
  · have hm₂ : 2 ≤ m := hwQ.1.1
    have heq : m = 2 := by omega
    subst m
    have hpcQ := binaryPolynomiallyComplete_of_fullCover hwQ hbaQ hcQ hQfull
    have htype := (fullCoverOfPCQuotient σ hW.2 ⟨inferInstance, hpcQ, hbaQ, hcQ⟩).2
    exact ⟨fun _ => hpcQ, fun hlin => (htype.2 hlin.2).elim⟩
  have hCases := structuralAlternatives (Q.op ()) (Nat.le_of_not_gt hm) hwQ
  change (∃ U : Set (Quotient σ.toSetoid), U ≠ Set.univ ∧
      IsBinaryAbsorber (oneOperationAlgebra (Q.op ())) U) ∨
    (∃ C : Set (Quotient σ.toSetoid), C ≠ Set.univ ∧ C.Nonempty ∧
      IsCenter (oneOperationAlgebra (Q.op ())) () C) ∨ _ at hCases
  rw [oneOperationAlgebra_of_op] at hCases
  rcases hCases with ⟨U, hn, hU⟩ | ⟨C, hn, hne, hC⟩ | ⟨θ, hntθ, hpc⟩ | ⟨θ, hntθ, p, hp, hd, ⟨e⟩⟩
  · exact (hn (hbaQ U hU)).elim
  · exact (hn (hcQ C hC hne)).elim
  · let := hntθ
    let eθ := θ.quotientMap.toAlgIso ⟨quotientMap_injective_of_fullCover θ hQfull,
      θ.quotientMap_surjective⟩
    have hpcQ := polynomiallyComplete_of_iso eθ hpc
    have htype := (fullCoverOfPCQuotient σ hW.2 ⟨inferInstance, hpcQ, hbaQ, hcQ⟩).2
    exact ⟨fun _ => hpcQ, fun hlin => (htype.2 hlin.2).elim⟩
  · let := hntθ
    have hprime : Nonempty (AlgIso σ.quotientAlgebra (primeSum m p)) :=
      ⟨(e.toHom.comp θ.quotientMap).toAlgIso
        ⟨e.toEquiv.injective.comp (quotientMap_injective_of_fullCover θ hQfull),
          e.toEquiv.surjective.comp θ.quotientMap_surjective⟩⟩
    have htype := (fullCoverOfPrimeSumQuotient σ hW.2 ⟨p, hp, hd, hprime⟩).2
    exact ⟨fun hpc => (hpc.2 htype.2).elim, fun _ => ⟨p, hp, hd, hprime⟩⟩

end TopicsUA.CSP.Strong
