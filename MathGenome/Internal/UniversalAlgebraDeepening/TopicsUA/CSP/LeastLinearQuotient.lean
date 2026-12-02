import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.LeastLinearQuotient
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.LinearBridgeRecognition
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.FullCoverQuotients
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.PreservedTables
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AbsorptionInPrimeSpaces

/-! The least linear quotient and its minimum multiple linear restrictions (ZF01). -/

namespace TopicsUA.CSP

open UniversalAlgebra Bridges Strong Affine
open scoped BigOperators

universe u v

abbrev leastLinearCongruence := @LeastLinearQuotientSpec.leastLinearCongruence

abbrev primeProductSum := @LeastLinearQuotientSpec.primeProductSum

private theorem prime_dvd_arity_sub_one {m : ℕ} {A : Type u}
    {M : Algebra (oneOperationSignature m) A} (hm : 1 ≤ m)
    (hidem : ∀ x : A, M.op () (fun _ => x) = x)
    (P : PrimeSpace) (e : AlgIso M (oneOperationAlgebra (BasicSpec.sumInputs P)))
    (p : P.primes) (i : Fin (P.dimension p)) : p.val ∣ m - 1 := by
  let a : P.Point := fun _ _ => 1
  have ha : e (e.symm a) = a := e.toEquiv.apply_symm_apply a
  have h := e.toHom.map_op () (fun _ => e.symm a)
  change e (M.op () (fun _ => e.symm a)) =
    BasicSpec.sumInputs P (fun _ : Fin m => e (e.symm a)) at h
  rw [hidem, ha] at h
  have hcast : (m : ZMod p.val) = 1 := by
    have hi := congrArg (fun x : P.Point => x p i) h.symm
    simpa [BasicSpec.sumInputs, a] using hi
  apply (ZMod.natCast_eq_zero_iff (m - 1) p.val).mp
  rw [Nat.cast_sub hm, hcast, Nat.cast_one, sub_self]

theorem primeProductSumIffIsPrimeLinear : LeastLinearQuotientSpec.primeProductSumIffIsPrimeLinear := by
  intro m A M hm hidem
  change primeProductSum M ↔ IsPrimeLinear M
  constructor
  · rintro ⟨P, ⟨e⟩⟩
    let Q : PrimeLinearSpace m :=
      { toPrimeSpace := P
        validArity := ⟨hm, fun p h =>
          prime_dvd_arity_sub_one (by omega) hidem P e ⟨p.val, p.property⟩
            ⟨0, Nat.pos_of_ne_zero h⟩⟩ }
    exact ⟨Q, ⟨e⟩⟩
  · rintro ⟨P, hP⟩
    exact ⟨P.toPrimeSpace, hP⟩

private theorem primeField_of_sum_fullCover {m p : ℕ} [Fact p.Prime]
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [Nontrivial V]
    {Q : Type u} {N : Algebra (oneOperationSignature m) Q}
    (e : AlgIso (oneOperationAlgebra (fun x : Fin m → V => ∑ i, x i)) N)
    (hfull : IsLeastExtension (⊥ : Congruence N) Set.univ) :
    Nonempty (AlgIso N (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i))) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let L := Submodule.span (ZMod p) ({v} : Set V)
  have hvL : v ∈ L := Submodule.subset_span (Set.mem_singleton v)
  let D : Set (V × V) := {z | z.1 - z.2 ∈ L}
  let M := oneOperationAlgebra (fun x : Fin m → V => ∑ i, x i)
  have hD : IsCompatibleRelation M M D := by
    intro f x hx
    change (∑ i, (x i).1) - (∑ i, (x i).2) ∈ L
    rw [← Finset.sum_sub_distrib]
    exact L.sum_mem (fun i _ => hx i)
  let g := productHom e.symm.toHom e.symm.toHom
  let R : Set (Q × Q) := g ⁻¹' D
  have hR : R ∈ strictExtensions (⊥ : Congruence N) := by
    refine ⟨g.isSubuniverse_preimage hD, ?_, ?_⟩
    · intro a a' b b' ha hb hab
      cases (Congruence.bot_rel_iff _ _).1 ha
      cases (Congruence.bot_rel_iff _ _).1 hb
      exact hab
    · change congruenceGraph (⊥ : Congruence N) ⊂ R
      rw [congruenceGraph_bot]
      refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
      · rintro ⟨a, b⟩ (hab : a = b)
        subst b
        change e.toEquiv.symm a - e.toEquiv.symm a ∈ L
        rw [sub_self]
        exact L.zero_mem
      · intro h
        have hmem : (e v, e 0) ∈ R := by
          change e.toEquiv.symm (e.toEquiv v) - e.toEquiv.symm (e.toEquiv 0) ∈ L
          simpa using hvL
        exact hv (e.toEquiv.injective (h hmem))
  have hL (x : V) : x ∈ L := by
    have h := hfull.2 hR (Set.mem_univ (e x, e 0))
    change e.toEquiv.symm (e.toEquiv x) - e.toEquiv.symm (e.toEquiv 0) ∈ L at h
    simpa using h
  let f : Hom (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i))
      M :=
    { toFun := fun r => r • v
      map_op' := fun _ a => by
        change (∑ i, a i) • v = ∑ i, a i • v
        exact Finset.sum_smul }
  have hf : Function.Bijective f.toFun := by
    refine ⟨smul_left_injective (ZMod p) hv, fun x => ?_⟩
    exact Submodule.mem_span_singleton.mp (hL x)
  exact ⟨((e.toHom.comp f).toAlgIso (e.toEquiv.bijective.comp hf)).symm⟩

private theorem primeSumQuotient_of_fullCoverLinear {A : Type u} [Finite A] [Nonempty A]
    {m : ℕ} {w : (Fin m → A) → A} (θ : Congruence (oneOperationAlgebra w))
    (hw : IsSpecialWNU w) (hlin : IsLinear θ)
    (hcover : leastExtension θ = Set.univ) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧ Nonempty (AlgIso θ.quotientAlgebra
      (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i))) := by
  classical
  have hleast := leastExtension_isLeast hlin.1
  rw [hcover] at hleast
  obtain ⟨R, hR, hdiag⟩ := hlin.2
  obtain ⟨_, T, _, _, _, _, _, _, p, hp, hd, hblocks⟩ :=
    linearBridgeRecognition θ Set.univ R hw hleast hR hdiag
  let : Fact p.Prime := ⟨hp⟩
  let Q := Quotient θ.toSetoid
  let U : Set (Q × Q) := quotientPairMap θ θ '' Set.univ
  let q : Q := θ.quotientMap (Classical.choice ‹Nonempty A›)
  let V := CommonPrimeOnBridgeBlocksSpec.Block U q
  obtain ⟨G, hblock⟩ := hblocks q
  let : AddCommGroup V := G
  obtain ⟨⟨mdl⟩, hsum, _⟩ := hblock
  let : Module (ZMod p) V := mdl
  let f : Hom (oneOperationAlgebra (fun x : Fin m → V => ∑ i, x i)) θ.quotientAlgebra :=
    { toFun := Subtype.val
      map_op' := fun i a => by
        have hi : i = () := @Subsingleton.elim Unit _ i ()
        subst i
        exact (hsum a).symm }
  have hf : Function.Bijective f.toFun := by
    refine ⟨Subtype.val_injective, fun x => ?_⟩
    obtain ⟨ab, hab⟩ := quotientPairMap_surjective θ θ (q, x)
    exact ⟨⟨x, ab, Set.mem_univ _, hab⟩, rfl⟩
  have hQ : IsLeastExtension (⊥ : Congruence θ.quotientAlgebra) Set.univ :=
    (isLeastExtension_quotient_iff θ Set.univ).2 (by simpa only [Set.preimage_univ])
  have : Nontrivial Q := by
    apply not_subsingleton_iff_nontrivial.mp
    intro h
    have hgraph : congruenceGraph (⊥ : Congruence θ.quotientAlgebra) = Set.univ := by
      rw [congruenceGraph_bot, Set.diagonal_eq_univ_iff]
      exact h
    exact hQ.1.2.2.ne hgraph
  let : Nontrivial V := hf.2.nontrivial
  exact ⟨p, hp, hd, primeField_of_sum_fullCover (f.toAlgIso hf) hQ⟩


private theorem strongAmbient_of_specialWNU {m : ℕ} {A : Type u}
    {w : (Fin m → A) → A} (hw : IsSpecialWNU w) :
    IsStrongAmbient (oneOperationAlgebra w) () :=
  ⟨fun _ => hw.1.2.1, hw⟩

private theorem dividingClass_at {m : ℕ} {A : Type u} {w : (Fin m → A) → A}
    (θ : Congruence (oneOperationAlgebra w)) (a : A) :
    IsDividingClass θ {b | θ a b} Set.univ := by
  refine ⟨θ.quotientMap a, ?_⟩
  ext b
  simp only [Set.mem_ofPred_eq, Set.univ_inter, Set.mem_preimage, Set.mem_singleton_iff,
    θ.quotientMap_eq_iff]
  exact ⟨θ.toSetoid.symm', θ.toSetoid.symm'⟩

theorem fullCoverLinearClass : LeastLinearQuotientSpec.fullCoverLinearClass := by
  intro m A _ w θ a hw
  let : Nonempty A := ⟨a⟩
  change IsDividingStep () .L θ {b | θ a b} Set.univ ↔
    IsLinear θ ∧ leastExtension θ = Set.univ
  constructor
  · intro h
    refine ⟨h.2.1, Set.eq_univ_of_forall ?_⟩
    intro z
    exact h.1.2.2.1 (by simp)
  · rintro ⟨hlin, hcover⟩
    obtain ⟨p, hp, _, ⟨e⟩⟩ := primeSumQuotient_of_fullCoverLinear (w := w) θ hw hlin hcover
    let : Fact p.Prime := ⟨hp⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    let M := oneOperationAlgebra w
    let s := fun x : Fin m → ZMod p => ∑ i, x i
    let N := oneOperationAlgebra s
    let hA : IsSubuniverse M Set.univ := fun _ _ _ => Set.mem_univ _
    let hP : IsSubuniverse N Set.univ := fun _ _ _ => Set.mem_univ _
    let inclusion := (quotientImage_isSubuniverse θ hA).inclusion
    have hinc : Function.Bijective inclusion := by
      refine ⟨Subtype.val_injective, fun q => ?_⟩
      obtain ⟨x, rfl⟩ := θ.quotientMap_surjective q
      exact ⟨⟨_, x, Set.mem_univ _, rfl⟩, rfl⟩
    let f := (inclusion.inverse hinc).comp (e.symm.toHom.comp hP.inclusion)
    have hf : Function.Surjective f.toFun := by
      refine ((inclusion.inverse_laws hinc).1.surjective).comp
        (e.toEquiv.symm.surjective.comp ?_)
      exact fun x => ⟨⟨x, Set.mem_univ _⟩, rfl⟩
    have hW := strongAmbient_of_specialWNU hw
    have hs := (hW.of_surjective (e.toHom.comp θ.quotientMap)
      (e.toEquiv.surjective.comp θ.quotientMap_surjective)).2
    have hPambient : IsStrongAmbient hP.algebra () := (strongAmbient_of_specialWNU hs).subuniverse hP
    have hdiff : PrimeSpaceAbsorption.PreservesEqualDifferences s :=
      PrimeSpaceAbsorption.sum_preservesEqualDifferences
    refine ⟨⟨hW, hlin.1, ?_, hA, ?_, ?_, ?_⟩, hlin,
      ⟨a, θ.toSetoid.refl' a⟩, dividingClass_at (w := w) θ a⟩
    · rw [hcover]
      exact Set.subset_univ _
    · exact ((inclusion.toAlgIso hinc).toEquiv.symm.injective.comp
        e.toEquiv.symm.injective).nontrivial
    · rintro C ⟨hclosed, hne, t, habs⟩
      obtain ⟨hclosed', hne', habs'⟩ :=
        binaryAbsorption_preimage_of_surjective f hf hclosed hne habs
      apply hf.preimage_injective
      exact PrimeSpaceAbsorption.no_proper_absorber (p := p) s hs.1 hdiff hP _
        ⟨hclosed', hne', 2, t, habs'⟩
    · intro C hC hne
      apply hf.preimage_injective
      exact PrimeSpaceAbsorption.no_proper_center (p := p) s hs hdiff hP _
        (isCenter_preimage f (fun i => (hPambient.1 i).2) hPambient.2 hC (Or.inr hf))
        (hne.preimage hf)

private def singlePrimeSpace {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime) (hd : p ∣ m - 1) :
    PrimeLinearSpace m where
  primes := {p}
  isPrime := fun _ hq => (Finset.mem_singleton.mp hq).symm ▸ hp
  dimension := fun _ => 1
  validArity := ⟨hm, fun _q _ => (Finset.mem_singleton.mp _q.property).symm ▸ hd⟩

private theorem primeSum_isPrimeLinear {m p : ℕ} (hm : 3 ≤ m)
    (hp : p.Prime) (hd : p ∣ m - 1) :
    IsPrimeLinear (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)) := by
  let P := singlePrimeSpace hm hp hd
  let q : P.primes := ⟨p, Finset.mem_singleton_self p⟩
  let j₀ : Fin (P.dimension q) := ⟨0, Nat.zero_lt_one⟩
  let f : Hom P.algebra (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)) :=
    ⟨fun x => x q j₀, fun _ _ => rfl⟩
  have hf : Function.Bijective f.toFun := by
    constructor
    · intro a b hab
      funext r j
      have hr : r = q := Subtype.ext (Finset.mem_singleton.mp r.property)
      subst r
      have hj : j = j₀ := @Subsingleton.elim (Fin 1) _ _ _
      subst j
      exact hab
    · intro x
      let a : P.Point := fun r _ =>
        ZMod.ringEquivCongr ((Finset.mem_singleton.mp r.property).symm : p = r.val) x
      exact ⟨a, by change ZMod.ringEquivCongr _ x = x; simp⟩
  exact ⟨P, ⟨(f.toAlgIso hf).symm⟩⟩

private def emptyPrimeSpace : PrimeSpace where
  primes := ∅
  isPrime := fun q h => (Finset.notMem_empty q h).elim
  dimension := fun _ => 0

private theorem top_quotient_sumIso {m : ℕ} {A : Type u} [Nonempty A]
    (M : Algebra (oneOperationSignature m) A) :
    Nonempty (AlgIso (⊤ : Congruence M).quotientAlgebra
      (oneOperationAlgebra (BasicSpec.sumInputs emptyPrimeSpace))) := by
  have : Subsingleton emptyPrimeSpace.Point := ⟨fun a b => by
    funext r
    exact (Finset.notMem_empty r.val r.property).elim⟩
  let θ : Congruence M := ⊤
  let f : Hom θ.quotientAlgebra (oneOperationAlgebra (BasicSpec.sumInputs emptyPrimeSpace)) :=
    ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨f.toAlgIso ⟨?_, ?_⟩⟩
  · intro a b _
    obtain ⟨x, rfl⟩ := θ.quotientMap_surjective a
    obtain ⟨y, rfl⟩ := θ.quotientMap_surjective b
    exact (θ.quotientMap_eq_iff x y).2 (Congruence.top_rel x y)
  · intro x
    exact ⟨θ.quotientMap (Classical.choice ‹Nonempty A›), Subsingleton.elim _ _⟩

private theorem top_quotient_isPrimeLinear {m : ℕ} {A : Type u} [Nonempty A]
    (M : Algebra (oneOperationSignature m) A) (hm : 3 ≤ m) :
    IsPrimeLinear (⊤ : Congruence M).quotientAlgebra := by
  let P : PrimeLinearSpace m :=
    { toPrimeSpace := emptyPrimeSpace
      validArity := ⟨hm, fun _ h => (h rfl).elim⟩ }
  exact ⟨P, top_quotient_sumIso M⟩

private theorem finiteCongruences {m : ℕ} {A : Type u} [Finite A]
    (M : Algebra (oneOperationSignature m) A) : Finite (Congruence M) := by
  classical
  apply Finite.of_injective (fun θ : Congruence M => congruenceGraph θ)
  intro θ φ h
  apply Congruence.ext
  intro a b
  change (a, b) ∈ congruenceGraph θ ↔ (a, b) ∈ congruenceGraph φ
  change congruenceGraph θ = congruenceGraph φ at h
  rw [h]

private theorem primeLinear_sInf {m : ℕ} {A : Type u} [Finite A] [Nonempty A]
    {M : Algebra (oneOperationSignature m) A} (hm : 3 ≤ m) (F : Set (Congruence M))
    (hF : ∀ θ ∈ F, IsPrimeLinear θ.quotientAlgebra) :
    IsPrimeLinear (sInf F).quotientAlgebra := by
  classical
  let := finiteCongruences M
  rw [← F.toFinite.coe_toFinset, ← Finset.inf_id_eq_sInf]
  have aux (t : Finset (Congruence M)) (ht : ∀ θ ∈ t, IsPrimeLinear θ.quotientAlgebra) :
      IsPrimeLinear (t.inf id).quotientAlgebra := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      exact top_quotient_isPrimeLinear M hm
    | @insert θ t _ ih =>
      rw [Finset.inf_insert]
      exact primeLinear_quotient_inf (M := M) θ _ (ht θ (Finset.mem_insert_self _ _))
        (ih fun φ hφ => ht φ (Finset.mem_insert_of_mem hφ))
  exact aux _ (by simpa only [Set.Finite.mem_toFinset] using hF)


theorem isLeastPrimeLinearQuotient : LeastLinearQuotientSpec.isLeastPrimeLinearQuotient := by
  intro m A _ _ w hw
  classical
  let M := oneOperationAlgebra w
  let F : Set (Congruence M) := {θ | IsLinear θ ∧ leastExtension θ = Set.univ}
  change IsLeast {θ : Congruence M | primeProductSum θ.quotientAlgebra} (sInf F)
  constructor
  · change primeProductSum (sInf F).quotientAlgebra
    by_cases hm : 3 ≤ m
    · have hsum := primeLinear_sInf (M := M) hm F (by
        rintro θ ⟨hlin, hcover⟩
        obtain ⟨p, hp, hd, ⟨e⟩⟩ :=
          primeSumQuotient_of_fullCoverLinear (w := w) θ hw hlin hcover
        obtain ⟨P, ⟨i⟩⟩ := primeSum_isPrimeLinear hm hp hd
        exact ⟨P, ⟨(i.toHom.comp e.toHom).toAlgIso
          (i.toEquiv.bijective.comp e.toEquiv.bijective)⟩⟩)
      obtain ⟨P, hP⟩ := hsum
      exact ⟨P.toPrimeSpace, hP⟩
    · have hm₂ := hw.1.1
      have heq : m = 2 := by omega
      have hF : F = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro θ ⟨hlin, hcover⟩
        obtain ⟨p, hp, hd, _⟩ :=
          primeSumQuotient_of_fullCoverLinear (w := w) θ hw hlin hcover
        rw [heq] at hd
        exact hp.ne_one (Nat.dvd_one.mp hd)
      rw [hF, sInf_empty]
      exact ⟨emptyPrimeSpace, top_quotient_sumIso M⟩
  · intro θ hθ a b hab
    obtain ⟨P, ⟨e⟩⟩ := hθ
    have hidem (q : Quotient θ.toSetoid) : θ.quotientAlgebra.op () (fun _ => q) = q := by
      obtain ⟨x, rfl⟩ := θ.quotientMap_surjective q
      rw [← θ.quotientMap.map_op () (fun _ => x)]
      change θ.quotientMap (w (fun _ => x)) = θ.quotientMap x
      rw [hw.1.2.1.2]
    apply (θ.quotientMap_eq_iff a b).1
    apply e.toEquiv.injective
    funext p i
    let projection : Hom (oneOperationAlgebra (BasicSpec.sumInputs P))
        (oneOperationAlgebra (fun x : Fin m → ZMod p.val => ∑ j, x j)) :=
      ⟨fun x => x p i, fun _ _ => rfl⟩
    have hproj : Function.Surjective projection.toFun := by
      intro x
      let value : P.Point := Pi.single p (fun _ => x)
      exact ⟨value, by change value p i = x; simp [value]⟩
    let f := projection.comp (e.toHom.comp θ.quotientMap)
    have hf : Function.Surjective f.toFun :=
      hproj.comp (e.toEquiv.surjective.comp θ.quotientMap_surjective)
    have hfull := fullCoverOfPrimeSumQuotient (w := w) f.ker hw
      ⟨p.val, P.isPrime p.val p.property,
        prime_dvd_arity_sub_one (Nat.le_trans (by decide) hw.1.1) hidem P e p i,
        ⟨f.quotientKerIsoOfSurjective hf⟩⟩
    exact (Congruence.sInf_rel_iff F a b).1 hab f.ker ⟨hfull.2, hfull.1⟩

theorem minimalMLClass : LeastLinearQuotientSpec.minimalMLClass := by
  intro m A _ w a hw
  classical
  let M := oneOperationAlgebra w
  let F : Set (Congruence M) := {θ | IsLinear θ ∧ leastExtension θ = Set.univ}
  let C : Set A := {b | sInf F a b}
  change IsWeakStep (M := M) () (.multiple .L) C Set.univ ∧
    ∀ D : Set A, IsWeakStep (M := M) () (.multiple .L) D Set.univ → D ⊆ C → D = C
  have ha : a ∈ C := (sInf F).toSetoid.refl' a
  have hW := strongAmbient_of_specialWNU hw
  have hA : IsSubuniverse M Set.univ := fun _ _ _ => Set.mem_univ _
  constructor
  · by_cases hC : C = Set.univ
    · exact Or.inl ⟨hC, hW, hA, ⟨a, Set.mem_univ _⟩⟩
    · right
      let := finiteCongruences M
      let := Fintype.ofFinite F
      let e := Fintype.equivFin F
      let σ (i : Fin (Fintype.card F)) : Congruence M := (e.symm i).val
      let U (i : Fin (Fintype.card F)) : Set A := {b | σ i a b}
      refine ⟨hW, hA, ⟨⟨?_, ⟨a, ha⟩⟩, Set.ssubset_univ_iff.mpr hC⟩,
        _, σ, U, ?_, ?_⟩
      · intro s x hx
        change sInf F a (M.op s x)
        rw [← (hW.1 s).2 a]
        exact (sInf F).compatible s (fun _ => a) x hx
      · intro i
        exact (fullCoverLinearClass (w := w) (σ i) a hw).2 (e.symm i).property
      · ext b
        change sInf F a b ↔ b ∈ Set.univ ∩ ⋂ i, U i
        rw [Set.univ_inter, Set.mem_iInter, Congruence.sInf_rel_iff]
        exact ⟨fun h i => h (σ i) (e.symm i).property, fun h θ hθ => by
          have hθb := h (e ⟨θ, hθ⟩)
          change (e.symm (e ⟨θ, hθ⟩)).val a b at hθb
          rwa [Equiv.symm_apply_apply] at hθb⟩
  · intro D hD hDC
    rcases hD with ⟨hD, _, _⟩ | ⟨_, _, hproper, n, σ, U, hstep, hD⟩
    · exact Set.Subset.antisymm hDC (hD.symm ▸ Set.subset_univ _)
    · obtain ⟨d, hd⟩ := hproper.1.2
      have had : sInf F a d := hDC hd
      apply Set.Subset.antisymm hDC
      intro b hb
      rw [hD] at hd ⊢
      refine ⟨Set.mem_univ _, Set.mem_iInter.2 (fun i => ?_)⟩
      have hs : IsDividingStep () .L (σ i) (U i) Set.univ := hstep i
      have hF : σ i ∈ F := ⟨hs.2.1,
        Set.eq_univ_of_forall (fun z => hs.1.2.2.1 (by simp))⟩
      have hab := (Congruence.sInf_rel_iff F a b).1 hb (σ i) hF
      have had' := (Congruence.sInf_rel_iff F a d).1 had (σ i) hF
      have hdb := (σ i).toSetoid.trans' ((σ i).toSetoid.symm' had') hab
      obtain ⟨q, hq⟩ := hs.2.2.2
      have hdu := Set.mem_iInter.1 hd.2 i
      rw [hq] at hdu ⊢
      refine ⟨Set.mem_univ _, ?_⟩
      change (σ i).quotientMap b = q
      exact (((σ i).quotientMap_eq_iff d b).2 hdb).symm.trans hdu.2

end TopicsUA.CSP
