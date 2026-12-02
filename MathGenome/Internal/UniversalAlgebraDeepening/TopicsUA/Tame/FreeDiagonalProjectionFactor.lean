import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.FreeDiagonalProjectionFactor
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.ProjectionInterpretation
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.UnaryChains
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice
import Mathlib.Order.Atoms.Finite

namespace TopicsUA.Tame

open UniversalAlgebra

universe s w i

variable {S : Signature.{s}} (K : SetAlgClass.{s, w} S)

private theorem eval_free_generators {n : Nat} (t : Term S (Fin n)) :
    t.eval (SetRelativeFree.algebra K (Fin n)) (SetRelativeFree.generator K) =
      SetRelativeFree.quotientMap K (Fin n) t := by
  induction t with
  | var => rfl
  | app σ children ih =>
    rw [Term.eval_app, show (SetRelativeFree.quotientMap K (Fin n)) (.app σ children) = _
      from (SetRelativeFree.quotientMap K (Fin n)).map_op σ children]
    exact congrArg ((SetRelativeFree.algebra K (Fin n)).op σ) (funext ih)

private theorem separating_member {n : Nat} {a b : SetRelativeFree K (Fin n)} (hab : a ≠ b) :
    ∃ (B : SetAlg.{s, w} S) (hB : K B) (v : Fin n → B.Carrier),
      SetRelativeFree.extension K B hB v a ≠ SetRelativeFree.extension K B hB v b := by
  classical
  obtain ⟨p, rfl⟩ := SetRelativeFree.quotientMap_surjective K (Fin n) a
  obtain ⟨q, rfl⟩ := SetRelativeFree.quotientMap_surjective K (Fin n) b
  have h := mt (SetRelativeFree.quotientMap_eq_iff K p q).mpr hab
  push Not at h
  obtain ⟨B, hB, v, hv⟩ := h
  exact ⟨B, hB, v, hv⟩

-- The image in any small product of members is a finitely generated member.
private theorem finite_product_range {n : Nat} (hn : 0 < n)
    (hK : K.IsVariety) (hfin : K.IsLocallyFinite) {I : Type i} [Small.{w} I]
    (B : I → SetAlg.{s, w} S) (hB : ∀ j, K (B j)) (v : ∀ j, Fin n → (B j).Carrier) :
    let f := Hom.piLift (fun j => SetRelativeFree.extension K (B j) (hB j) (v j))
    Finite (Set.range f) ∧
      ∃ C : SetAlg.{s, w} S, K C ∧ Nonempty (AlgIso f.rangeAlgebra C.algebra) := by
  let F := SetRelativeFree.algebra K (Fin n)
  let g : Fin n → SetRelativeFree K (Fin n) := SetRelativeFree.generator K
  let P := Algebra.pi fun j => (B j).algebra
  let f : Hom F P := Hom.piLift (fun j => SetRelativeFree.extension K (B j) (hB j) (v j))
  let : Nonempty (SetRelativeFree K (Fin n)) := ⟨g ⟨0, hn⟩⟩
  have hP : Nonempty (∀ j, (B j).Carrier) := ⟨f (g ⟨0, hn⟩)⟩
  let D : SetAlg.{s, w} S := SetAlg.ofAlgebra P hP
  let d : AlgIso P D.algebra := SetAlg.ofAlgebraIso.{s, w, max i w} P hP
  have hD : K D := hK.2.2.2 (SetAlgClass.mem_P_of_small_family B hB d)
  have hR : Nonempty (Set.range f) := f.range_nonempty.to_subtype
  let C : SetAlg.{s, w} S := SetAlg.ofAlgebra f.rangeAlgebra hR
  let c : AlgIso f.rangeAlgebra C.algebra := SetAlg.ofAlgebraIso.{s, w, max i w} f.rangeAlgebra hR
  let embed := d.toHom.comp (f.rangeInclusion.comp c.symm.toHom)
  have hinj : Function.Injective embed :=
    d.toEquiv.injective.comp (Subtype.val_injective.comp c.toEquiv.symm.injective)
  have hC : K C := hK.2.2.1 ⟨D, hD, ⟨⟨embed, hinj⟩⟩⟩
  let k := c.toHom.comp f.toRange
  have hk : Function.Surjective k := c.toEquiv.surjective.comp f.toRange_surjective
  have hgen : C.algebra.FinitelyGenerated := by
    refine ⟨Set.range (k ∘ g), Set.finite_range _, ?_⟩
    rw [Set.range_comp, ← k.image_generatedSubuniverse, SetRelativeFree.generators_generate,
      Set.image_univ, Set.range_eq_univ.mpr hk]
  have : Finite C.Carrier := hfin C hC hgen
  exact ⟨Finite.of_injective c c.toEquiv.injective, C, hC, ⟨c⟩⟩

/-- Any finite, nonempty marking gives a finite free member. If its term quotient
were infinite, countably many factors would already separate infinitely many of
its elements, contradicting local finiteness of the generated product image. -/
theorem finite_free_in_variety : FreeDiagonalProjectionFactorSpec.FiniteFreeInVariety.{s, w} := by
  classical
  intro S K n hn hK hfin
  let F := SetRelativeFree K (Fin n)
  have hfinite : Finite F := by
    by_contra hinfinite
    let : Infinite F := not_finite_iff_infinite.mp hinfinite
    let a := Infinite.natEmbedding F
    let I := {p : Nat × Nat // p.1 ≠ p.2}
    have sep (j : I) := separating_member K (a.injective.ne j.property)
    choose B hB v hv using sep
    let f := Hom.piLift (fun j => SetRelativeFree.extension K (B j) (hB j) (v j))
    have : Finite (Set.range f) := (finite_product_range K hn hK hfin B hB v).1
    have hf : Function.Injective (f.toRange ∘ a) := by
      intro p q hpq
      by_contra hne
      exact hv ⟨(p, q), hne⟩ (congrFun (congrArg Subtype.val hpq) ⟨(p, q), hne⟩)
    have : Finite Nat := Finite.of_injective _ hf
    exact not_finite Nat
  let : Finite F := hfinite
  let I := {p : F × F // p.1 ≠ p.2}
  have sep (j : I) := separating_member K j.property
  choose B hB v hv using sep
  let f := Hom.piLift (fun j => SetRelativeFree.extension K (B j) (hB j) (v j))
  have hf : Function.Injective f.toRange := by
    intro p q hpq
    by_contra hne
    exact hv ⟨(p, q), hne⟩ (congrFun (congrArg Subtype.val hpq) ⟨(p, q), hne⟩)
  obtain ⟨_, C, hC, ⟨c⟩⟩ := finite_product_range K hn hK hfin B hB v
  let k := c.toHom.comp f.toRange
  exact ⟨hfinite, C, hC, ⟨k.toAlgIso
    ⟨c.toEquiv.injective.comp hf, c.toEquiv.surjective.comp f.toRange_surjective⟩⟩⟩

private def diagonalMap :
    Hom (binaryFreeAlgebra K) (SetRelativeFree.algebra K (Fin 1)) :=
  let r : Hom (Term.algebra S (Fin 2)) (Term.algebra S (Fin 1)) :=
    ⟨fun t => t.rename (fun _ => 0), fun _ _ => rfl⟩
  (setRelativeIdentityCongruence K (Fin 2)).quotientLift
    ((SetRelativeFree.quotientMap K (Fin 1)).comp r) (by
      intro p q h
      apply (SetRelativeFree.quotientMap_eq_iff K _ _).mpr
      intro B hB v
      change (p.rename (fun _ : Fin 2 => (0 : Fin 1))).eval B.algebra v =
        (q.rename (fun _ : Fin 2 => (0 : Fin 1))).eval B.algebra v
      simpa only [Term.eval_rename] using h B hB (v ∘ fun _ => 0))

private theorem diagonalMap_quotient (t : Term S (Fin 2)) :
    diagonalMap K (SetRelativeFree.quotientMap K (Fin 2) t) =
      SetRelativeFree.quotientMap K (Fin 1) (t.rename (fun _ => 0)) := rfl

private theorem free_diagonal_le {θ : Congruence (binaryFreeAlgebra K)}
    (h : θ (binaryGenerator K 0) (binaryGenerator K 1)) : freeDiagonal K ≤ θ :=
  (Congruence.generated_le_iff _ _ _).mpr (by rintro _ _ ⟨rfl, rfl⟩; exact h)

private theorem diagonalMap_ker : (diagonalMap K).ker = freeDiagonal K := by
  apply le_antisymm _ (free_diagonal_le K rfl)
  intro a b hab
  obtain ⟨p, rfl⟩ := SetRelativeFree.quotientMap_surjective K (Fin 2) a
  obtain ⟨q, rfl⟩ := SetRelativeFree.quotientMap_surjective K (Fin 2) b
  let collapse : Fin 2 → Fin 1 := fun _ => 0
  have hdiag := (SetRelativeFree.quotientMap_eq_iff K (p.rename collapse) (q.rename collapse)).mp hab
  have hv (i : Fin 2) : freeDiagonal K (binaryGenerator K i) (binaryGenerator K 0) :=
    binaryGenerator_mem_freeDiagonalClass K i
  have rel (t : Term S (Fin 2)) : freeDiagonal K
      (SetRelativeFree.quotientMap K (Fin 2) t)
      (t.eval (binaryFreeAlgebra K) (fun _ => binaryGenerator K 0)) := by
    rw [← eval_free_generators]
    exact (freeDiagonal K).compatible.eval t hv
  have collapsed : p.eval (binaryFreeAlgebra K) (fun _ => binaryGenerator K 0) =
      q.eval (binaryFreeAlgebra K) (fun _ => binaryGenerator K 0) := by
    let zero : Fin 2 → Fin 2 := fun _ => 0
    have heq := (SetRelativeFree.quotientMap_eq_iff K (p.rename zero) (q.rename zero)).mpr (by
      intro B hB v
      simpa only [Term.eval_rename, Function.comp_def] using hdiag B hB (fun _ => v 0))
    simpa only [← eval_free_generators, Term.eval_rename, Function.comp_def, zero] using heq
  exact (freeDiagonal K).toSetoid.trans' (rel p)
    ((freeDiagonal K).toSetoid.symm' (collapsed ▸ rel q))

/-- The diagonal identification is onto and has the prescribed kernel. -/
theorem free_diagonal_identification :
    FreeDiagonalProjectionFactorSpec.DiagonalIdentification.{s, w} := by
  intro S K
  refine ⟨diagonalMap K, fun _ => rfl, ?_, diagonalMap_ker K⟩
  intro a
  obtain ⟨t, rfl⟩ := SetRelativeFree.quotientMap_surjective K (Fin 1) a
  refine ⟨SetRelativeFree.quotientMap K (Fin 2) (t.rename (fun _ => 0)), ?_⟩
  rw [diagonalMap_quotient]
  apply (SetRelativeFree.quotientMap_eq_iff K _ _).mpr
  intro B hB v
  simp only [Term.eval_rename]
  congr 1
  funext j
  exact congrArg v (Subsingleton.elim _ _)

/-- Diagonal identification detects exactly the binary idempotent term classes. -/
theorem free_diagonal_class_iff_idempotent :
    FreeDiagonalProjectionFactorSpec.DiagonalClassIdempotent.{s, w} := by
  intro S K t
  change freeDiagonal K _ _ ↔ _
  rw [← diagonalMap_ker K]
  change SetRelativeFree.quotientMap K (Fin 1) (t.rename (fun _ => 0)) =
    SetRelativeFree.quotientMap K (Fin 1) (.var 0) ↔ _
  rw [SetRelativeFree.quotientMap_eq_iff]
  constructor
  · intro h
    refine ⟨by decide, fun B hB v => ?_⟩
    simpa only [Term.eval_rename, Function.comp_def, Term.eval_var] using h B hB (fun _ => v ())
  · rintro ⟨_, h⟩ B hB v
    simpa only [Term.eval_rename, Function.comp_def, Term.eval_var] using h B hB (fun _ => v 0)


private abbrev idempotentClass {n : Nat} (t : IdempotentTerm K n) :
    IdempotentTermClass K n := Quotient.mk (idempotentTermSetoid K n) t

private def variableIdempotent {n : Nat} (j : Fin n) : IdempotentTerm K n :=
  ⟨.var j, ⟨Nat.zero_lt_of_lt j.isLt, fun _ _ _ => rfl⟩⟩

private theorem exists_diagonal_representative (a : freeDiagonalClass K) :
    ∃ t : IdempotentTerm K 2, SetRelativeFree.quotientMap K (Fin 2) t.val = a.val := by
  obtain ⟨t, ht⟩ := SetRelativeFree.quotientMap_surjective K (Fin 2) a.val
  exact ⟨⟨t, free_diagonal_class_iff_idempotent K t |>.mp (ht ▸
    (show a.val ∈ freeDiagonalClass K from a.property))⟩, ht⟩

private noncomputable def diagonalRepresentative (a : freeDiagonalClass K) : IdempotentTerm K 2 :=
  Classical.choose (exists_diagonal_representative K a)

private theorem eval_diagonalRepresentative (a : freeDiagonalClass K) :
    (diagonalRepresentative K a).val.eval (binaryFreeAlgebra K) (binaryGenerator K) = a.val :=
  (eval_free_generators K _).trans (Classical.choose_spec (exists_diagonal_representative K a))

private theorem idempotentClass_marked (i : Fin 2) :
    idempotentClass K (diagonalRepresentative K (markedDiagonalGenerator K i)) =
      idempotentProjection K i := by
  apply Quotient.sound
  apply (SetRelativeFree.quotientMap_eq_iff K _ (.var i)).mp
  rw [← eval_free_generators]
  exact eval_diagonalRepresentative K _

private theorem eval_idempotent_diagonal {n : Nat} (t : IdempotentTerm K n)
    {B : SetAlg.{s, w} S} (hB : K B) (b : B.Carrier) :
    t.val.eval B.algebra (fun _ => b) = b := by
  simpa only [Term.eval_rename, Term.eval_var, Function.comp_def] using
    t.property.2 B hB (fun _ => b)

-- An equation between representatives and their substitution is valid in the
-- idempotent language, so it survives the common projection interpretation.
private theorem pick_substitution {n m : Nat} (q : IdempotentTerm K n)
    (a : Fin n → IdempotentTerm K m) (t : IdempotentTerm K m)
    (ht : K.SatisfiesIdentity t.val (q.val.subst fun j => (a j).val))
    (pick : ProjectionAssignment K)
    (valid : ∀ e : ContextualIdentity (idempotentTermSignature K), ValidIdempotentIdentity K e →
      (projectionAlgebra K pick).SatisfiesContextualIdentity e) :
    pick m (idempotentClass K t) = pick m (idempotentClass K (a (pick n (idempotentClass K q)))) := by
  let left : Term (idempotentTermSignature K) (Fin m) :=
    .app ⟨m, idempotentClass K t⟩ .var
  let right : Term (idempotentTermSignature K) (Fin m) :=
    .app ⟨n, idempotentClass K q⟩ (fun j => .app ⟨m, idempotentClass K (a j)⟩ .var)
  have he : ValidIdempotentIdentity K ⟨m, left, right⟩ := by
    intro B hB v
    change (idempotentTermAlgebra K B.algebra).op ⟨m, idempotentClass K t⟩ v =
      (idempotentTermAlgebra K B.algebra).op ⟨n, idempotentClass K q⟩
        (fun j => (idempotentTermAlgebra K B.algebra).op ⟨m, idempotentClass K (a j)⟩ v)
    calc
      _ = t.val.eval B.algebra v := idempotentTermAlgebra_op_mk t hB v
      _ = q.val.eval B.algebra (fun j => (a j).val.eval B.algebra v) :=
        (ht B hB v).trans (Term.eval_subst B.algebra v (fun j => (a j).val) q.val)
      _ = q.val.eval B.algebra
          (fun j => (idempotentTermAlgebra K B.algebra).op ⟨m, idempotentClass K (a j)⟩ v) :=
        congrArg (fun assignment => q.val.eval B.algebra assignment)
          (funext fun j => (idempotentTermAlgebra_op_mk (a j) hB v).symm)
      _ = _ := (idempotentTermAlgebra_op_mk q hB _).symm
  -- The Boolean valuations distinguish any two coordinates of Fin m.
  by_contra hne
  let v (j : Fin m) : Bool := decide (j = pick m (idempotentClass K t))
  have h := valid ⟨m, left, right⟩ he v
  change v (pick m (idempotentClass K t)) =
    v (pick m (idempotentClass K (a (pick n (idempotentClass K q))))) at h
  simp [v, Ne.symm hne] at h

private noncomputable def diagonalLabel (pick : ProjectionAssignment K)
    (a : freeDiagonalClass K) : Bool :=
  decide (pick 2 (idempotentClass K (diagonalRepresentative K a)) = 1)

private theorem diagonalLabel_polynomial (pick : ProjectionAssignment K)
    (hproj : ∀ (n : Nat) (i : Fin n), pick n (idempotentProjection K i) = i)
    (valid : ∀ e : ContextualIdentity (idempotentTermSignature K), ValidIdempotentIdentity K e →
      (projectionAlgebra K pick).SatisfiesContextualIdentity e)
    {n : Nat} (p : (Fin n → freeDiagonalClass K) → freeDiagonalClass K)
    (hp : IsLocalPolynomial (binaryFreeAlgebra K) (freeDiagonalClass K) p) :
    (∃ b : Bool, ∀ a, diagonalLabel K pick (p a) = b) ∨
      (∃ i : Fin n, ∀ a, diagonalLabel K pick (p a) = diagonalLabel K pick (a i)) := by
  classical
  obtain ⟨q, ⟨m, t, params, hq⟩, hp⟩ := hp
  choose paramTerm hparam using fun j : Fin m =>
    SetRelativeFree.quotientMap_surjective K (Fin 2) (params j)
  let join : (Fin n ⊕ Fin 2) ≃ Fin (n + 2) := finSumFinEquiv
  let Q : Term S (Fin (n + 2)) := t.subst <|
    Sum.elim (fun i => .var (join (.inl i)))
      (fun j => (paramTerm j).rename fun k => join (.inr k))
  let input (a : Fin n → freeDiagonalClass K) (j : Fin (n + 2)) : IdempotentTerm K 2 :=
    Sum.elim (fun k => diagonalRepresentative K (a k)) (variableIdempotent K) (join.symm j)
  have input_left (a : Fin n → freeDiagonalClass K) (j : Fin n) :
      input a (join (.inl j)) = diagonalRepresentative K (a j) := by simp [input]
  have input_right (a : Fin n → freeDiagonalClass K) (j : Fin 2) :
      input a (join (.inr j)) = variableIdempotent K j := by simp [input]
  have composition (a : Fin n → freeDiagonalClass K) :
      SetRelativeFree.quotientMap K (Fin 2) (Q.subst fun j => (input a j).val) = (p a).val := by
    rw [← eval_free_generators, Term.eval_subst, hp a, hq]
    change (t.subst _).eval (binaryFreeAlgebra K) _ = _
    rw [Term.eval_subst]
    apply congrArg (fun v => t.eval (binaryFreeAlgebra K) v)
    funext j
    cases j with
    | inl j =>
        change (input a (join (.inl j))).val.eval _ _ = (a j).val
        rw [input_left]
        exact eval_diagonalRepresentative K _
    | inr j =>
        change ((paramTerm j).rename _).eval _ _ = params j
        rw [Term.eval_rename]
        have hv : (fun k => (input a k).val.eval (binaryFreeAlgebra K) (binaryGenerator K)) ∘
            (fun k => join (.inr k)) = binaryGenerator K := by
          funext k
          change (input a (join (.inr k))).val.eval _ _ = _
          rw [input_right]
          rfl
        change (paramTerm j).eval (binaryFreeAlgebra K)
          ((fun k => (input a k).val.eval (binaryFreeAlgebra K) (binaryGenerator K)) ∘
            (fun k => join (.inr k))) = _
        rw [hv, eval_free_generators]
        exact hparam j
  have Qidem : TaylorIdentitySpec.idempotentTermIn K Q := by
    let a : Fin n → freeDiagonalClass K := fun _ => markedDiagonalGenerator K 0
    have h := (free_diagonal_class_iff_idempotent K _).mp
      ((composition a).symm ▸ (p a).property)
    refine ⟨by omega, fun B hB v => ?_⟩
    have eq := h.2 B hB v
    simp only [Term.eval_rename, Term.eval_subst, Function.comp_def, Term.eval_var] at eq ⊢
    simpa only [eval_idempotent_diagonal K _ hB] using eq
  let j := pick (n + 2) (idempotentClass K ⟨Q, Qidem⟩)
  have selected (a : Fin n → freeDiagonalClass K) :
      diagonalLabel K pick (p a) = decide (pick 2 (idempotentClass K (input a j)) = 1) := by
    have eq := (SetRelativeFree.quotientMap_eq_iff K _ _).mp
      ((eval_free_generators K _).symm.trans (eval_diagonalRepresentative K (p a)) |>.trans
        (composition a).symm)
    exact congrArg (fun k : Fin 2 => decide (k = 1))
      (pick_substitution K ⟨Q, Qidem⟩ (input a) (diagonalRepresentative K (p a)) eq pick valid)
  obtain ⟨coord, hj⟩ := join.surjective j
  cases coord with
  | inl k =>
      exact Or.inr ⟨k, fun a => by rw [selected, ← hj, input_left]; rfl⟩
  | inr k =>
      exact Or.inl ⟨decide (k = 1), fun a => by
        rw [selected, ← hj, input_right]
        change decide (pick 2 (idempotentProjection K k) = 1) = _
        rw [hproj]⟩


private theorem diagonal_kernel_le (ε : freeDiagonalClass K → Bool) :
    Congruence.generated (binaryFreeAlgebra K) (diagonalKernel K ε) ≤ freeDiagonal K := by
  apply (Congruence.generated_le_iff _ _ _).mpr
  rintro a b ⟨ha, hb, _⟩
  exact (freeDiagonal K).toSetoid.trans' ha ((freeDiagonal K).toSetoid.symm' hb)

private theorem diagonal_kernel_restriction [Finite (BinaryFree K)]
    (ε : freeDiagonalClass K → Bool)
    (compatible : Compatible (inducedAlgebra (binaryFreeAlgebra K) (freeDiagonalClass K))
      (fun a b => ε a = ε b))
    (a b : freeDiagonalClass K) :
    Congruence.generated (binaryFreeAlgebra K) (diagonalKernel K ε) a.val b.val ↔ ε a = ε b := by
  let M := binaryFreeAlgebra K
  let H := freeDiagonalClass K
  let δ := freeDiagonal K
  let R := diagonalKernel K ε
  let : Nonempty (BinaryFree K) := ⟨binaryGenerator K 0⟩
  let γ := Congruence.generated M R
  have hγ : Congruence.generated M (fun x y => (⊥ : Congruence M) x y ∨ R x y) = γ := by
    apply le_antisymm
    · apply (Congruence.generated_le_iff _ _ _).mpr
      intro x y h
      exact h.elim (fun hxy => bot_le (a := γ) hxy)
        (fun hxy => Congruence.rel_le_generated M R hxy)
    · exact (Congruence.generated_le_iff _ _ _).mpr
        (fun _ _ h => Congruence.rel_le_generated M _ (Or.inr h))
  let edge (x y : BinaryFree K) := (⊥ : Congruence M) x y ∨
    ∃ u v, R u v ∧ ∃ p : BinaryFree K → BinaryFree K, IsUnaryPolynomial M p ∧ x = p u ∧ y = p v
  have step {x y} (h : edge x y) :
      δ x y ∧ ∀ (hx : x ∈ H) (hy : y ∈ H), ε ⟨x, hx⟩ = ε ⟨y, hy⟩ := by
    rcases h with heq | ⟨u, v, huv, p, hp, rfl, rfl⟩
    · obtain rfl := (Congruence.bot_rel_iff _ _).mp heq
      exact ⟨δ.toSetoid.refl' _, fun _ _ => rfl⟩
    · have preserves :=
        (compatible_iff_unary_polynomial M δ.toSetoid).mp δ.compatible p hp
      refine ⟨preserves (diagonal_kernel_le K ε (Congruence.rel_le_generated M R huv)), ?_⟩
      obtain ⟨hu, hv, same⟩ := huv
      intro hpu hpv
      have maps (z : H) : p z.val ∈ H := δ.toSetoid.trans'
        (preserves (δ.toSetoid.trans' z.property (δ.toSetoid.symm' hu))) hpu
      let localP (input : Fin 1 → H) : H := ⟨p (input 0).val, maps (input 0)⟩
      have hlocal : IsLocalPolynomial M H localP :=
        ⟨fun x => p (x 0), (isPolynomial_unary_iff M p).mpr hp, fun _ => rfl⟩
      let σ : (inducedSignature M H).Symbol := ⟨1, localP, hlocal⟩
      exact compatible σ (fun _ => ⟨u, hu⟩) (fun _ => ⟨v, hv⟩) (fun _ => same)
  have symmStep {x y} (h : Relation.SymmGen edge x y) :
      δ x y ∧ ∀ (hx : x ∈ H) (hy : y ∈ H), ε ⟨x, hx⟩ = ε ⟨y, hy⟩ :=
    h.elim step (fun hr =>
      let result := step hr
      ⟨δ.toSetoid.symm' result.1, fun hx hy => (result.2 hy hx).symm⟩)
  constructor
  · intro hab
    have chain := (generated_union_iff_unary_polynomial_chain M R ⊥ a.val b.val).mp (hγ ▸ hab)
    change Relation.ReflTransGen (Relation.SymmGen edge) a.val b.val at chain
    have stays {z : BinaryFree K}
        (hc : Relation.ReflTransGen (Relation.SymmGen edge) a.val z) :
        ∃ hz : z ∈ H, ε a = ε ⟨z, hz⟩ := by
      induction hc with
      | refl => exact ⟨a.property, rfl⟩
      | tail _ h ih =>
          obtain ⟨hx, hlabel⟩ := ih
          obtain ⟨hδ, hlabels⟩ := symmStep h
          have hy := δ.toSetoid.trans' (δ.toSetoid.symm' hδ) hx
          exact ⟨hy, hlabel.trans (hlabels hx hy)⟩
    exact (stays chain).choose_spec
  · intro h
    exact Congruence.rel_le_generated M R ⟨a.property, b.property, h⟩

/-- In the absence of a Taylor term, the free diagonal class has two classes
that support only constant and projection polynomials, with a prime pair
realizing the same two classes in the ambient free algebra. -/
theorem free_diagonal_projection_factor :
    FreeDiagonalProjectionFactorSpec.LocalFactor.{s, w} := by
  intro S K hK hfin noTaylor
  have : Finite (BinaryFree K) := (finite_free_in_variety K 2 (by decide) hK hfin).1
  obtain ⟨pick, hproj, hvalid⟩ := projectionInterpretation K hK hfin noTaylor
  let ε := diagonalLabel K pick
  have label (i : Fin 2) : ε (markedDiagonalGenerator K i) = decide (i = 1) := by
    change decide (pick 2 (idempotentClass K (diagonalRepresentative K
      (markedDiagonalGenerator K i))) = 1) = _
    rw [idempotentClass_marked, hproj]
  have hx : ε (markedDiagonalGenerator K 0) = false := label 0
  have hy : ε (markedDiagonalGenerator K 1) = true := label 1
  have hpoly (n : Nat) (p : (Fin n → freeDiagonalClass K) → freeDiagonalClass K)
      (hp : IsLocalPolynomial (binaryFreeAlgebra K) (freeDiagonalClass K) p) :=
    diagonalLabel_polynomial K pick hproj hvalid p hp
  have compatible : Compatible (inducedAlgebra (binaryFreeAlgebra K) (freeDiagonalClass K))
      (fun a b => ε a = ε b) := by
    rintro ⟨n, p, hp⟩ a b hij
    change ε (p a) = ε (p b)
    rcases hpoly n p hp with ⟨c, hc⟩ | ⟨i, hi⟩
    · exact (hc a).trans (hc b).symm
    · exact (hi a).trans ((hij i).trans (hi b).symm)
  let M := binaryFreeAlgebra K
  let δ := freeDiagonal K
  let γ := Congruence.generated M (diagonalKernel K ε)
  have leδ : γ ≤ δ := diagonal_kernel_le K ε
  have restrict (a b : freeDiagonalClass K) : γ a.val b.val ↔ ε a = ε b :=
    diagonal_kernel_restriction K ε compatible a b
  refine ⟨ε, hx, hy, hpoly, compatible, leδ, restrict, ?_⟩
  have gtγ : γ < δ := by
    apply lt_of_le_not_ge leδ
    intro h
    have both := h (Congruence.rel_le_generated M
      (fun a b => a = binaryGenerator K 0 ∧ b = binaryGenerator K 1) ⟨rfl, rfl⟩)
    have eq := (restrict (markedDiagonalGenerator K 0) (markedDiagonalGenerator K 1)).mp both
    rw [hx, hy] at eq
    contradiction
  have : Finite (Congruence M) := Finite.of_injective
    (fun θ : Congruence M => θ.toSetoid.r) (fun θ φ h => Congruence.ext fun a b =>
      Iff.of_eq (congrFun (congrFun h a) b))
  obtain ⟨α, hα, cov⟩ := exists_le_covBy_of_lt gtγ
  refine ⟨α, hα, cov, fun a b => ⟨?_, fun hab => hα ((restrict a b).mpr hab)⟩⟩
  have apart : ¬ α (binaryGenerator K 0) (binaryGenerator K 1) :=
    fun h => (not_le_of_gt cov.1) (free_diagonal_le K h)
  intro hab
  have near (a : freeDiagonalClass K) (i : Fin 2)
      (h : ε a = ε (markedDiagonalGenerator K i)) : α a.val (binaryGenerator K i) :=
    hα ((restrict a (markedDiagonalGenerator K i)).mpr h)
  have no_cross (a b : freeDiagonalClass K) (hab : α a.val b.val)
      (ha : ε a = false) (hb : ε b = true) : False :=
    apart (α.toSetoid.trans' (α.toSetoid.symm' (near a 0 (ha.trans hx.symm)))
      (α.toSetoid.trans' hab (near b 1 (hb.trans hy.symm))))
  cases ha : ε a <;> cases hb : ε b
  · rfl
  · exact (no_cross a b hab ha hb).elim
  · exact (no_cross b a (α.toSetoid.symm' hab) hb ha).elim
  · rfl

end TopicsUA.Tame
