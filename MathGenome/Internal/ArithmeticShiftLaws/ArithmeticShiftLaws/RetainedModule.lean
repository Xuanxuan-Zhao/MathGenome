import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RetainedModule
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.StableSpan
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalFactors
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalLabels

namespace ArithmeticShiftLaws.RetainedModule

open RetainedModuleSpec
open scoped Classical
noncomputable section

abbrev Retained := @RetainedModuleSpec.Retained
abbrev B := @RetainedModuleSpec.B
abbrev embed := @RetainedModuleSpec.embed
abbrev project := @RetainedModuleSpec.project
abbrev e := @RetainedModuleSpec.e
abbrev M := @RetainedModuleSpec.M
abbrev E := @RetainedModuleSpec.E
abbrev H := @RetainedModuleSpec.H
abbrev R := @RetainedModuleSpec.R
abbrev xi := @RetainedModuleSpec.xi
abbrev phase := @RetainedModuleSpec.phase
abbrev v := @RetainedModuleSpec.v

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem stableData : stableDataStatement := by
  intro A _ _ _ V Q W hV hQ hW
  cases subsingleton_or_nontrivial A with
  | inl h => exact Or.inl h
  | inr h =>
    let : Nontrivial A := h
    obtain ⟨D⟩ := localFactors W (Module.finrank_pos (R := ℂ) (M := W))
    obtain ⟨G, hG, hval, _⟩ := primeReducedMap_lift V Q hV hQ W hW Q hQ.1 (by rfl)
    exact Or.inr ⟨D, G, hG, hval⟩

variable {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)

private theorem embed_coord (a : B D G) (k : Fin D.count) :
    D.equiv (embed D G a) k = extend D G a k := by
  change D.equiv (D.equiv.symm (extend D G a)) k = _
  rw [AlgEquiv.apply_symm_apply]

private theorem project_coord (w : W) (j : Retained D G) :
    project D G w j = D.equiv w j.val := rfl

private theorem embed_zero : embed D G (0 : B D G) = 0 := by
  apply D.equiv.injective
  ext k
  rw [embed_coord, map_zero]
  by_cases hk : Summable (LocalLabelsSpec.zeroPrimeWeight (D.character k) G)
  · simp only [extend, dite_eq_left hk]
    rfl
  · simp [extend, hk]

private theorem embed_add (a b : B D G) :
    embed D G (a + b) = embed D G a + embed D G b := by
  apply D.equiv.injective
  ext k
  rw [map_add, Pi.add_apply, embed_coord, embed_coord, embed_coord]
  by_cases hk : Summable (LocalLabelsSpec.zeroPrimeWeight (D.character k) G)
  · simp only [extend, dite_eq_left hk]
    rfl
  · simp [extend, hk]

theorem embed_mul (a b : B D G) :
    embed D G (a * b) = embed D G a * embed D G b := by
  apply D.equiv.injective
  ext k
  rw [map_mul, Pi.mul_apply, embed_coord, embed_coord, embed_coord]
  by_cases hk : Summable (LocalLabelsSpec.zeroPrimeWeight (D.character k) G)
  · simp only [extend, dite_eq_left hk]
    rfl
  · simp [extend, hk]

theorem project_embed (a : B D G) : project D G (embed D G a) = a := by
  funext j
  rw [project_coord, embed_coord]
  rw [extend, dite_eq_left j.property]
  cases j
  rfl

theorem embed_project (w : W) : embed D G (project D G w) = e D G * w := by
  apply D.equiv.injective
  ext k
  rw [map_mul, Pi.mul_apply, embed_coord]
  change extend D G (project D G w) k = D.equiv (embed D G 1) k * D.equiv w k
  rw [embed_coord]
  by_cases hk : Summable (LocalLabelsSpec.zeroPrimeWeight (D.character k) G)
  · simp only [extend, dite_eq_left hk]
    change D.equiv w k = 1 * D.equiv w k
    rw [one_mul]
  · simp [extend, hk]

private theorem embed_scalars (c : Retained D G → ℂ) :
    embed D G (fun j => algebraMap ℂ _ (c j)) =
      ∑ j : Retained D G, c j • D.idempotent j.val := by
  apply D.equiv.injective
  ext k
  rw [embed_coord, map_sum, Finset.sum_apply]
  have hterm (j : Retained D G) :
      D.equiv (c j • D.idempotent j.val) k =
        if k = j.val then algebraMap ℂ _ (c j) else 0 := by
    rw [map_smul, Pi.smul_apply, D.idempotent_coord]
    split <;> simp [Algebra.algebraMap_eq_smul_one]
  simp_rw [hterm]
  by_cases hk : Summable (LocalLabelsSpec.zeroPrimeWeight (D.character k) G)
  · let j : Retained D G := ⟨k, hk⟩
    rw [Finset.sum_eq_single j]
    · simp [extend, hk, j]
    · intro i _ hij
      exact ite_eq_right (fun hki => hij (Subtype.ext hki.symm))
    · simp
  · rw [extend, dite_eq_right hk]
    symm
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (fun hkj : k = j.val => hk (hkj.symm ▸ j.property))

theorem algebra : algebraStatement := by
  intro A _ _ W D G
  refine ⟨?_, project_embed D G, embed_project D G, embed_mul D G⟩
  change embed D G 1 = _
  have hone : (fun j : Retained D G => algebraMap ℂ (D.factor j.val).Carrier 1) =
      (1 : B D G) := funext fun j => map_one (algebraMap ℂ (D.factor j.val).Carrier)
  rw [← hone, embed_scalars]
  simp

theorem span : spanStatement := by
  intro A _ _ V Q W D G hV hQ hW
  obtain ⟨G', _, _, hVprod⟩ := primeReducedMap_lift V Q hV hQ W hW Q hQ.1 (by rfl)
  let S : Set A := {x | ∃ s : ℕ, ∃ w : W, 0 < s ∧ SupportedOnPrimes s Q ∧
    (e D G : A) * V s * (w : A) = x}
  change RetainedModuleSpec.M D G V = Submodule.span ℂ S
  apply le_antisymm
  · rw [RetainedModuleSpec.M, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    apply Submodule.subset_span
    obtain ⟨hs, _, hsup, _, _, _⟩ := primeParts_spec Q n hQ.1 hn
    exact ⟨_, G' n, hs, hsup, by
      change (e D G : A) * V (primePart Q n) * (G' n : A) = (e D G : A) * V n
      rw [hVprod n hn, mul_assoc]⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, w, hs, hsup, rfl⟩
    have hw : (w : A) ∈ StableSpanSpec.primeAvoidingSpan V Q := by
      rw [← hW]
      exact w.property
    have hle : primeAvoidingSpan V Q ≤
        (M D G V).comap (LinearMap.mulLeft ℂ ((e D G : A) * V s)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, ht, htQ, rfl⟩
      have hc : s.Coprime t := by
        by_contra h
        obtain ⟨p, hp, hps, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
        exact htQ p (hsup p hp hps) hpt
      change (e D G : A) * V s * V t ∈ M D G V
      rw [mul_assoc, ← hV.2 s t hs ht hc]
      exact Submodule.mem_map.mpr
        ⟨V (s * t), Submodule.subset_span ⟨s * t, Nat.mul_pos hs ht, rfl⟩, rfl⟩
    exact hle hw

private theorem e_mul_mem (V : ℕ → A) (x : M D G V) : (e D G : A) * (x : A) = x := by
  obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp x.property
  change (e D G : A) * y = (x : A) at hy
  have heW : embed D G 1 * embed D G 1 = embed D G 1 := by
    rw [← embed_mul, one_mul]
  have he : (e D G : A) * (e D G : A) = (e D G : A) :=
    congrArg (fun w : W => (w : A)) heW
  rw [← hy, ← mul_assoc, he]

private theorem mul_mem (V : ℕ → A) (Q : Finset ℕ)
    (hV : IsMultiplicative V) (hQ : IsStablePrimeSet V Q)
    (hW : W.toSubmodule = primeAvoidingSpan V Q) (w : W) (x : M D G V) :
    (x : A) * (w : A) ∈ M D G V := by
  have hle : M D G V ≤ (M D G V).comap (LinearMap.mulRight ℂ (w : A)) := by
    change RetainedModuleSpec.M D G V ≤ _
    conv_lhs => rw [span V Q W D G hV hQ hW]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, u, hs, hsup, rfl⟩
    change (e D G : A) * V s * (u : A) * (w : A) ∈ M D G V
    change _ ∈ RetainedModuleSpec.M D G V
    rw [span V Q W D G hV hQ hW]
    exact Submodule.subset_span ⟨s, u * w, hs, hsup, by push_cast; simp only [e, mul_assoc]⟩
  exact hle x.property

/-- Multiplication by a retained algebra element on the projected arithmetic span. -/
def action (V : ℕ → A) (Q : Finset ℕ)
    (hV : IsMultiplicative V) (hQ : IsStablePrimeSet V Q)
    (hW : W.toSubmodule = primeAvoidingSpan V Q) : B D G →+* Module.End ℂ (M D G V) where
  toFun a :=
    { toFun := fun x => ⟨(x : A) * (embed D G a : A), mul_mem D G V Q hV hQ hW _ x⟩
      map_add' := fun x y => Subtype.ext (add_mul (x : A) (y : A) _)
      map_smul' := fun c x => Subtype.ext (by
        change (c • (x : A)) * (embed D G a : A) = c • ((x : A) * (embed D G a : A))
        rw [smul_mul_assoc]) }
  map_one' := by
    ext x
    change (x : A) * (e D G : A) = x
    rw [mul_comm, e_mul_mem]
  map_mul' a b := by
    ext x
    change (x : A) * (embed D G (a * b) : A) =
      ((x : A) * (embed D G b : A)) * (embed D G a : A)
    rw [embed_mul, Subalgebra.coe_mul]
    ac_rfl
  map_zero' := by
    ext x
    change (x : A) * (embed D G 0 : A) = 0
    rw [embed_zero, Subalgebra.coe_zero, mul_zero]
  map_add' a b := by
    ext x
    change (x : A) * (embed D G (a + b) : A) =
      (x : A) * (embed D G a : A) + (x : A) * (embed D G b : A)
    rw [embed_add, Subalgebra.coe_add, mul_add]

/-- The right action is precomposition with multiplication on M. Since B is
commutative it is represented by a ring homomorphism from B itself. -/
def rightAction {V : ℕ → A} (act : B D G →+* Module.End ℂ (M D G V)) (r : ℕ) :
    B D G →+* Module.End ℂ (E D G V r) where
  toFun a :=
    { toFun := fun ξ => ξ.comp (act a)
      map_add' := fun ξ η => by ext x i; rfl
      map_smul' := fun c ξ => by ext x i; rfl }
  map_one' := by
    ext ξ x i
    change ξ (act 1 x) i = ξ x i
    rw [map_one]
    rfl
  map_mul' a b := by
    ext ξ x i
    change ξ (act (a * b) x) i = ξ (act b (act a x)) i
    rw [mul_comm a b, map_mul]
    rfl
  map_zero' := by
    ext ξ x i
    change ξ (act 0 x) i = 0
    rw [map_zero]
    simp
  map_add' a b := by
    ext ξ x i
    change ξ (act (a + b) x) i = ξ (act a x) i + ξ (act b x) i
    rw [map_add]
    change ξ (act a x + act b x) i = _
    rw [map_add, Pi.add_apply]

/-- The module structure on M induced by multiplication by retained elements. -/
@[instance_reducible]
def spanModule (V : ℕ → A) (Q : Finset ℕ)
    (hV : IsMultiplicative V) (hQ : IsStablePrimeSet V Q)
    (hW : W.toSubmodule = primeAvoidingSpan V Q) : Module (B D G) (M D G V) :=
  Module.compHom _ (action D G V Q hV hQ hW)

/-- The observation module with the action given by precomposition. -/
@[instance_reducible]
def observationModule (V : ℕ → A) (Q : Finset ℕ)
    (hV : IsMultiplicative V) (hQ : IsStablePrimeSet V Q)
    (hW : W.toSubmodule = primeAvoidingSpan V Q) (r : ℕ) : Module (B D G) (E D G V r) :=
  Module.compHom _ (rightAction D G (action D G V Q hV hQ hW) r)

theorem actions : actionsStatement := by
  intro A _ _ V Q W D G r hV hQ hW
  exact ⟨action D G V Q hV hQ hW, rightAction D G (action D G V Q hV hQ hW) r,
    fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dimension : dimensionStatement := by
  intro A _ _ _ V W D G r
  change Module.finrank ℂ (M D G V →ₗ[ℂ] (Fin r → ℂ)) ≤ r * Module.finrank ℂ A
  rw [Module.finrank_linearMap, Module.finrank_fin_fun, mul_comm (Module.finrank ℂ (M D G V))]
  exact Nat.mul_le_mul_left r (Submodule.finrank_le (M D G V))

private theorem character_ker (j : Fin D.count) :
    (RingHom.ker (D.factor j).scalar.toRingHom) ^ D.exponent = ⊥ := by
  rw [← (D.factor j).ideal_eq_ker]
  exact D.ideal_pow_eq_bot j

private theorem unit_at (n : ℕ) (j : Retained D G) : IsUnit (H D G n j) := by
  change IsUnit (LocalLabelsSpec.unitPart (D.factor j.val).scalar (D.project j.val ∘ G) n)
  apply (UnitLog.unitIff (D.factor j.val).scalar D.exponent D.exponent_pos
    (character_ker D j.val) _).2
  change (D.factor j.val).scalar
    (∏ p ∈ n.primeFactors.filter (· ∉ (∅ : Finset ℕ)),
      LocalLabelsSpec.unitLabel (D.factor j.val).scalar (D.project j.val ∘ G) p
        (primeExponent p n)) ≠ 0
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  unfold LocalLabelsSpec.unitLabel
  split <;> simp_all

theorem split : splitStatement := by
  intro A _ _ W D G hG
  have hcomp (j : Retained D G) : IsMultiplicative (D.project j.val ∘ G) := by
    refine ⟨?_, ?_⟩
    · simp [Function.comp_apply, hG.1]
    · intro m n hm hn hc
      simp [Function.comp_apply, hG.2 m n hm hn hc]
  have hs (j : Retained D G) := LocalLabels.split (D.factor j.val).scalar D.exponent
    D.exponent_pos (character_ker D j.val) (D.project j.val ∘ G) (hcomp j)
  refine ⟨⟨funext fun j => (hs j).1.1, ?_⟩, ⟨funext fun j => (hs j).2.1.1, ?_⟩, ?_, ?_, ?_⟩
  · intro m n hm hn hc
    exact funext fun j => (hs j).1.2 m n hm hn hc
  · intro m n hm hn hc
    exact funext fun j => (hs j).2.1.2 m n hm hn hc
  · intro n
    exact Pi.isUnit_iff.mpr (unit_at D G n)
  · intro n hn
    exact funext fun j => ((hs j).2.2.1 n hn).2.trans (mul_comm _ _)
  · intro p k hp hk j
    have h := (hs j).2.2.2 p k hp hk
    have hu := UnitLog.unitIff (D.factor j.val).scalar D.exponent D.exponent_pos
      (character_ker D j.val) (D.project j.val (G (p ^ k)))
    simpa [RetainedModuleSpec.H, RetainedModuleSpec.R, LocalLabelsSpec.unitLabel,
      LocalLabelsSpec.removedLabel, hu, Function.comp_apply, ite_not] using h

private theorem scalarPhase_coe (z : ℂ) (hz : z ≠ 0) :
    (scalarPhase z : ℂ) = z / (‖z‖ : ℂ) := by
  simp [scalarPhase, hz]

private theorem phase_mul (j : Retained D G) : IsCompletelyMultiplicative (phase D G j) := by
  refine ⟨by simp [RetainedModuleSpec.phase], ?_⟩
  intro m n hm hn
  change RetainedModuleSpec.phase D G j (m * n) =
    RetainedModuleSpec.phase D G j m * RetainedModuleSpec.phase D G j n
  unfold RetainedModuleSpec.phase
  rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.prod_add_index']
  · simp
  · intro p k l
    exact pow_add _ _ _

theorem phases : phasesStatement := by
  intro A _ _ W D G
  refine ⟨fun j => ⟨phase_mul D G j, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    have hz := isUnit_iff_ne_zero.mp ((unit_at D G p j).map (D.factor j.val).scalar)
    unfold RetainedModuleSpec.phase
    rw [hp.factorization, Finsupp.prod_single_index (by simp)]
    rw [pow_one]
    exact scalarPhase_coe _ hz
  · funext j
    simp [RetainedModuleSpec.v, (phase_mul D G j).1]
  · intro m n hm hn
    funext j
    simp [RetainedModuleSpec.v, (phase_mul D G j).2 m n hm hn]
  · intro n
    apply Pi.isUnit_iff.mpr
    intro j
    have hunit : IsUnit (phase D G j n) := Group.isUnit _
    exact (hunit.map Circle.coeHom).map (algebraMap ℂ (D.factor j.val).Carrier)
  · intro n
    exact embed_scalars D G (fun j => (phase D G j n : ℂ))

theorem empty : emptyStatement := by
  intro A _ _ V W D G r h
  let := h
  have hb : Subsingleton (B D G) := inferInstance
  have he : RetainedModuleSpec.e D G = 0 := by
    change embed D G 1 = 0
    rw [Subsingleton.elim (1 : B D G) 0, embed_zero]
  have hm : M D G V = ⊥ := by
    simp [RetainedModuleSpec.M, he]
  have he' : Subsingleton (E D G V r) := by
    change Subsingleton (M D G V →ₗ[ℂ] (Fin r → ℂ))
    rw [hm]
    infer_instance
  let := he'
  exact ⟨hb, hm, he', fun _ _ _ => Subsingleton.elim _ _⟩

end

end ArithmeticShiftLaws.RetainedModule
