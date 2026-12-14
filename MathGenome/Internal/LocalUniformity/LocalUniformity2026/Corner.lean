import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Corner
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Batteries.Tactic.OpenPrivate
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LocalUniformity.Corner

open CornerSpec
open scoped BigOperators LocalUniformity.BchPolynomialSpec
open LieAlgebrasAndRepresentations

noncomputable section
universe u v

variable {N : NilpotentLieGroup.{u,v}} {k s : ℕ}

private local instance pointwiseLieRing {ι A : Type*} [LieRing A] : LieRing (ι → A) where
  bracket x y i := ⁅x i, y i⁆
  add_lie x y z := funext fun i => add_lie (x i) (y i) (z i)
  lie_add x y z := funext fun i => lie_add (x i) (y i) (z i)
  lie_self x := funext fun i => lie_self (x i)
  leibniz_lie x y z := funext fun i => leibniz_lie (x i) (y i) (z i)

private local instance pointwiseLieAlgebra {ι A : Type*} [LieRing A] [LieAlgebra ℝ A] :
    LieAlgebra ℝ (ι → A) where
  lie_smul r x y := funext fun i => lie_smul r (x i) (y i)

private def logFace (a : CubeVertex s) (x : N.Algebra) (w : CubeVertex s) :
    N.Algebra := if a ⊆ w then x else 0

private def generators (L : BchSpec.LieFiltration N k) :
    Set (CubeVertex s → N.Algebra) :=
  {f | ∃ a : CubeVertex s, ∃ x ∈ L.layer a.card, f = logFace a x}

private def logCubeSubmodule (L : BchSpec.LieFiltration N k) :
    Submodule ℝ (CubeVertex s → N.Algebra) where
  carrier := {z | ∃ a : CubeVertex s → N.Algebra,
    (∀ w, a w ∈ L.layer w.card) ∧ ∀ w, z w = ∑ j ∈ w.powerset, a j}
  zero_mem' := ⟨0, fun w => (L.layer w.card).zero_mem, by simp⟩
  add_mem' := by
    rintro z y ⟨a, ha, hza⟩ ⟨b, hb, hyb⟩
    exact ⟨a + b, fun w => (L.layer w.card).add_mem (ha w) (hb w), fun w => by
      simp [Pi.add_apply, hza w, hyb w, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c z ⟨a, ha, hz⟩
    exact ⟨c • a, fun w => (L.layer w.card).smul_mem c (ha w), fun w => by
      simp [Pi.smul_apply, hz w, Finset.smul_sum]⟩

private theorem spanning (L : BchSpec.LieFiltration N k) :
    Submodule.span ℝ (generators (s := s) L) = logCubeSubmodule L := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, x, hx, rfl⟩
    refine ⟨fun j => if j = a then x else 0, ?_, ?_⟩
    · intro j
      by_cases h : j = a
      · subst j
        simpa using hx
      · simp [h]
    · intro w
      simp [logFace, Finset.sum_ite_eq', Finset.mem_powerset]
  · rintro z ⟨a, ha, hz⟩
    have he : z = ∑ j : CubeVertex s, logFace j (a j) := by
      funext w
      rw [hz w, Finset.sum_apply]
      simp only [logFace, ← Finset.sum_filter]
      congr 1
      ext j
      simp
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, a j, ha j, rfl⟩

private theorem logFace_lie (a b : CubeVertex s) (x y : N.Algebra) :
    ⁅logFace a x, logFace b y⁆ = logFace (a ∪ b) ⁅x, y⁆ := by
  funext w
  by_cases ha : a ⊆ w <;> by_cases hb : b ⊆ w <;>
    change ⁅logFace a x w, logFace b y w⁆ = _ <;>
    simp [logFace, ha, hb, Finset.union_subset_iff]

private def logCube (L : BchSpec.LieFiltration N k) :
    LieSubalgebra ℝ (CubeVertex s → N.Algebra) where
  toSubmodule := Submodule.span ℝ (generators L)
  lie_mem' := by
    intro x y hx hy
    change ⁅x, y⁆ ∈ Submodule.span ℝ (generators L)
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨a, X, hX, rfl⟩ := hx
      obtain ⟨b, Y, hY, rfl⟩ := hy
      rw [logFace_lie]
      exact Submodule.subset_span ⟨a ∪ b, ⁅X, Y⁆,
        L.decreasing (Finset.card_union_le a b) (L.bracket_mem _ _ hX hY), rfl⟩
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ h₁ h₂ => simpa [add_lie] using add_mem h₁ h₂
    | add_right _ _ _ _ _ _ h₁ h₂ => simpa [lie_add] using add_mem h₁ h₂
    | smul_left r _ _ _ _ h => simpa [smul_lie] using Submodule.smul_mem _ r h
    | smul_right r _ _ _ _ h => simpa [lie_smul] using Submodule.smul_mem _ r h

private theorem mem_logCube (X : FilteredNilmanifold N k) (L : BchSpec.LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = X.lieLayer i) (z : CubeVertex s → N.Algebra) :
    z ∈ logCube L ↔ BooleanLogCube X z := by
  change z ∈ Submodule.span ℝ (generators L) ↔ _
  rw [spanning]
  change (∃ a : CubeVertex s → N.Algebra, (∀ w, a w ∈ (L.layer w.card : Set N.Algebra)) ∧
    ∀ w, z w = ∑ j ∈ w.powerset, a j) ↔ _
  simp only [hL, BooleanLogCube]

open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem exp_zero : N.exp 0 = 1 := by
  simpa [NilpotentLieGroup.realPower] using Bch.integerPower N (1 : N.G) (0 : ℤ)

private theorem log_one : N.log (1 : N.G) = 0 := by
  rw [← exp_zero (N := N)]
  exact (Bch.diffeomorphism N).1 0

private theorem exp_neg (x : N.Algebra) : N.exp (-x) = (N.exp x)⁻¹ := by
  simpa [NilpotentLieGroup.realPower, (Bch.diffeomorphism N).1 x] using
    Bch.integerPower N (N.exp x) (-1 : ℤ)

private theorem eval_law (r : ℕ) (x y : CubeVertex s → N.Algebra) (a : CubeVertex s) :
    BchPolynomialSpec.lawValue r x y a = BchPolynomialSpec.lawValue r (x a) (y a) := by
  open LieAlgebrasAndRepresentations.NilpotentBCH in
    change (truncatedPolynomial ℚ r).eval (inputMap x y) a =
      (truncatedPolynomial ℚ r).eval (inputMap (x a) (y a))
  open LieAlgebrasAndRepresentations.NilpotentBCH in
    have evalTree (w : Word (FormalBCH.Two ℚ)) :
        w.eval (k := ℚ) (inputMap x y) a = w.eval (k := ℚ) (inputMap (x a) (y a)) := by
      induction w with
      | letter => rfl
      | bracket i j hi hj => exact congrArg₂ (fun u v : N.Algebra => ⁅u, v⁆) hi hj
  open LieAlgebrasAndRepresentations.NilpotentBCH in
    generalize truncatedPolynomial ℚ r = p
    induction p with
    | nil => rfl
    | cons entry rest ih =>
      obtain ⟨c, w⟩ := entry
      exact congrArg₂ (fun u v : N.Algebra => c • u + v) (evalTree w) ih

private theorem law_mem {A : Type u} [LieRing A] [LieAlgebra ℝ A]
    (S : LieSubalgebra ℝ A) (r : ℕ) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    BchPolynomialSpec.lawValue r x y ∈ S := by
  open LieAlgebrasAndRepresentations.NilpotentBCH in
    have evalTree (w : Word (FormalBCH.Two ℚ)) :
        w.eval (k := ℚ) (inputMap x y) ∈ S := by
      induction w with
      | letter a =>
        change (a 0 : ℝ) • x + (a 1 : ℝ) • y ∈ S
        exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy)
      | bracket a b ha hb => exact S.lie_mem ha hb
  open LieAlgebrasAndRepresentations.NilpotentBCH in
    change (truncatedPolynomial ℚ r).eval (inputMap x y) ∈ S
  open LieAlgebrasAndRepresentations.NilpotentBCH in
    generalize truncatedPolynomial ℚ r = p
    induction p with
    | nil => exact S.zero_mem
    | cons a rest ih => exact S.add_mem (S.smul_mem (a.1 : ℝ) (evalTree a.2)) ih

private def cubeGroup (L : BchSpec.LieFiltration N k) : Subgroup (CubeVertex s → N.G) where
  carrier := {g | (fun w => N.log (g w)) ∈ logCube L}
  one_mem' := by
    change (fun _ : CubeVertex s => N.log (1 : N.G)) ∈ logCube L
    simp only [log_one]
    exact (logCube L).zero_mem
  mul_mem' := by
    intro g h hg hh
    change (fun w => N.log (g w * h w)) ∈ logCube L
    have he : (fun w => N.log (g w * h w)) =
        BchPolynomialSpec.lawValue k (fun w => N.log (g w)) (fun w => N.log (h w)) := by
      funext w
      rw [eval_law, Bch.coordinateLaw N k (lowerCentral_eq_bot L)]
    rw [he]
    exact law_mem (logCube L) k hg hh
  inv_mem' := by
    intro g hg
    change (fun w => N.log ((g w)⁻¹)) ∈ logCube L
    have h (a : N.G) : N.log a⁻¹ = -N.log a := by
      rw [← (Bch.diffeomorphism N).2.1 a, ← exp_neg, (Bch.diffeomorphism N).1,
        (Bch.diffeomorphism N).1]
    simp only [h]
    exact (logCube L).neg_mem hg

private theorem cubeGroup_mem_face (L : BchSpec.LieFiltration N k) (a : CubeVertex s)
    (g : N.G) (hg : N.log g ∈ L.layer a.card) :
    face a g ∈ cubeGroup L := by
  change (fun w => N.log (face a g w)) ∈ Submodule.span ℝ (generators L)
  have he : (fun w => N.log (face a g w)) = logFace a (N.log g) := by
    funext w
    by_cases h : a ⊆ w <;> simp [face, logFace, h, log_one]
  rw [he]
  exact Submodule.subset_span ⟨a, _, hg, rfl⟩


private theorem polynomial_cube (X : FilteredNilmanifold N k)
    (L : BchSpec.LieFiltration N k) (hL : ∀ i, (L.layer i : Set N.Algebra) = X.lieLayer i)
    (p : X.AdaptedPolynomial) (n : ℝ) (h : Fin s → ℝ) :
    (fun w => FilteredNilmanifold.AdaptedPolynomial.eval X p (n + ∑ i ∈ w, h i)) ∈ cubeGroup L := by
  classical
  change (fun w => N.log (N.exp (∑ j : Fin (k + 1),
    (n + ∑ i ∈ w, h i) ^ j.val • p.coefficient j))) ∈ logCube L
  have hlog (z : N.Algebra) : N.log (N.exp z) = z := (Bch.diffeomorphism N).1 z
  simp only [hlog]
  let V := Submodule.span ℝ (generators (s := s) L)
  change _ ∈ V
  have he : (fun w : CubeVertex s => ∑ j : Fin (k + 1),
      (n + ∑ i ∈ w, h i) ^ j.val • p.coefficient j) =
    ∑ j : Fin (k + 1), (fun w : CubeVertex s =>
      (n + ∑ i ∈ w, h i) ^ j.val • p.coefficient j) := by
    ext w
    rw [Finset.sum_apply]
  rw [he]
  apply Submodule.sum_mem
  intro j _
  have hp : p.coefficient j ∈ L.layer j.val := by
    change p.coefficient j ∈ (L.layer j.val : Set N.Algebra)
    rw [hL]
    exact p.mem_layer j
  let f (w : CubeVertex s) : Option (Fin s) → ℝ
    | none => n
    | some i => if i ∈ w then h i else 0
  let f₀ : Option (Fin s) → ℝ := fun i => i.elim n h
  have hf (w : CubeVertex s) : (∑ i, f w i) = n + ∑ i ∈ w, h i := by
    rw [Fintype.sum_option]
    simp only [f, ← Finset.sum_filter]
    congr 2
    ext i
    simp
  have hsum : (fun w : CubeVertex s => (n + ∑ i ∈ w, h i) ^ j.val • p.coefficient j) =
      ∑ b : Fin j.val → Option (Fin s),
        (fun w : CubeVertex s => (∏ i, f w (b i)) • p.coefficient j) := by
    funext w
    rw [Finset.sum_apply, ← Finset.sum_smul, ← Fintype.sum_pow, hf]
  rw [hsum]
  apply Submodule.sum_mem
  intro b _
  let a := (Finset.univ.image b).eraseNone
  have hcard : a.card ≤ j.val :=
    ((Finset.card_eraseNone_le _).trans Finset.card_image_le).trans (by simp)
  have hprod (w : CubeVertex s) :
      (∏ i, f w (b i)) = if a ⊆ w then (∏ i, f₀ (b i)) else 0 := by
    have hsub : a ⊆ w ↔ ∀ i, (b i).elim True (· ∈ w) := by
      constructor
      · intro hw i
        cases hb : b i with
        | none => trivial
        | some t =>
          exact hw (Finset.mem_eraseNone.mpr (Finset.mem_image.mpr ⟨i, by simp, hb⟩))
      · intro hw t ht
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_eraseNone.mp ht)
        simpa [hi] using hw i
    have hite (i : Fin j.val) : f w (b i) =
        if (b i).elim True (· ∈ w) then f₀ (b i) else 0 := by
      cases b i with
      | none => simp [f, f₀]
      | some t => by_cases ht : t ∈ w <;> simp [ht, f, f₀]
    simp_rw [hite]
    rw [Fintype.prod_ite_zero]
    by_cases ha : a ⊆ w <;> simp [ha, ← hsub]
  have hterm : (fun w : CubeVertex s => (∏ i, f w (b i)) • p.coefficient j) =
      logFace a ((∏ i, f₀ (b i)) • p.coefficient j) := by
    funext w
    rw [hprod]
    by_cases ha : a ⊆ w <;> simp [logFace, ha]
  rw [hterm]
  exact Submodule.subset_span ⟨a, _, (L.layer a.card).smul_mem _ (L.decreasing hcard hp), rfl⟩

private theorem reflect_mem (L : BchSpec.LieFiltration N k) {g : CubeVertex s → N.G}
    (hg : g ∈ cubeGroup L) : (fun w => g (Finset.univ \ w)) ∈ cubeGroup L := by
  classical
  let V := Submodule.span ℝ (generators (s := s) L)
  let R : (CubeVertex s → N.Algebra) →ₗ[ℝ] (CubeVertex s → N.Algebra) :=
    LinearMap.funLeft ℝ N.Algebra (fun w => Finset.univ \ w)
  have hR : V ≤ V.comap R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, x, hx, rfl⟩
    change R (logFace a x) ∈ V
    have he : R (logFace a x) =
        ∑ b ∈ a.powerset, ((-1 : ℝ) ^ b.card) • logFace b x := by
      funext w
      rw [Finset.sum_apply]
      let f (i : Fin s) : ℝ := if i ∈ w then -1 else 0
      have hsum := Finset.prod_add_one (f := f) a
      have hp (b : CubeVertex s) : ∏ i ∈ b, f i = if b ⊆ w then (-1 : ℝ) ^ b.card else 0 := by
        simp only [f, Finset.prod_ite_zero, Finset.prod_const, Finset.subset_iff]
      have hleft : (∏ i ∈ a, (f i + 1)) = if a ⊆ Finset.univ \ w then (1 : ℝ) else 0 := by
        have hval (i : Fin s) : f i + 1 = if i ∉ w then (1 : ℝ) else 0 := by
          by_cases hi : i ∈ w <;> simp [f, hi]
        simp only [hval, Finset.prod_ite_zero, Finset.prod_const_one, Finset.subset_iff,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
      change logFace a x (Finset.univ \ w) = _
      have hscale : logFace a x (Finset.univ \ w) = (∏ i ∈ a, (f i + 1)) • x := by
        rw [hleft]
        by_cases ha : a ⊆ Finset.univ \ w <;> simp [ha, logFace]
      rw [hscale, hsum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro b _
      rw [hp, Pi.smul_apply]
      by_cases hb : b ⊆ w <;> simp [hb, logFace]
    rw [he]
    exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ <|
      Submodule.subset_span ⟨b, x, L.decreasing
        (Finset.card_le_card (Finset.mem_powerset.mp hb)) hx, rfl⟩
  exact hR hg

private theorem log_eq_coeff {L : BchSpec.LieFiltration N k}
    {g : CubeVertex s → N.G} (hg : g ∈ cubeGroup L) (w : CubeVertex s)
    (hw : ∀ a ⊂ w, g a = 1) : N.log (g w) ∈ L.layer w.card := by
  change (fun a => N.log (g a)) ∈ Submodule.span ℝ (generators L) at hg
  rw [spanning] at hg
  obtain ⟨c, hc, he⟩ := hg
  change (∀ w, N.log (g w) = ∑ j ∈ w.powerset, c j) at he
  have hs (a : CubeVertex s) (hz : ∀ b ⊂ a, c b = 0) :
      N.log (g a) = c a := by
    rw [he a]
    apply Finset.sum_eq_single a
    · intro b hb hba
      exact hz b (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hb, hba⟩)
    · simp
  have hz (a : CubeVertex s) (ha : a ⊂ w) : c a = 0 := by
    induction a using (measure (fun b : CubeVertex s => b.card)).wf.induction with
    | h a ih =>
      rw [← hs a (fun b hb => ih b (Finset.card_lt_card hb) (hb.trans ha)), hw a ha,
        log_one]
  rw [hs w hz]
  exact hc w

private def strip {G : Type v} [Group G] (a : CubeVertex s) (g : CubeVertex s → G) :
    CubeVertex s → G := fun w => (face a (g a) w)⁻¹ * g w

private theorem strip_mem {L : BchSpec.LieFiltration N k}
    {g : CubeVertex s → N.G} (hg : g ∈ cubeGroup L) (a : CubeVertex s)
    (ha : ∀ b ⊂ a, g b = 1) : strip a g ∈ cubeGroup L :=
  (cubeGroup L).mul_mem ((cubeGroup L).inv_mem (cubeGroup_mem_face L a (g a)
    (log_eq_coeff hg a ha))) hg

private def recover {G : Type v} [Group G] :
    List (KnownVertex s) → (KnownVertex s → G) → G
  | [], _ => 1
  | a :: l, g => g a * recover l (fun w => (face a.val (g a) w.val)⁻¹ * g w)

private theorem recover_eq {L : BchSpec.LieFiltration N k} (hks : k < s)
    (l : List (KnownVertex s))
    (hl : l.Pairwise (fun a b => ¬ b.val ⊆ a.val))
    (hprefix : ∀ a : KnownVertex s, a ∉ l → ∀ b ∈ l, ¬ b.val ⊆ a.val)
    (g : CubeVertex s → N.G) (hg : g ∈ cubeGroup L)
    (hgOne : ∀ a : KnownVertex s, a ∉ l → g a.val = 1) :
    g Finset.univ = recover l (fun w => g w.val) := by
  induction l generalizing g with
  | nil =>
    have hTop := log_eq_coeff hg (Finset.univ : CubeVertex s) (fun a ha =>
      hgOne ⟨a, ha.ne⟩ (by simp))
    have hzero : N.log (g Finset.univ) = 0 := by
      simpa [L.trivial s hks] using hTop
    simpa [recover, hzero, exp_zero] using ((Bch.diffeomorphism N).2.1 (g Finset.univ)).symm
  | cons a l ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hl
    have hBefore (b : CubeVertex s) (hb : b ⊂ a.val) : g b = 1 := by
      have hbtop : b ≠ (Finset.univ : CubeVertex s) := fun h =>
        hb.not_ge (by rw [h]; exact Finset.subset_univ _)
      apply hgOne ⟨b, hbtop⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun he => hb.ne (congrArg Subtype.val he),
        fun hm => hHead _ hm hb.le⟩
    have hNext : ∀ w : KnownVertex s, w ∉ l → ∀ b ∈ l, ¬ b.val ⊆ w.val := by
      intro w hw b hb
      by_cases he : w = a
      · subst w
        exact hHead b hb
      · exact hprefix w (by simp [he, hw]) b (by simp [hb])
    have hStripOne : ∀ w : KnownVertex s, w ∉ l → strip a.val g w.val = 1 := by
      intro w hw
      by_cases he : w = a
      · subst w
        simp [strip, face]
      · have hp : w ∉ a :: l := by simp [he, hw]
        have hno := hprefix w hp a (by simp)
        simp [strip, face, hno, hgOne w hp]
    have hr := ih hTail hNext (strip a.val g) (strip_mem hg a.val hBefore) hStripOne
    change g Finset.univ = g a.val * recover l (fun w => strip a.val g w.val)
    rw [← hr]
    simp [strip, face]

private noncomputable def eliminationOrder (s : ℕ) : List (KnownVertex s) :=
  (Finset.univ : Finset (KnownVertex s)).toList.mergeSort
    (fun a b => decide (a.val.card ≤ b.val.card))

private theorem mem_eliminationOrder (a : KnownVertex s) : a ∈ eliminationOrder s := by
  rw [eliminationOrder, List.mem_mergeSort]
  simp

private theorem eliminationOrder_pairwise (s : ℕ) :
    (eliminationOrder s).Pairwise (fun a b => ¬ b.val ⊆ a.val) := by
  classical
  have hs : (eliminationOrder s).Pairwise (fun a b => a.val.card ≤ b.val.card) := by
    unfold eliminationOrder
    simpa using List.pairwise_mergeSort
      (le := fun (a b : KnownVertex s) => decide (a.val.card ≤ b.val.card))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total a.val.card b.val.card) ((Finset.univ : Finset (KnownVertex s)).toList)
  have hn : (eliminationOrder s).Nodup :=
    ((List.mergeSort_perm _ _).nodup_iff).2 (Finset.nodup_toList _)
  exact (hs.and hn).imp fun ⟨hcard, hne⟩ hsub =>
    hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard).symm)

private theorem map_recover {G : Type*} {H : Type v} [Group G] [Group H] (f : G →* H)
    (l : List (KnownVertex s)) (g : KnownVertex s → G) :
    f (recover l g) = recover l (fun w => f (g w)) := by
  induction l generalizing g with
  | nil => simp [recover]
  | cons a l ih =>
    simp only [recover, map_mul, ih, map_inv]
    congr 2
    funext w
    by_cases h : a.val ⊆ w.val <;> simp [face, h]

theorem word : wordStatement.{u,v} := by
  intro k s hks
  let r := recover (eliminationOrder s) (fun a => FreeGroup.of a)
  obtain ⟨l, he⟩ : ∃ l, FreeGroup.mk l = r := Quot.exists_rep r
  refine ⟨l.map (fun (w, sign) => (w, !sign)), ?_, ?_⟩
  · intro N X g hg
    obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
    have hmem : g ∈ cubeGroup L := (mem_logCube X L (fun i => (hL i).1) _).2 hg
    have hnone : ∀ a : KnownVertex s, a ∉ eliminationOrder s → False :=
      fun a ha => ha (mem_eliminationOrder a)
    rw [recover_eq hks (eliminationOrder s) (eliminationOrder_pairwise s)
      (fun a ha => (hnone a ha).elim) g hmem (fun a ha => (hnone a ha).elim)]
    have h := map_recover (FreeGroup.lift (fun w : KnownVertex s => g w.val))
      (eliminationOrder s) (fun a => FreeGroup.of a)
    simp only [FreeGroup.lift_apply_of] at h
    rw [← h, show recover (eliminationOrder s) (fun a => FreeGroup.of a) = r from rfl,
      ← he, FreeGroup.lift_mk]
    simp only [evalWord, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨w, sign⟩ _
    cases sign <;> rfl
  · intro G _ Γ g hg
    unfold evalWord
    apply Subgroup.list_prod_mem
    intro a ha
    obtain ⟨⟨w, b⟩, _, rfl⟩ := List.mem_map.mp ha
    cases b
    · exact hg w
    · exact Γ.inv_mem (hg w)

/-- Equality of projected known corners forces equality at the omitted corner. -/
theorem omitted_eq {X : FilteredNilmanifold N k} (hks : k < s)
    {g g' : CubeVertex s → N.G} (hg : IsGroupCube X g) (hg' : IsGroupCube X g')
    (h : knownCorners (X := X) g = knownCorners g') :
    (QuotientGroup.mk (s := X.lattice) (g Finset.univ)) = QuotientGroup.mk (g' Finset.univ) := by
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  have hm (f : CubeVertex s → N.G) : f ∈ cubeGroup L ↔ IsGroupCube X f :=
    mem_logCube X L (fun i => (hL i).1) _
  have hdiff : IsGroupCube X (g⁻¹ * g') :=
    (hm _).1 ((cubeGroup L).mul_mem ((cubeGroup L).inv_mem ((hm _).2 hg)) ((hm _).2 hg'))
  obtain ⟨w, hw, hΓ⟩ := word.{u,v} k s hks
  apply QuotientGroup.eq.mpr
  change (g⁻¹ * g') Finset.univ ∈ X.lattice
  rw [hw N X _ hdiff]
  apply hΓ N.G X.lattice
  intro a
  exact QuotientGroup.eq.mp (congrFun h a)


private def faceBox (K : CubeVertex s → Set N.G) :
    List (KnownVertex s) → Set (CubeVertex s → N.G)
  | [] => face Finset.univ '' K Finset.univ
  | a :: l => (fun p : N.G × (CubeVertex s → N.G) => face a.val p.1 * p.2) ''
      (K a.val ×ˢ faceBox K l)

private theorem continuous_face (a : CubeVertex s) :
    Continuous (face (G := N.G) a) := by
  apply continuous_pi
  intro w
  by_cases h : a ⊆ w
  · have he : (fun x : N.G => face a x w) = id := funext fun x => by simp [face, h]
    rw [he]
    exact continuous_id
  · simpa [face, h] using (continuous_const : Continuous (fun _ : N.G => (1 : N.G)))

private theorem isCompact_faceBox {K : CubeVertex s → Set N.G} (hK : ∀ w, IsCompact (K w))
    (l : List (KnownVertex s)) : IsCompact (faceBox K l) := by
  induction l with
  | nil => exact (hK _).image (continuous_face _)
  | cons a l ih => exact ((hK _).prod ih).image (((continuous_face _).comp continuous_fst).mul continuous_snd)

private theorem faceBox_mem {K : CubeVertex s → Set N.G} (L : BchSpec.LieFiltration N k)
    (hK : ∀ w x, x ∈ K w → N.log x ∈ L.layer w.card)
    (l : List (KnownVertex s)) (g : CubeVertex s → N.G) (hg : g ∈ faceBox K l) :
    g ∈ cubeGroup L := by
  induction l generalizing g with
  | nil =>
    obtain ⟨x, hx, rfl⟩ := hg
    exact cubeGroup_mem_face L _ x (hK _ _ hx)
  | cons a l ih =>
    obtain ⟨⟨x, f⟩, ⟨hx, hf⟩, rfl⟩ := hg
    exact (cubeGroup L).mul_mem (cubeGroup_mem_face L _ x (hK _ _ hx)) (ih f hf)

private theorem mem_productLattice {Γ : Subgroup N.G} {g : CubeVertex s → N.G} :
    g ∈ productLattice s Γ ↔ ∀ a, g a ∈ Γ := by
  simp [productLattice, Subgroup.mem_pi]

private theorem face_mem_productLattice {Γ : Subgroup N.G} (a : CubeVertex s)
    {g : N.G} (hg : g ∈ Γ) : face a g ∈ productLattice s Γ := by
  rw [mem_productLattice]
  intro b
  by_cases hb : a ⊆ b <;> simp [face, hb, hg, Γ.one_mem]

private theorem layer_log_iff (X : FilteredNilmanifold N k) (L : BchSpec.LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = X.lieLayer i) (j : ℕ) (g : N.G) :
    N.log g ∈ L.layer j ↔ g ∈ X.layer j := by
  change N.log g ∈ (L.layer j : Set N.Algebra) ↔ _
  rw [hL]
  change N.exp (N.log g) ∈ X.layer j ↔ _
  rw [(Bch.diffeomorphism N).2.1 g]

private theorem select_lattice_representative (X : FilteredNilmanifold N k)
    (L : BchSpec.LieFiltration N k) (hL : ∀ i, (L.layer i : Set N.Algebra) = X.lieLayer i)
    (K : CubeVertex s → Set N.G)
    (hK : ∀ w (x : N.G), x ∈ X.layer w.card →
      ∃ γ ∈ X.lattice, γ ∈ X.layer w.card ∧ x * γ ∈ K w)
    (l : List (KnownVertex s)) (hl : l.Pairwise (fun a b => ¬ b.val ⊆ a.val))
    (hprefix : ∀ a : KnownVertex s, a ∉ l → ∀ b ∈ l, ¬ b.val ⊆ a.val)
    (g : CubeVertex s → N.G) (hg : g ∈ cubeGroup L)
    (hgOne : ∀ a : KnownVertex s, a ∉ l → g a.val = 1) :
    ∃ g' ∈ faceBox K l, g⁻¹ * g' ∈ productLattice s X.lattice := by
  let Λ := productLattice s X.lattice
  induction l generalizing g with
  | nil =>
    have hTop := log_eq_coeff hg (Finset.univ : CubeVertex s) (fun a ha =>
      hgOne ⟨a, ha.ne⟩ (by simp))
    obtain ⟨γ, hγ, _, hKγ⟩ := hK Finset.univ (g Finset.univ) ((layer_log_iff X L hL _ _).mp hTop)
    have he : g = face Finset.univ (g Finset.univ) := by
      funext w
      by_cases hw : w = Finset.univ
      · subst w
        simp [face]
      · have h₁ : ¬ (Finset.univ : CubeVertex s) ⊆ w := fun hw' =>
          hw (Finset.eq_univ_of_forall fun x => hw' (Finset.mem_univ x))
        simp [face, h₁, hgOne ⟨w, hw⟩ (by simp)]
    refine ⟨face Finset.univ (g Finset.univ * γ), ⟨_, hKγ, rfl⟩, ?_⟩
    have hdiff : g⁻¹ * face Finset.univ (g Finset.univ * γ) = face Finset.univ γ := by
      funext w
      change (g w)⁻¹ * face Finset.univ (g Finset.univ * γ) w = _
      rw [congrFun he w]
      by_cases hw : (Finset.univ : CubeVertex s) ⊆ w <;> simp [face, hw]
    rw [hdiff]
    exact face_mem_productLattice _ hγ
  | cons a l ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hl
    have hBefore (b : CubeVertex s) (hb : b ⊂ a.val) : g b = 1 := by
      have hbtop : b ≠ (Finset.univ : CubeVertex s) := fun h =>
        hb.not_ge (by rw [h]; exact Finset.subset_univ _)
      apply hgOne ⟨b, hbtop⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun he => hb.ne (congrArg Subtype.val he), fun hm => hHead _ hm hb.le⟩
    obtain ⟨γ, hγ, hγLayer, hKγ⟩ := hK a.val (g a.val)
      ((layer_log_iff X L hL _ _).mp (log_eq_coeff hg a.val hBefore))
    let p := g * face a.val γ
    have hp : p ∈ cubeGroup L :=
      (cubeGroup L).mul_mem hg (cubeGroup_mem_face L a.val γ
        ((layer_log_iff X L hL _ _).mpr hγLayer))
    have hPrior (w : KnownVertex s) (hw : w ∉ a :: l) : p w.val = 1 := by
      change g w.val * face a.val γ w.val = 1
      simp [face, hprefix w hw a (by simp), hgOne w hw]
    have hpBefore (b : CubeVertex s) (hb : b ⊂ a.val) : p b = 1 := by
      change g b * face a.val γ b = 1
      simp [face, hb.not_ge, hBefore b hb]
    have hNext : ∀ w : KnownVertex s, w ∉ l → ∀ b ∈ l, ¬ b.val ⊆ w.val := by
      intro w hw b hb
      by_cases he : w = a
      · subst w
        exact hHead b hb
      · exact hprefix w (by simp [he, hw]) b (by simp [hb])
    have hStripOne : ∀ w : KnownVertex s, w ∉ l → strip a.val p w.val = 1 := by
      intro w hw
      by_cases he : w = a
      · subst w
        simp [strip, face]
      · have hw' : w ∉ a :: l := by simp [he, hw]
        simp [strip, face, hprefix w hw' a (by simp), hPrior w hw']
    obtain ⟨q, hq, hLq⟩ :=
      ih hTail hNext (strip a.val p) (strip_mem hp a.val hpBefore) hStripOne
    have ha : p a.val = g a.val * γ := by simp [p, face]
    refine ⟨face a.val (p a.val) * q, ⟨(p a.val, q), ⟨ha ▸ hKγ, hq⟩, rfl⟩, ?_⟩
    have hform : g⁻¹ * (face a.val (p a.val) * q) =
        face a.val γ * ((strip a.val p)⁻¹ * q) := by
      change _ = face a.val γ * (((face a.val (p a.val))⁻¹ * (g * face a.val γ))⁻¹ * q)
      group
    rw [hform]
    exact Λ.mul_mem (face_mem_productLattice _ hγ) hLq

private theorem compact_coset_representatives {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)] :
    ∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ x ∈ K, (QuotientGroup.mk (s := Γ) g) = QuotientGroup.mk x := by
  classical
  choose K hK hKnhds using fun g : G => exists_compact_mem_nhds g
  let π : G → G ⧸ Γ := QuotientGroup.mk
  let U (g : G) := π '' interior (K g)
  have hU (g : G) : IsOpen (U g) := QuotientGroup.isOpenMap_coe _ isOpen_interior
  have hcover : Set.univ ⊆ ⋃ g, U g := by
    intro y _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact Set.mem_iUnion.mpr ⟨g, ⟨g, mem_interior_iff_mem_nhds.mpr (hKnhds g), rfl⟩⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  refine ⟨⋃ g ∈ J, K g, J.finite_toSet.isCompact_biUnion (fun g _ => hK g), ?_⟩
  intro g
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hJ (Set.mem_univ (π g)))
  obtain ⟨hjJ, x, hx, he⟩ := Set.mem_iUnion.mp hj
  exact ⟨x, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjJ, interior_subset hx⟩⟩, he.symm⟩

private theorem rationalCube (X : FilteredNilmanifold N k) (L : BchSpec.LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = X.lieLayer i) :
    IsRationalSubgroup (productLattice s X.lattice) (cubeGroup L) := by
  classical
  let C := cubeGroup (s := s) L
  let Λ := (productLattice s X.lattice).subgroupOf C
  refine ⟨?_, ?_, ?_⟩
  · have he : (C : Set (CubeVertex s → N.G)) =
        (fun z : CubeVertex s → N.Algebra => fun w => N.exp (z w)) ''
          (logCube (s := s) L : Set (CubeVertex s → N.Algebra)) := by
      ext g
      constructor
      · intro hg
        exact ⟨fun w => N.log (g w), hg,
          funext fun w => (Bch.diffeomorphism N).2.1 (g w)⟩
      · rintro ⟨z, hz, rfl⟩
        change (fun w => N.log (N.exp (z w))) ∈ logCube L
        rw [show (fun w => N.log (N.exp (z w))) = z from
          funext fun w => (Bch.diffeomorphism N).1 (z w)]
        exact hz
    rw [he]
    have hc : IsConnected (logCube (s := s) L : Set (CubeVertex s → N.Algebra)) :=
      (logCube (s := s) L).toSubmodule.convex.isConnected ⟨0, (logCube L).zero_mem⟩
    exact hc.image _ (continuous_pi fun w =>
      (Bch.diffeomorphism N).2.2.1.continuous.comp (continuous_apply w)).continuousOn
  · let : DiscreteTopology X.lattice := X.isLattice.1
    let f : Λ → (CubeVertex s → X.lattice) :=
      fun x a => ⟨x.val.val a, (mem_productLattice.mp x.property) a⟩
    have he : Topology.IsEmbedding
        (fun x : CubeVertex s → X.lattice => fun a => (x a : N.G)) :=
      Topology.IsEmbedding.piMap fun _ => Topology.IsEmbedding.subtypeVal
    exact (he.of_comp_iff.mp (show Topology.IsEmbedding
      ((fun x : CubeVertex s → X.lattice => fun a => (x a : N.G)) ∘ f) from
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)).discreteTopology
  · let e : N.Model ≃ₜ N.G :=
      { toEquiv := ⟨N.exp, N.log, (Bch.diffeomorphism N).1, (Bch.diffeomorphism N).2.1⟩
        continuous_toFun := (Bch.diffeomorphism N).2.2.1.continuous
        continuous_invFun := (Bch.diffeomorphism N).2.2.2.continuous }
    let : LocallyCompactSpace N.G := e.locallyCompactSpace_iff.mp inferInstance
    have hlayer (w : CubeVertex s) : ∃ K : Set N.G, IsCompact K ∧
        K ⊆ (X.layer w.card : Set N.G) ∧ ∀ x ∈ X.layer w.card,
          ∃ γ ∈ X.lattice, γ ∈ X.layer w.card ∧ x * γ ∈ K := by
      let H := X.layer w.card
      let : LocallyCompactSpace H := (X.closed w.card).locallyCompactSpace
      let : CompactSpace (H ⧸ X.lattice.subgroupOf H) := (X.rational w.card).2
      obtain ⟨T, hT, hrep⟩ := compact_coset_representatives (X.lattice.subgroupOf H)
      refine ⟨Subtype.val '' T, hT.image continuous_subtype_val, ?_, ?_⟩
      · rintro _ ⟨x, _, rfl⟩
        exact x.property
      · intro x hx
        let x' : H := ⟨x, hx⟩
        obtain ⟨y, hy, heq⟩ := hrep x'
        have hγ := QuotientGroup.eq.mp heq
        refine ⟨↑(x'⁻¹ * y), hγ, (x'⁻¹ * y).property, ⟨y, hy, ?_⟩⟩
        change y.val = x * (x⁻¹ * y.val)
        group
    choose K hK hKlayer hKrep using hlayer
    let l := eliminationOrder s
    let D := faceBox K l
    have hD : IsCompact D := isCompact_faceBox hK _
    have hDC (g : D) : g.val ∈ C := faceBox_mem L
      (fun w x hx => (layer_log_iff X L hL _ _).mpr (hKlayer w hx)) _ _ g.property
    let f : D → C ⧸ Λ := fun g => QuotientGroup.mk (⟨g.val, hDC g⟩ : C)
    have hf : Continuous f :=
      QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _)
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      have hnone (a : KnownVertex s) (ha : a ∉ l) : False := ha (mem_eliminationOrder a)
      obtain ⟨g', hg'D, hdiff⟩ := select_lattice_representative X L hL K hKrep l
        (eliminationOrder_pairwise _) (fun a ha => (hnone a ha).elim) g.val g.property
        (fun a ha => (hnone a ha).elim)
      refine ⟨⟨g', hg'D⟩, ?_⟩
      exact (QuotientGroup.eq.mpr (show g⁻¹ * (⟨g', hDC ⟨g', hg'D⟩⟩ : C) ∈ Λ from hdiff)).symm
    let : CompactSpace D := isCompact_iff_compactSpace.mp hD
    exact isCompact_univ_iff.mp (by simpa [Set.image_univ, hsurj.range_eq] using isCompact_univ.image hf)

/-- The exponential Boolean-face group is rational and contains the adapted polynomial cubes. -/
theorem algebra : algebraStatement.{u,v} := by
  intro N k s X
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  have hLayer : ∀ i, (L.layer i : Set N.Algebra) = X.lieLayer i := fun i => (hL i).1
  exact ⟨cubeGroup L, fun g => mem_logCube X L hLayer _, rationalCube X L hLayer,
    polynomial_cube X L hLayer, fun _ hg => reflect_mem L hg⟩

open private chainDistance_nonneg chainDistance_self chainDistance_comm chainDistance_triangle
  chainDistance_le_stepCost chainDistance_mul_le quotientDistance_approx quotientDistance_le
  basis_respectsFiltration budget_one_le budget_absorb_power
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private coordinateGrids_iff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates
open private budget_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient

private abbrev budget := RationalOpsSpec.iteratedBudget

variable {d : ℕ} {X : FilteredNilmanifold N k}

private theorem budget_ge_input (d M C : ℕ) (hM : 1 ≤ M) : M ≤ budget d M C := by
  change M ≤ ((d + 2) * M) ^ ((d + 2) ^ (3 * C))
  have hp := Nat.pow_le_pow_right
    (show 0 < (d + 2) * M by positivity) (Nat.one_le_pow (3 * C) (d + 2) (by omega))
  exact (Nat.le_mul_of_pos_left M (by omega : 0 < d + 2)).trans (by simpa using hp)

private theorem exp_bijective (N : NilpotentLieGroup.{u,v}) : Function.Bijective N.exp :=
  ⟨(Bch.diffeomorphism N).1.injective, (Bch.diffeomorphism N).2.1.surjective⟩

private theorem log_layer_representatives (B : AdaptedIntegralBasis X d) (M : ℕ) (hM : 1 ≤ M)
    (hB : ChartSpec.RationalBasis B.basis M) (L : BchSpec.LieFiltration N k)
    (C : ℕ) (hg : ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d), N.lowerCentral (k + 1) = ⊥ → 1 ≤ M →
      ChartSpec.RationalBasis B.basis M →
      ∃ inner outer : ℕ, inner ≤ budget d M C ∧ outer ≤ budget d M C ∧
        GridsSpec.HasLogarithmicGrids B.basis X.lattice outer inner ∧
        ∀ g ∈ X.lattice, ChartSpec.logCoords B.basis g ∈ GridsSpec.DenominatorGrid d outer) :
    ∀ j (x : N.G), x ∈ X.layer j → ∃ γ ∈ X.lattice, γ ∈ X.layer j ∧
      ‖ChartSpec.logCoords B.basis (x * γ)‖ ≤ (budget d M C : ℝ) := by
  intro j x hx
  have hcut := lowerCentral_eq_bot L
  obtain ⟨q, q', hq, _, hgrids, _⟩ := hg N d M X B hcut hM hB
  obtain ⟨hqpos, _, hin, _⟩ := (coordinateGrids_iff B.basis X.lattice (exp_bijective N)).mp hgrids
  let hflag := GridsInducedCoordinates.adaptedIntegralBasis_isAdaptedFlag B
  obtain ⟨i, _, hi⟩ := hflag.2 j
  have htail (g : N.G) : g ∈ X.layer j ↔ ∀ l : Fin d, (l : ℕ) < i → ChartSpec.logCoords B.basis g l = 0 := by
    change _ ↔ ∀ l : Fin d, (l : ℕ) < i → B.basis.repr (N.log g) l = 0
    rw [← GridsInducedCoordinates.mem_tail_iff B.basis i (N.log g)]
    change g ∈ X.layer j ↔ N.log g ∈ (basisTail (fun l => B.basis l) i : Set N.Algebra)
    rw [← hi]
    change g ∈ X.layer j ↔ N.exp (N.log g) ∈ X.layer j
    rw [(Bch.diffeomorphism N).2.1 g]
  obtain ⟨γ, hγ, hearly, hlate⟩ := GridsInducedCoordinates.reduce_grid_tail hflag hcut
    (exp_bijective N) hqpos X.lattice hin i x
  have hγLayer : x * γ ∈ X.layer j := (htail _).mpr fun l hl => (hearly l hl).trans ((htail x).mp hx l hl)
  refine ⟨γ, hγ, ?_, (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun l => ?_⟩
  · simpa using (X.layer j).mul_mem ((X.layer j).inv_mem hx) hγLayer
  · by_cases hl : (l : ℕ) < i
    · rw [(htail _).mp hγLayer l hl, norm_zero]
      positivity
    · obtain ⟨hn, hb⟩ := hlate l (by omega)
      rw [Real.norm_of_nonneg hn]
      exact hb.le.trans (by exact_mod_cast hq)

private theorem coord_height_mono (B : AdaptedIntegralBasis X d) {M T : ℕ} (hMT : M ≤ T)
    (hB : ChartSpec.RationalBasis B.basis M) : ChartSpec.RationalBasis B.basis T := by
  intro i j l
  obtain ⟨a, ha, hb⟩ := hB i j l
  exact ⟨a, ha, hb.trans (by exact_mod_cast hMT)⟩

private theorem faceBox_radius (B : AdaptedIntegralBasis X d)
    (K : CubeVertex s → Set N.G) (R : ℝ) (hR : 0 ≤ R)
    (hK : ∀ w x, x ∈ K w → B.chainDistance 1 x ≤ R)
    (l : List (KnownVertex s)) (g : CubeVertex s → N.G) (hg : g ∈ faceBox K l) (w : CubeVertex s) :
    B.chainDistance 1 (g w) ≤ (l.length + 1) * R := by
  have hf (a : CubeVertex s) (x : N.G) (hx : x ∈ K a) : B.chainDistance 1 (face a x w) ≤ R := by
    by_cases h : a ⊆ w
    · simpa [face, h] using hK a x hx
    · simp [face, h, chainDistance_self, hR]
  induction l generalizing g with
  | nil =>
    obtain ⟨x, hx, rfl⟩ := hg
    simpa using hf _ x hx
  | cons a l ih =>
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hg
    change B.chainDistance 1 (face a.val x w * y w) ≤ _
    have h := (chainDistance_mul_le B (face a.val x w) (y w)).trans
      (add_le_add (hf a.val x hx) (ih y hy))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem boundedCubeRepresentatives (k s : ℕ) :
    ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (X : FilteredNilmanifold N k) (d M : ℕ)
      (B : AdaptedIntegralBasis X d), 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∀ g : CubeVertex s → N.G, IsGroupCube X g →
        ∃ g' : CubeVertex s → N.G, IsGroupCube X g' ∧
          (∀ w, (QuotientGroup.mk (s := X.lattice) (g w)) = QuotientGroup.mk (g' w)) ∧
          ∀ w, B.chainDistance 1 (g' w) ≤ ((eliminationOrder s).length + 1) * (budget d M C : ℝ) := by
  obtain ⟨Cg, hgrid⟩ := Grids.ambientGrids.{u,v} k k
  obtain ⟨_, Cc, hchart⟩ := Chart.coordinateChanges.{u,v} k k
  refine ⟨Cg + Cc + 1, ?_⟩
  intro N X d M B hM hB g hg
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  have hLayer (i : ℕ) : (L.layer i : Set N.Algebra) = X.lieLayer i := (hL i).1
  let R := budget d M Cg
  let K (w : CubeVertex s) :=
    {x : N.G | x ∈ X.layer w.card ∧ ‖ChartSpec.logCoords B.basis x‖ ≤ (R : ℝ)}
  have hK (w : CubeVertex s) (x : N.G) (hx : x ∈ X.layer w.card) :
      ∃ γ ∈ X.lattice, γ ∈ X.layer w.card ∧ x * γ ∈ K w := by
    obtain ⟨γ, hγ, hγlayer, hSize⟩ := log_layer_representatives B M hM hB L Cg hgrid _ x hx
    exact ⟨γ, hγ, hγlayer, (X.layer _).mul_mem hx hγlayer, hSize⟩
  have hnone (a : KnownVertex s) (ha : a ∉ eliminationOrder s) : False := ha (mem_eliminationOrder a)
  have hgC : g ∈ cubeGroup L := (mem_logCube X L hLayer _).2 hg
  obtain ⟨g', hg'K, hdiff⟩ := select_lattice_representative X L hLayer K hK
    (eliminationOrder s) (eliminationOrder_pairwise _) (fun a ha => (hnone a ha).elim) g hgC
    (fun a ha => (hnone a ha).elim)
  have hR := budget_ge_input d M Cg hM
  obtain ⟨J, hInv, _, _, hToOrdered, _, _⟩ := hchart N d R X.toFilteredLieGroup B.basis
    (lowerCentral_eq_bot L) (hM.trans hR) (coord_height_mono B hR hB) (basis_respectsFiltration B)
  obtain ⟨_, _, _, _, _, hSize⟩ := hToOrdered
  have hOrdered (x : N.G) : J (ChartSpec.logCoords B.basis x) = B.orderedChart x := by
    exact (B.bijective.2 x).elim fun y hy => by
      rw [← hy]
      exact (hInv y).trans (B.orderedChart.apply_symm_apply y).symm
  have hRadius (w : CubeVertex s) (x : N.G) (hx : x ∈ K w) :
      B.chainDistance 1 x ≤ (budget d M (Cg + Cc + 1) : ℝ) := by
    calc
      _ ≤ ‖B.orderedChart x‖ := by
        refine (chainDistance_le_stepCost B 1 x).trans ?_
        simp only [AdaptedIntegralBasis.stepCost, inv_one, mul_one, one_mul]
        exact min_le_right _ _
      _ ≤ (budget d R Cc : ℝ) := hOrdered x ▸ (hSize _ hx.2).1
      _ ≤ _ := by exact_mod_cast GridsInducedCoordinates.iteratedBudget_comp (d := d) (C := Cg) (D := Cc) hM
  exact ⟨g', (mem_logCube X L hLayer _).1 (faceBox_mem L
      (fun w x hx => (layer_log_iff X L hLayer _ _).mpr hx.1) _ _ hg'K),
    fun w => QuotientGroup.eq.mpr (mem_productLattice.mp hdiff w),
    faceBox_radius B K _ (Nat.cast_nonneg _) hRadius _ g' hg'K⟩

private theorem leftTranslation (k D b : ℕ) :
    ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (X : FilteredNilmanifold N k) (d M : ℕ)
      (B : AdaptedIntegralBasis X d), 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∀ a : N.G, B.chainDistance 1 a ≤ b * (budget d M D : ℝ) →
        ∀ x y, B.chainDistance (a * x) (a * y) ≤ (budget d M C : ℝ) * B.chainDistance x y := by
  obtain ⟨p, E, hend⟩ := ChainMetric.endpoint.{u,v} k k
  obtain ⟨Ct, htrans⟩ := ChainMetric.translationComparison.{u,v} k k
  let c := max D E
  let n := (b + 1) * (b + 2)^p
  let c' := c + n + 2 * (p + 2)
  refine ⟨c' + Ct + 1, ?_⟩
  intro N X d M B hM hB a ha x y
  obtain ⟨L, _⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  have hk := lowerCentral_eq_bot L
  let H := (budget d M c : ℝ)
  let U := (d + 2 : ℝ) * H
  let T := budget d M c'
  have hH : 1 ≤ H := budget_one_le d M c hM
  have hU : H ≤ U := by
    dsimp [U]
    apply le_mul_of_one_le_left (by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hd' : (budget d M D : ℝ) ≤ H :=
    Nat.cast_le.mpr (budget_mono le_rfl le_rfl (le_max_left ..) hM)
  have he' : (budget d M E : ℝ) ≤ H :=
    Nat.cast_le.mpr (budget_mono le_rfl le_rfl (le_max_right ..) hM)
  have ha' : B.chainDistance 1 a < (b : ℝ) * H + 1 := by
    have h := ha.trans (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg b))
    linarith
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := exists_lt_of_csInf_lt (show (Set.range fun l => B.chainCost 1 l a).Nonempty from
    ⟨_, ⟨[], rfl⟩⟩) ha'
  have hSize := hend N d M X B hk hM hB a l ((b : ℝ) * H + 1) hl.le
  have hb1 : (b : ℝ) * H + 1 ≤ (b + 1 : ℝ) * U := by
    calc
      _ ≤ (b + 1 : ℝ) * H := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hU (by positivity)
  have hb2 : 1 + ((b : ℝ) * H + 1) ≤ (b + 2 : ℝ) * U := by
    calc
      _ ≤ (b + 2 : ℝ) * H := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hU (by positivity)
  have hT : ‖ChartSpec.logCoords B.basis a‖ ≤ (T : ℝ) := by
    refine hSize.trans ?_
    calc
      _ ≤ U * ((b + 1 : ℝ) * U) * (((b + 2 : ℝ) * U)^p) :=
        mul_le_mul (mul_le_mul (he'.trans hU) hb1 (by positivity) (by linarith))
          (pow_le_pow_left₀ (by positivity) hb2 _) (by positivity) (by positivity)
      _ = (n : ℝ) * U^(p+2) := by
        simp only [n, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, mul_pow, pow_add]
        ring
      _ ≤ _ := by
        simpa only [ChainMetricSpec.budget, Nat.cast_add, Nat.cast_ofNat, U, H, T, c'] using
          budget_absorb_power d M c n (p + 2) hM
  have hMT := budget_ge_input d M c' hM
  have h := (htrans N d T X B hk (hM.trans hMT) (coord_height_mono B hMT hB) a hT).1 x y
  exact h.1.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (GridsInducedCoordinates.iteratedBudget_comp hM)) (chainDistance_nonneg B x y))

private theorem chainDistance_inv_radius (B : AdaptedIntegralBasis X d) (a : N.G) :
    B.chainDistance 1 a⁻¹ = B.chainDistance 1 a := by
  have h := ChainMetric.chainDistance_mul_right B 1 a⁻¹ a
  simpa [chainDistance_comm B a 1] using h.symm

private theorem word_translation_bound (B : AdaptedIntegralBasis X d)
    (R L ε : ℝ) (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hT : ∀ a : N.G, B.chainDistance 1 a ≤ R →
      ∀ x y, B.chainDistance (a * x) (a * y) ≤ L * B.chainDistance x y)
    (u v : KnownVertex s → N.G)
    (hu : ∀ i, B.chainDistance 1 (u i) ≤ R)
    (hv : ∀ i, B.chainDistance 1 (v i) ≤ R)
    (hclose : ∀ i, B.chainDistance (u i) (v i) ≤ ε)
    (w : List (KnownVertex s × Bool)) :
    B.chainDistance (evalWord w u) (evalWord w v) ≤ (2 * L)^(w.length + 1) * ε := by
  have hletter (i : KnownVertex s) (b : Bool) :
      B.chainDistance (if b then (u i)⁻¹ else u i) (if b then (v i)⁻¹ else v i) ≤ L * ε := by
    cases b
    · simpa only [Bool.false_eq_true, ite_false] using
        (hclose i).trans (le_mul_of_one_le_left hε hL)
    · simp only [ite_true]
      have h := hT (u i)⁻¹ (by simpa [chainDistance_inv_radius] using hu i) (u i) (v i)
      have h1 := ChainMetric.chainDistance_mul_right B (u i)⁻¹ (v i)⁻¹ (v i)
      rw [inv_mul_cancel] at h1
      rw [← h1, chainDistance_comm B _ 1]
      exact (by simpa using h : B.chainDistance 1 ((u i)⁻¹ * v i) ≤
        L * B.chainDistance (u i) (v i)).trans (mul_le_mul_of_nonneg_left (hclose i) (by linarith))
  induction w with
  | nil => simp [evalWord, chainDistance_self]; positivity
  | cons entry w ih =>
    obtain ⟨i, b⟩ := entry
    let a := if b then (u i)⁻¹ else u i
    let a' := if b then (v i)⁻¹ else v i
    let p := evalWord w u
    let q := evalWord w v
    have ha' : B.chainDistance 1 a' ≤ R := by
      cases b <;> simpa [a', chainDistance_inv_radius] using hv i
    change B.chainDistance (a * p) (a' * q) ≤ _
    calc
      _ ≤ B.chainDistance (a * p) (a' * p) + B.chainDistance (a' * p) (a' * q) :=
        chainDistance_triangle B _ _ _
      _ ≤ L * ε + L * ((2 * L)^(w.length + 1) * ε) := by
        rw [ChainMetric.chainDistance_mul_right]
        exact add_le_add (hletter i b) ((hT a' ha' p q).trans
          (mul_le_mul_of_nonneg_left ih (by linarith)))
      _ ≤ _ := by
        rw [List.length_cons, pow_succ' (2 * L) (w.length + 1)]
        have hpow : 1 ≤ (2 * L)^(w.length+1) := one_le_pow₀ (by linarith)
        nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hε)
          (show 0 ≤ L by linarith)]

/-- The missing vertex in the quotient is a quantitatively Lipschitz function of the known ones. -/
theorem completion : completionStatement.{u,v} := by
  classical
  intro k s hks
  obtain ⟨w, hw, hΓ⟩ := word.{u,v} k s hks
  obtain ⟨Cr, hrep⟩ := boundedCubeRepresentatives.{u,v} k s
  let r : ℝ := (eliminationOrder s).length + 1
  obtain ⟨Ct, htranslate⟩ := leftTranslation.{u,v} k Cr (2 * ((eliminationOrder s).length + 1) + 2)
  obtain ⟨Cd, hdia⟩ := Grids.fundamentalBox.{u,v} k k
  let Cw := Ct + 1 + 2 * (w.length + 3)
  let C := max Cd Cw
  refine ⟨C, ?_⟩
  intro N X d M B hM hB
  let fill (a : CubeImage (s := s) X) : X.Quotient :=
    QuotientGroup.mk (a.property.choose Finset.univ)
  have fill_eq (g : CubeVertex s → N.G) (hg : IsGroupCube X g) :
      fill ⟨knownCorners g, ⟨g, hg, rfl⟩⟩ = QuotientGroup.mk (g Finset.univ) := by
    exact omitted_eq hks (Exists.choose_spec (show ∃ f, IsGroupCube X f ∧
      knownCorners f = knownCorners g from ⟨g, hg, rfl⟩)).1 hg
      (Exists.choose_spec (show ∃ f, IsGroupCube X f ∧
        knownCorners f = knownCorners g from ⟨g, hg, rfl⟩)).2
  refine ⟨fill, fill_eq, ?_⟩
  intro a a' ξ hξ hclose
  obtain ⟨g, hg, hKnown⟩ := a.property
  obtain ⟨g', hg', hKnown'⟩ := a'.property
  obtain ⟨u, hu, huq, huR⟩ := hrep N X d M B hM hB g hg
  obtain ⟨v, hv, hvq, hvR⟩ := hrep N X d M B hM hB g' hg'
  have huK : knownCorners u = a.val := (funext fun (j : KnownVertex s) => (huq j.val).symm).trans hKnown
  have hvK : knownCorners v = a'.val := (funext fun (j : KnownVertex s) => (hvq j.val).symm).trans hKnown'
  have hfill : fill a = QuotientGroup.mk (u Finset.univ) := by
    have h := fill_eq u hu
    rwa [show (⟨knownCorners u, ⟨u, hu, rfl⟩⟩ : CubeImage X) = a from Subtype.ext huK] at h
  have hfill' : fill a' = QuotientGroup.mk (v Finset.univ) := by
    have h := fill_eq v hv
    rwa [show (⟨knownCorners v, ⟨v, hv, rfl⟩⟩ : CubeImage X) = a' from Subtype.ext hvK] at h
  rw [hfill, hfill']
  let H := (budget d M C : ℝ)
  let Hr := (budget d M Cr : ℝ)
  let T := (budget d M Ct : ℝ)
  let R := (2 * (r : ℝ) + 2) * Hr
  let P := (2 * T) ^ (w.length + 1) * T ^ 2
  have hHr : 1 ≤ Hr := budget_one_le d M Cr hM
  have hH : 1 ≤ H := budget_one_le d M C hM
  have hT : 1 ≤ T := budget_one_le d M Ct hM
  have hR (a : N.G) (ha : B.chainDistance 1 a ≤ R) (x y : N.G) :
      B.chainDistance (a * x) (a * y) ≤ T * B.chainDistance x y := by
    apply htranslate N X d M B hM hB a _ x y
    push_cast
    exact ha
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hsmall : r * Hr ≤ R := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hP : P ≤ H := by
    let U := (d + 2 : ℝ) * T
    have hU : 2 * T ≤ U := by
      dsimp [U]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by linarith)
    have hTU : T ≤ U := (by linarith : T ≤ 2 * T).trans hU
    calc
      P ≤ U^(w.length + 3) := by
        rw [show w.length + 3 = (w.length + 1) + 2 by omega, pow_add]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hU _) (pow_le_pow_left₀ (by linarith) hTU _)
          (by positivity) (by positivity)
      _ ≤ (budget d M Cw : ℝ) := by
        simpa only [Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, one_mul, ChainMetricSpec.budget, T, U, Cw]
          using budget_absorb_power d M Ct 1 (w.length + 3) hM
      _ ≤ H := Nat.cast_le.mpr (budget_mono le_rfl le_rfl (le_max_right ..) hM)
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  have hL' (j : ℕ) : (L.layer j : Set N.Algebra) = X.lieLayer j := (hL j).1
  have hm (f : CubeVertex s → N.G) : f ∈ cubeGroup L ↔ IsGroupCube X f :=
    mem_logCube X L hL' _
  let z := u⁻¹ * v
  have hz : IsGroupCube X z :=
    (hm _).1 ((cubeGroup L).mul_mem ((cubeGroup L).inv_mem ((hm _).2 hu)) ((hm _).2 hv))
  have hb (t : ℝ) (ht : ξ < t) :
      B.quotientDistance (QuotientGroup.mk (u Finset.univ)) (QuotientGroup.mk (v Finset.univ)) ≤ H * t := by
    have ht0 : 0 ≤ t := hξ.trans ht.le
    by_cases ht2 : 2 ≤ t
    · have h := (hdia N d M X B (lowerCentral_eq_bot L) hM hB).2.2
      exact (h _ _).trans ((Nat.cast_le.mpr (budget_mono le_rfl le_rfl (le_max_left ..) hM)).trans
        (le_mul_of_one_le_right (by linarith) (by linarith)))
    have hnear (j : KnownVertex s) : ∃ γ : X.lattice, B.chainDistance (u j.val) (v j.val * γ.val) < t := by
      apply quotientDistance_approx B
      have h := hclose j
      rw [← huK, ← hvK] at h
      exact h.trans_lt ht
    choose γ hγ using hnear
    let aγ (j : KnownVertex s) : N.G := (γ j).val⁻¹
    have haγ (j : KnownVertex s) : B.chainDistance 1 (aγ j) ≤ R := by
      have hgRadius := chainDistance_triangle B 1 (u j.val) (v j.val * (γ j).val)
      have hγRadius := chainDistance_mul_le B (v j.val)⁻¹ (v j.val * (γ j).val)
      rw [inv_mul_cancel_left, chainDistance_inv_radius] at hγRadius
      change B.chainDistance 1 (γ j).val⁻¹ ≤ R
      rw [chainDistance_inv_radius]
      have huj : B.chainDistance 1 (u j.val) ≤ r * Hr := huR j.val
      have hvj : B.chainDistance 1 (v j.val) ≤ r * Hr := hvR j.val
      have htr : t ≤ 2 := (lt_of_not_ge ht2).le
      dsimp [R]
      nlinarith only [hγRadius, hgRadius, huj, hvj, (hγ j).le, htr, hHr]
    have hzR (j : KnownVertex s) : B.chainDistance 1 (z j.val) ≤ R := by
      have h := chainDistance_mul_le B (u j.val)⁻¹ (v j.val)
      rw [chainDistance_inv_radius] at h
      change B.chainDistance 1 ((u j.val)⁻¹ * v j.val) ≤ R
      have huj : B.chainDistance 1 (u j.val) ≤ r * Hr := huR j.val
      have hvj : B.chainDistance 1 (v j.val) ≤ r * Hr := hvR j.val
      dsimp [R]
      nlinarith only [h, huj, hvj, hHr]
    have hzClose (j : KnownVertex s) : B.chainDistance (z j.val) (aγ j) ≤ T * t := by
      have h := hR (u j.val)⁻¹
        ((chainDistance_inv_radius B _).trans_le ((huR j.val).trans hsmall)) (u j.val)
        (v j.val * (γ j).val)
      rw [inv_mul_cancel, ← mul_assoc] at h
      have he := ChainMetric.chainDistance_mul_right B (aγ j) (z j.val) (γ j).val
      have he' : aγ j * (γ j).val = 1 := inv_mul_cancel _
      rw [he', chainDistance_comm B (aγ j)] at he
      rw [← he]
      exact h.trans (mul_le_mul_of_nonneg_left (hγ j).le (by linarith))
    let γtop := evalWord w aγ
    have hγtop : γtop ∈ X.lattice :=
      hΓ N.G X.lattice aγ (fun j => X.lattice.inv_mem (γ j).property)
    have hWord := word_translation_bound B R T (T*t) hT (by positivity) hR
      (fun j => z j.val) aγ hzR haγ hzClose w
    rw [← hw N X z hz] at hWord
    have hProj : (QuotientGroup.mk (s := X.lattice) (u Finset.univ * γtop)) =
        QuotientGroup.mk (u Finset.univ) := QuotientGroup.mk_mul_of_mem _ hγtop
    rw [← hProj]
    refine (quotientDistance_le B _ _).trans ?_
    have hmove := hR (u Finset.univ) ((huR _).trans hsmall) γtop (z Finset.univ)
    have he : u Finset.univ * z Finset.univ = v Finset.univ := by simp [z]
    rw [he, chainDistance_comm B γtop] at hmove
    refine hmove.trans ?_
    calc
      _ ≤ T * ((2 * T)^(w.length + 1) * (T * t)) :=
        mul_le_mul_of_nonneg_left hWord (by linarith)
      _ = P * t := by unfold P; ring
      _ ≤ H * t := mul_le_mul_of_nonneg_right hP ht0
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := hb (ξ + ε / H) (by linarith [div_pos hε (show 0 < H by linarith)])
  convert h using 1
  field_simp
  ring

private theorem budget_power (d M D a b : ℕ) (hM : 1 ≤ M) :
    ((d + 2) * budget d M D) ^ ((d + 2)^a * b) ≤ budget d M (D + a + b + 1) := by
  let base := (d + 2) * M
  let e := (d + 2)^(3*D)
  have hbase : 0 < base := by dsimp [base]; positivity
  have hbd : d+2 ≤ base := Nat.le_mul_of_pos_right _ (by omega)
  have he : 1 ≤ e := Nat.one_le_pow _ _ (by omega)
  have hb : b ≤ (d + 2)^b := by
    have ht (n : ℕ) : n ≤ 2^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ]; linarith [Nat.one_le_two_pow (n := n)]
    exact (ht b).trans (Nat.pow_le_pow_left (by omega) _)
  change ((d+2) * base^e)^((d+2)^a*b) ≤ base^((d+2)^(3*(D+a+b+1)))
  calc
    _ ≤ (base^(e+1))^((d+2)^a*b) := by
      rw [pow_succ' base e]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hbd) _
    _ = base^((e+1)*((d+2)^a*b)) := by exact (pow_mul _ _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right hbase
      have h₂ : 2 ≤ d + 2 := by omega
      calc
        _ ≤ (e * (d+2)) * ((d+2)^a * (d+2)^b) :=
          Nat.mul_le_mul (by nlinarith only [h₂, he, Nat.mul_le_mul_left e h₂]) (Nat.mul_le_mul_left _ hb)
        _ = (d+2)^(3*D+1+a+b) := by simp only [e, pow_add, pow_one]; ac_rfl
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private theorem exp_ordered_single (Y : Fin d → N.Algebra) (i : Fin d) (t : ℝ) :
    orderedExponential Y (Pi.single i t) = N.exp (t • Y i) := by
  unfold orderedExponential
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun i => ?_) i
    · have he : (fun j : Fin d => N.exp ((Pi.single (0 : Fin (d+1)) t : Fin (d+1) → ℝ) j.succ • Y j.succ)) =
          fun _ => (1 : N.G) := by
        funext j
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), zero_smul, exp_zero]
      rw [he, Pi.single_eq_same, List.prod_eq_one, mul_one]
      simp
    · have he : (fun j : Fin d => N.exp ((Pi.single i.succ t : Fin (d+1) → ℝ) j.succ • Y j.succ)) =
          fun j => N.exp ((Pi.single i t : Fin d → ℝ) j • Y j.succ) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [Pi.single_eq_of_ne, hj, Fin.succ_inj.not.mpr hj]
      rw [he, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, zero_smul, exp_zero, one_mul]
      exact ih (fun j => Y j.succ) i

private theorem single_factor_distance (B : AdaptedIntegralBasis X d)
    (i : Fin d) (a b : ℝ) :
    B.chainDistance (N.exp (a • B.basis i)) (N.exp (b • B.basis i)) ≤ |a-b| := by
  refine (chainDistance_le_stepCost B _ _).trans ((min_le_left _ _).trans ?_)
  have hi : N.exp (a • B.basis i) * (N.exp (b • B.basis i))⁻¹ =
      N.exp ((a-b) • B.basis i) := by
    rw [← exp_neg, ← neg_smul, ← HaarSubgroupGeometry.exp_add_smul, sub_eq_add_neg]
  change ‖B.orderedChart (N.exp (a • B.basis i) * (N.exp (b • B.basis i))⁻¹)‖ ≤ |a-b|
  rw [hi, ← exp_ordered_single (fun j => B.basis j) i (a-b)]
  change ‖B.orderedChart (B.orderedChart.symm (Pi.single i (a-b)))‖ ≤ |a-b|
  rw [B.orderedChart.apply_symm_apply]
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => by
    by_cases h : j = i
    · subst j; simp [Real.norm_eq_abs]
    · simp [Pi.single_eq_of_ne h, abs_nonneg]

private theorem ordered_box_lipschitz (k : ℕ) :
    ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (X : FilteredNilmanifold N k) (d M : ℕ)
      (B : AdaptedIntegralBasis X d), 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∀ (x y : Fin d → ℝ) (δ : ℝ), 0 ≤ δ →
        (∀ i, y i ∈ Set.Icc 0 1) → (∀ i, |x i - y i| ≤ δ) →
        B.quotientDistance (QuotientGroup.mk (orderedExponential (fun i => B.basis i) x))
          (QuotientGroup.mk (orderedExponential (fun i => B.basis i) y)) ≤ (budget d M C : ℝ) * δ := by
  obtain ⟨Ct, hTr⟩ := leftTranslation.{u,v} k 0 1
  refine ⟨Ct + 3, ?_⟩
  intro N X d M B hM hB x y δ hδ hy hxy
  let D := (budget d M Ct : ℝ)
  have hD : 1 ≤ D := budget_one_le d M Ct hM
  have hTr' (g : N.G) (hg : B.chainDistance 1 g ≤ 1) (a b : N.G) :
      B.chainDistance (g * a) (g * b) ≤ D * B.chainDistance a b := by
    apply hTr N X d M B hM hB g _ a b
    exact hg.trans (by rw [Nat.cast_one, one_mul]; exact budget_one_le d M 0 hM)
  have hFactor (i : Fin d) : B.chainDistance 1 (N.exp (y i • B.basis i)) ≤ 1 := by
    have h := single_factor_distance B i 0 (y i)
    simp [exp_zero, abs_of_nonneg (hy i).1] at h
    exact h.trans (hy i).2
  have hProd (m : ℕ) (I : Fin m → Fin d) :
      B.chainDistance ((List.ofFn fun j => N.exp (x (I j) • B.basis (I j))).prod)
        ((List.ofFn fun j => N.exp (y (I j) • B.basis (I j))).prod) ≤ (2 * D)^m * δ := by
    induction m with
    | zero => simpa [chainDistance_self] using hδ
    | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      let a := N.exp (x (I 0) • B.basis (I 0))
      let b := N.exp (y (I 0) • B.basis (I 0))
      let p := (List.ofFn fun j : Fin m => N.exp (x (I j.succ) • B.basis (I j.succ))).prod
      let q := (List.ofFn fun j : Fin m => N.exp (y (I j.succ) • B.basis (I j.succ))).prod
      change B.chainDistance (a*p) (b*q) ≤ _
      calc
        _ ≤ B.chainDistance a b + B.chainDistance (b*p) (b*q) := by
          simpa only [ChainMetric.chainDistance_mul_right] using
            chainDistance_triangle B (a*p) (b*p) (b*q)
        _ ≤ δ + D * ((2*D)^m * δ) := add_le_add
          ((single_factor_distance B (I 0) _ _).trans (hxy (I 0)))
          ((hTr' b (hFactor (I 0)) p q).trans (mul_le_mul_of_nonneg_left (ih _) (by linarith)))
        _ ≤ _ := by
          rw [pow_succ' (2*D) m]
          have hDm : 1 ≤ D * (2*D)^m := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by linarith))
          nlinarith only [mul_le_mul_of_nonneg_right hDm hδ]
  refine (quotientDistance_le B _ _).trans ((hProd d id).trans ?_)
  apply mul_le_mul_of_nonneg_right _ hδ
  let U := (d + 2 : ℝ) * D
  have hU : 2*D ≤ U := by
    dsimp [U]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by linarith)
  calc
    _ ≤ U^((d+2)^1*1) :=
      (pow_le_pow_left₀ (by positivity) hU _).trans (pow_le_pow_right₀ (by linarith) (by simp))
    _ ≤ _ := by
      dsimp [U, D]
      exact_mod_cast budget_power d M Ct 1 1 hM

open private quotientDistance_comm quotientDistance_triangle from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem finite_quotient_mesh (k : ℕ) :
    ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (X : FilteredNilmanifold N k) (d M q : ℕ)
      (B : AdaptedIntegralBasis X d), 1 ≤ M → ChartSpec.RationalBasis B.basis M → 0 < q →
      ∃ (node : (Fin d → Fin q) → X.Quotient) (cell : X.Quotient → Fin d → Fin q),
        ∀ x, B.quotientDistance x (node (cell x)) ≤ (budget d M C : ℝ) / q := by
  classical
  obtain ⟨C, hc⟩ := ordered_box_lipschitz.{u,v} k
  refine ⟨C, ?_⟩
  intro N X d M q B hM hB hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let E := orderedExponential (fun i => B.basis i)
  have hrep (x : X.Quotient) : ∃ y : Fin d → ℝ, (∀ i, y i ∈ Set.Ico 0 1) ∧ QuotientGroup.mk (E y) = x := by
    obtain ⟨_, ⟨⟨y, hy, rfl⟩, heq⟩, _⟩ := HaarBox.uniqueRepresentatives B x
    exact ⟨y, fun i => hy i (Set.mem_univ i), heq⟩
  choose rep hrep hrepEq using hrep
  let cell (x : X.Quotient) (i : Fin d) : Fin q :=
    ⟨⌊(q : ℝ) * rep x i⌋₊, (Nat.floor_lt (mul_nonneg hqR.le (hrep x i).1)).mpr
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left (hrep x i).2 hqR)⟩
  let gp (a : Fin d → Fin q) (i : Fin d) := (a i).val / (q : ℝ)
  let node (a : Fin d → Fin q) : X.Quotient := QuotientGroup.mk (E (gp a))
  refine ⟨node, cell, fun x => ?_⟩
  refine (show B.quotientDistance (QuotientGroup.mk (E (rep x))) (node (cell x)) ≤ _ from ?_) |> fun h => by
    rwa [hrepEq] at h
  apply (hc N X d M B hM hB (rep x) (gp (cell x)) (1 / (q : ℝ)) (by positivity) ?_ ?_).trans (by ring_nf; rfl)
  · intro i
    have hi : ((cell x i).val : ℝ) ≤ q := Nat.cast_le.mpr (cell x i).isLt.le
    exact ⟨by positivity, (div_le_one hqR).mpr hi⟩
  · intro i
    have h1 := Nat.floor_le (mul_nonneg hqR.le (hrep x i).1)
    have h2 := Nat.lt_floor_add_one ((q : ℝ) * rep x i)
    have he : gp (cell x) i ≤ rep x i := (div_le_iff₀ hqR).mpr (by
      change (⌊(q : ℝ) * rep x i⌋₊ : ℝ) ≤ rep x i * q
      rwa [mul_comm (rep x i)])
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    apply (le_div_iff₀ hqR).mpr
    have he' : gp (cell x) i * (q : ℝ) = ((cell x i).val : ℝ) :=
      div_mul_cancel₀ _ hqR.ne'
    rw [sub_mul, he']
    change (rep x i) * q - (⌊(q : ℝ) * rep x i⌋₊ : ℝ) ≤ 1
    linarith

private theorem mesh_tensor {W S Y : Type*} [DecidableEq W] [Fintype W] [Fintype S]
    (image : Set (W → Y)) (cell : Y → S) (f : image → ℂ) (ζ : ℝ)
    (hf : ∀ a, ‖f a‖ ≤ 1)
    (hclose : ∀ a b : image, (∀ w, cell (a.val w) = cell (b.val w)) →
      ‖f a - f b‖ ≤ ζ) :
    let T := Fintype.card (W → S)
    ∃ (c : Fin T → ℂ) (φ : Fin T → W → Y → ℂ),
      (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i w x, ‖φ i w x‖ ≤ 1) ∧
      ∀ a : image, ‖f a - ∑ i, c i * ∏ w, φ i w (a.val w)‖ ≤ ζ := by
  classical
  intro T
  let e : (W → S) ≃ Fin T := Fintype.equivFin (W → S)
  let key (a : image) : W → S := fun w => cell (a.val w)
  let coeff (j : W → S) : ℂ := if h : ∃ a, key a = j then f h.choose else 0
  let factor (j : W → S) (w : W) (x : Y) : ℂ :=
    if cell x = j w then 1 else 0
  refine ⟨coeff ∘ e.symm, factor ∘ e.symm, ?_, ?_, ?_⟩
  · intro i
    unfold Function.comp coeff
    split <;> simp [hf]
  · intro i w x
    unfold Function.comp factor
    split <;> simp
  intro a
  let j := key a
  have hex : ∃ b, key b = j := ⟨a, rfl⟩
  have hsum : (∑ i : Fin T, coeff (e.symm i) *
      ∏ w, factor (e.symm i) w (a.val w)) = f hex.choose := by
    rw [Finset.sum_eq_single (e j)]
    · rw [e.symm_apply_apply]
      have h (w : W) : factor j w (a.val w) = 1 := by
        unfold factor
        exact ite_eq_left rfl
      simp only [h, Finset.prod_const_one, mul_one, coeff, dite_eq_left hex]
    · intro i _ hi
      have hi' : e.symm i ≠ j := fun h => hi (by simpa using congrArg e h)
      obtain ⟨w, hw⟩ : ∃ w, cell (a.val w) ≠ e.symm i w := by
        by_contra! h
        exact hi' (funext fun w => (h w).symm)
      have hh : (∏ w, factor (e.symm i) w (a.val w)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ w) (by unfold factor; exact ite_eq_right hw)
      rw [hh, mul_zero]
    · simp
  change ‖f a - (∑ i : Fin T, coeff (e.symm i) * ∏ w, factor (e.symm i) w (a.val w))‖ ≤ ζ
  rw [hsum]
  exact hclose a hex.choose fun w => (congrFun hex.choose_spec w).symm

private theorem mesh_error_budget {A F H M q ζ : ℝ} (hA : 1 ≤ A)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hMA : M ≤ A) (hFA : F ≤ A) (hHA : H ≤ A)
    (hq : 0 < q) (hsize : 2 * A^4 ≤ q) (hζ : 1 ≤ ζ * A) :
    M * (F * (2 * (H / q))) ≤ ζ := by
  have hA0 : 0 < A := by linarith
  calc
    _ ≤ A * (A * (2 * (A / q))) := by
      exact mul_le_mul hMA (mul_le_mul hFA
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHA hq.le) (by norm_num))
        (by positivity) hA0.le) (by positivity) hA0.le
    _ = (2 * A^4) / q / A := by
      field_simp
    _ ≤ 1 / A :=
      div_le_div_of_nonneg_right ((div_le_one hq).mpr hsize) hA0.le
    _ ≤ ζ := (div_le_iff₀ hA0).mpr hζ

/-- A partition by mesh cells yields one bounded product tensor per tuple of cells. -/
theorem tensor : tensorStatement.{u,v} := by
  classical
  intro k s hks
  obtain ⟨Cf, hf⟩ := completion.{u,v} k s hks
  obtain ⟨Cm, hm⟩ := finite_quotient_mesh.{u,v} k
  let D := max Cf Cm
  let m := Fintype.card (KnownVertex s)
  refine ⟨D + 1 + 5*m + 1, ?_⟩
  intro N X d M B F ζ hM hB hF hLip hζ _ hζM
  obtain ⟨fill, hFill, hLipFill⟩ := hf N X d M B hM hB
  let A := budget d M D
  let U := (d + 2) * A
  let q := U ^ 5
  have hA : 1 ≤ A := hM.trans (budget_ge_input d M D hM)
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hq : 0 < q := by dsimp [q, U]; positivity
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨node, cell, hmesh⟩ := hm N X d M q B hM hB hq
  let T := Fintype.card (KnownVertex s → Fin d → Fin q)
  have hT : T ≤ budget d M (D + 1 + 5*m + 1) := by
    change Fintype.card (KnownVertex s → Fin d → Fin q) ≤ _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    change ((U^5)^d)^m ≤ _
    rw [← pow_mul, ← pow_mul]
    have hx : 5*(d*m) ≤ (d+2)^1*(5*m) := by
      rw [pow_one, show 5*(d*m) = d*(5*m) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (Nat.pow_le_pow_right (show 0 < U by dsimp [U]; positivity) hx).trans
      (budget_power d M D 1 (5*m) hM)
  have hAf : (budget d M Cf : ℝ) ≤ A :=
    Nat.cast_le.mpr (budget_mono le_rfl le_rfl (le_max_left ..) hM)
  have hAm : (budget d M Cm : ℝ) ≤ A :=
    Nat.cast_le.mpr (budget_mono le_rfl le_rfl (le_max_right ..) hM)
  have hAM : (M : ℝ) ≤ A := Nat.cast_le.mpr (budget_ge_input d M D hM)
  have hAζ : 1 ≤ ζ * A := by
    have h := (inv_le_iff_one_le_mul₀ hζ).mp (hζM.trans hAM)
    simpa [mul_comm] using h
  have hqA : 2 * (A : ℝ)^4 ≤ q := by
    have hU : 2 * (A : ℝ) ≤ U := by
      dsimp [U]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
    have hpow : (2*(A : ℝ))^5 ≤ (q : ℝ) := by
      dsimp [q]
      push_cast
      exact pow_le_pow_left₀ (by positivity) hU _
    calc
      _ ≤ (2 * (A : ℝ))^5 := by
        have h := le_mul_of_one_le_right (pow_nonneg (show 0 ≤ (A : ℝ) by positivity) 4) hAR
        calc
          _ ≤ 2 * ((A : ℝ)^4 * A) := mul_le_mul_of_nonneg_left h (by norm_num)
          _ ≤ (2 * (A : ℝ))^5 := by
            rw [mul_pow, pow_succ (A : ℝ) 4]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := hpow
  have hclose (a b : CubeImage (s := s) X) (he : ∀ w, cell (a.val w) = cell (b.val w)) :
      ‖F (fill a) - F (fill b)‖ ≤ ζ := by
    have hpair (w : KnownVertex s) :
        B.quotientDistance (a.val w) (b.val w) ≤ 2 * ((budget d M Cm : ℝ) / q) := by
      have h₁ := hmesh (a.val w)
      have h₂ := hmesh (b.val w)
      rw [← he w] at h₂
      calc
        _ ≤ B.quotientDistance (a.val w) (node (cell (a.val w))) +
            B.quotientDistance (node (cell (a.val w))) (b.val w) :=
          quotientDistance_triangle B _ _ _
        _ ≤ _ := by rw [quotientDistance_comm B (node (cell (a.val w)))]; linarith
    have hL := hLipFill a b _ (by positivity) hpair
    refine (hLip (fill a) (fill b)).trans ((mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg M)).trans ?_)
    exact mesh_error_budget hAR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hAM hAf hAm hqR hqA hAζ
  obtain ⟨c, φ, hc, hφ, happrox⟩ := mesh_tensor (f := fun a => F (fill a))
    _ cell _ (fun a => hF (fill a)) hclose
  refine ⟨T, c, φ, hT, hc, hφ, ?_⟩
  intro g hg
  exact (hFill g hg) ▸ happrox ⟨knownCorners g, ⟨g, hg, rfl⟩⟩

end

end LocalUniformity.Corner
