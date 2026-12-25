import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Telescope
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Filtered.Final

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
noncomputable section

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.Telescope.Specs

universe u

namespace JointGeometry.Telescope

private theorem solveDifference {A : ℕ → Type (u + 1)} [∀ n, AddCommGroup (A n)]
    (r : ∀ n, A (n + 1) →+ A n) (N : ℕ)
    (hr : ∀ n, N ≤ n → Function.Surjective (r n))
    (y : ∀ n, A n) (a : A N) :
    ∃ x, difference r x = y ∧ x N = a := by
  classical
  let next (n : ℕ) (hn : N ≤ n) (z : A n) : A (n + 1) :=
    Classical.choose (hr n hn (z - y n))
  let tail (n : ℕ) (hn : N ≤ n) : A n :=
    Nat.leRec (motive := fun n _ => A n) a (fun n h z => next n h z) hn
  let z : ∀ n, A n := fun n => if hn : N ≤ n then tail n hn else 0
  have hz (n : ℕ) (hn : N ≤ n) : z n - r n (z (n + 1)) = y n := by
    have hn' : N ≤ n + 1 := by omega
    change (if h : N ≤ n then tail n h else 0) -
      r n (if h : N ≤ n + 1 then tail (n + 1) h else 0) = _
    rw [dite_eq_left hn, dite_eq_left hn']
    have hs : tail (n + 1) hn' = next n hn (tail n hn) :=
      Nat.leRec_succ a (fun n h v => next n h v) hn
    rw [hs, Classical.choose_spec (hr n hn (tail n hn - y n))]
    abel
  have fill (k : ℕ) (v : ∀ n, A n) :
      ∃ x : ∀ n, A n, (∀ n, k ≤ n → x n = v n) ∧
        ∀ n, n < k → x n - r n (x (n + 1)) = y n := by
    induction k generalizing v with
    | zero => exact ⟨v, fun _ _ => rfl, fun n hn => (Nat.not_lt_zero n hn).elim⟩
    | succ k ih =>
      let w := Function.update v k (y k + r k (v (k + 1)))
      obtain ⟨x, hx, he⟩ := ih w
      refine ⟨x, ?_, ?_⟩
      · intro n hn
        rw [hx n (by omega)]
        exact Function.update_of_ne (by omega) _ _
      · intro n hn
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | hh
        · exact he _ h
        · subst n
          rw [hx k le_rfl, hx (k + 1) (by omega)]
          simp [w]
  obtain ⟨x, hx, he⟩ := fill N z
  refine ⟨x, funext fun n => ?_, ?_⟩
  · change x n - r n (x (n + 1)) = y n
    by_cases hn : N ≤ n
    · rw [hx n hn, hx (n + 1) (by omega)]
      exact hz n hn
    · exact he n (by omega)
  · rw [hx N le_rfl]
    simp [z, tail]

theorem eventualDifference_conditional : Expected.eventualDifference.{u} := by
  intro A inst r
  constructor
  · rintro ⟨N, hN⟩ y
    obtain ⟨x, hx, _⟩ := solveDifference r N hN y 0
    exact ⟨x, hx⟩
  · intro N hN
    constructor
    · intro x y hxy
      have compat (z : (difference r).ker) (n : ℕ) : z.val n = r n (z.val (n + 1)) :=
        sub_eq_zero.mp (congrFun (AddMonoidHom.mem_ker.mp z.property) n)
      apply Subtype.ext
      funext n
      rcases le_total N n with hn | hn
      · induction hn using Nat.leRec with
        | refl => exact hxy
        | @le_succ_of_le k hk ih =>
          apply (hN k hk).1
          rw [← compat x k, ← compat y k]
          exact ih
      · exact Nat.decreasingInduction (motive := fun k _ => x.val k = y.val k)
          (fun k _ ih => by rw [compat x k, compat y k, ih]) hxy hn
    · intro a
      obtain ⟨x, hx, ha⟩ := solveDifference r N (fun n hn => (hN n hn).2) 0 a
      exact ⟨⟨x, AddMonoidHom.mem_ker.mpr hx⟩, ha⟩


open JointGeometry.StableWedges.Specs
open JointGeometry.CWReplacement.Specs

private def precompHom [Preadditive (stableCategory.{u})]
    {X Y Z : stableCategory.{u}} (f : X ⟶ Y) : (Y ⟶ Z) →+ (X ⟶ Z) where
  toFun a := f ≫ a
  map_zero' := by simp
  map_add' _ _ := Preadditive.comp_add ..

private def precompEquiv [Preadditive (stableCategory.{u})]
    {X Y Z : stableCategory.{u}} (e : X ≅ Y) : (Y ⟶ Z) ≃+ (X ⟶ Z) where
  __ := precompHom e.hom
  invFun a := e.inv ≫ a
  left_inv a := by simp [precompHom]
  right_inv a := by simp [precompHom]

private def wedgeEvaluation [Preadditive (stableCategory.{u})]
    (hw : JointGeometry.StableExact.Specs.Expected.wedgeCohomology.{u})
    (A : ℕ → ConvenientSpectrum.{u}) (hA : ∀ n, HasCWStructure (A n).obj)
    (H : ConvenientSpectrum.{u}) (q : ℤ) :
    Cohomology (sequentialWedge A) H q ≃+ (∀ n, Cohomology (A n) H q) := by
  apply AddEquiv.ofBijective (stageEvaluation
    (fun n => stableLocalization.map (sequentialSummand A n)) H q)
  have h := hw (fun n : ULift.{u} ℕ => A n.down) (fun n => hA n.down) H q
  constructor
  · intro x y he
    apply h.1
    funext n
    exact congrFun he n.down
  · intro x
    obtain ⟨a, ha⟩ := h.2 (fun n => x n.down)
    exact ⟨a, funext fun n => congrFun ha (ULift.up n)⟩

private theorem quotientExact {G B C : Type*} [AddCommGroup G] [AddCommGroup B]
    [AddCommGroup C] (d : G →+ G) (δ : G →+ B) (ev : B →+ C)
    (h₁ : Function.Exact d δ) (h₂ : Function.Exact δ ev) :
    ∃ k : (G ⧸ d.range) →+ B, Function.Injective k ∧ Function.Exact k ev := by
  have hker : d.range ≤ δ.ker := by
    rintro x ⟨y, rfl⟩
    exact h₁.apply_apply_eq_zero y
  let k := QuotientAddGroup.lift d.range δ hker
  have hk (x : G) : k (QuotientAddGroup.mk x) = δ x := rfl
  refine ⟨k, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero k).mpr
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hy := (h₁ y).mp hx
    exact (QuotientAddGroup.eq_zero_iff y).mpr hy
  · intro y
    rw [h₂ y]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨QuotientAddGroup.mk x, hk x⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨z, (hk z).symm⟩

private theorem milnorAtSuccessor [Preadditive (stableCategory.{u})]
    (hw : JointGeometry.StableExact.Specs.Expected.wedgeCohomology.{u})
    {A : ℕ → ConvenientSpectrum.{u}} (hA : ∀ n, HasCWStructure (A n).obj)
    {E : ConvenientSpectrum.{u}}
    (t : ∀ n, localized (A n) ⟶ localized (A (n + 1)))
    (i : ∀ n, localized (A n) ⟶ localized E)
    (P : Presentation A t E i) (H : ConvenientSpectrum.{u}) (r : ℤ)
    (s : ∀ (X : ConvenientSpectrum.{u}) (j : ℤ),
      Cohomology X H j ≃+ Cohomology (convenientSuspension X) H (j + 1))
    (hex₁ : Function.Exact (restriction P.map H r)
      (fun x => restriction (convenientBoundary P.map) H (r + 1) (s P.source r x)))
    (hex₂ : Function.Exact
      (fun x => restriction (convenientBoundary P.map) H (r + 1) (s P.source r x))
      (restriction (convenientCofiberInclusion P.map) H (r + 1)))
    (hex₃ : Function.Exact (restriction (convenientCofiberInclusion P.map) H (r + 1))
      (restriction P.map H (r + 1))) :
    ∃ k : ((∀ n, Cohomology (A n) H r) ⧸
        (difference (A := fun n => Cohomology (A n) H r) (stageRestriction t H r)).range)
        →+ Cohomology E H (r + 1),
      Function.Injective k ∧ Function.Exact k (stageEvaluation i H (r + 1)) ∧
      (stageEvaluation i H (r + 1)).range =
        (difference (stageRestriction t H (r + 1))).ker := by
  let a (q : ℤ) : Cohomology P.source H q ≃+ (∀ n, Cohomology (A n) H q) :=
    (precompEquiv P.sourceIso).trans (wedgeEvaluation hw A hA H q)
  let b (q : ℤ) : Cohomology P.target H q ≃+ (∀ n, Cohomology (A n) H q) :=
    (precompEquiv P.targetIso).trans (wedgeEvaluation hw A hA H q)
  let e : Cohomology E H (r + 1) ≃+ Cohomology (convenientMappingCofiber P.map) H (r + 1) :=
    precompEquiv P.coneIso
  let D (q : ℤ) := difference (A := fun n => Cohomology (A n) H q) (stageRestriction t H q)
  let F (q : ℤ) := restriction P.map H q
  let J := restriction (convenientCofiberInclusion P.map) H (r + 1)
  let V := stageEvaluation i H (r + 1)
  let B : Cohomology P.source H r →+
      Cohomology (convenientMappingCofiber P.map) H (r + 1) :=
    (precompHom (stableLocalization.map (convenientBoundary P.map))).comp (s P.source r).toAddMonoidHom
  let δ := e.symm.toAddMonoidHom.comp (B.comp (a r).symm.toAddMonoidHom)
  have hD (q : ℤ) (x : Cohomology P.target H q) : D q (b q x) = a q (F q x) := by
    funext n
    change stableLocalization.map (sequentialSummand A n) ≫ P.targetIso.hom ≫ x -
      t n ≫ stableLocalization.map (sequentialSummand A (n + 1)) ≫ P.targetIso.hom ≫ x =
      stableLocalization.map (sequentialSummand A n) ≫ P.sourceIso.hom ≫
        stableLocalization.map P.map ≫ x
    simpa only [Category.assoc, Preadditive.sub_comp] using
      (congrArg (fun f => f ≫ x) (P.difference_eq n)).symm
  have hV (x : Cohomology E H (r + 1)) : V x = b (r + 1) (J (e x)) := by
    funext n
    change i n ≫ x = stableLocalization.map (sequentialSummand A n) ≫
      P.targetIso.hom ≫ stableLocalization.map (convenientCofiberInclusion P.map) ≫
        P.coneIso.hom ≫ x
    simpa only [Category.assoc] using (congrArg (fun f => f ≫ x) (P.inclusion_eq n)).symm
  have hδ x : δ (a r x) = e.symm (B x) := by simp [δ]
  have h₁ : Function.Exact (D r) δ := by
    intro z
    obtain ⟨x, rfl⟩ := (a r).surjective z
    rw [hδ, ← map_zero e.symm, e.symm.injective.eq_iff]
    change B x = 0 ↔ _
    rw [show B x = restriction (convenientBoundary P.map) H (r + 1) (s P.source r x) from rfl,
      hex₁ x]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨b r y, hD r y⟩
    · rintro ⟨y, hy⟩
      obtain ⟨v, rfl⟩ := (b r).surjective y
      rw [hD] at hy
      exact ⟨v, (a r).injective hy⟩
  have h₂ : Function.Exact δ V := by
    intro x
    rw [hV, ← map_zero (b (r + 1)), (b (r + 1)).injective.eq_iff]
    change restriction (convenientCofiberInclusion P.map) H (r + 1) (e x) = 0 ↔ _
    rw [hex₂ (e x)]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨a r y, by rw [hδ]; exact e.symm_apply_eq.mpr hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := (a r).surjective y
      rw [hδ] at hy
      exact ⟨z, e.symm_apply_eq.mp hy⟩
  obtain ⟨k, hk, hke⟩ := quotientExact (D r) δ V h₁ h₂
  refine ⟨k, hk, hke, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := (b (r + 1)).surjective x
  change (∃ z, V z = b (r + 1) y) ↔ D (r + 1) (b (r + 1) y) = 0
  rw [hD, ← map_zero (a (r + 1)), (a (r + 1)).injective.eq_iff]
  change _ ↔ restriction P.map H (r + 1) y = 0
  rw [hex₃ y]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨e z, (b (r + 1)).injective ((hV z).symm.trans hz)⟩
  · rintro ⟨z, hz⟩
    exact ⟨e.symm z, by rw [hV, e.apply_symm_apply]; exact congrArg (b (r + 1)) hz⟩

open StableExact (firstCohomologyExact_of_cwOmegaMaps
  cofiberTermExact_of_strictRepresentatives suspensionTermExact_of_strictRepresentatives
  cofiberOmegaMaps suspensionOmegaMaps)
open StableExact.Biproducts (constantConvenientMap localizationMap_constant)
open StableModels (stableShiftEquivalence)
open private cohomologySuspensionAddEquiv cohomologySuspensionAddEquiv_natural
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

private theorem representedConeExact [Preadditive (stableCategory.{u})]
    [stableShiftEquivalence.{u}.functor.Additive]
    {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y)
    (hX : HasCWStructure X.obj) (hY : HasCWStructure Y.obj)
    (H : ConvenientSpectrum.{u}) (q : ℤ) :
    let δ := fun a => restriction (convenientBoundary f) H (q + 1)
      (cohomologySuspensionAddEquiv X H q a)
    Function.Exact (restriction (convenientCofiberInclusion f) H q) (restriction f H q) ∧
      Function.Exact (restriction f H q) δ ∧
      Function.Exact δ (restriction (convenientCofiberInclusion f) H (q + 1)) := by
  obtain ⟨Q, η, hQ⟩ := CWReplacement.telescopeSpectrification.{u}
  have hΩ (T : ConvenientSpectrum.{u}) : IsOmegaSpectrum (Q.obj T).obj ∧
      convenientStableEquivalence (η.app T) :=
    (hQ T).choose_spec.2.2.2
  let T := convenientShift (q + 1) H
  have hc := cofiberOmegaMaps f (Q.obj T) hX hY (hΩ T).1
  have hn (a : convenientMappingCofiber f ⟶ Q.obj T)
      (ha : stableLocalization.map a = 0) :
      Nonempty (JointGeometry.StableModels.Specs.SpectrumHomotopy a.hom
        (constantConvenientMap (convenientMappingCofiber f) (Q.obj T)).hom) := by
    apply (hc.2 a (constantConvenientMap _ _)).mp
    rw [localizationMap_constant, ha]
  let s (Z : ConvenientSpectrum.{u}) := cohomologySuspensionAddEquiv Z H q
  have hs := suspensionTermExact_of_strictRepresentatives f
    (suspensionOmegaMaps X (Q.obj T) hX (hΩ T).1).1 hn (η.app T) (hΩ T).2
  have he := cofiberTermExact_of_strictRepresentatives StableModels.cwOmegaMaps
    f hY (hΩ T).1 hc.1 (η.app T) (hΩ T).2
  change Function.Exact (restriction (convenientSuspendedMap f) H (q + 1))
    (restriction (convenientBoundary f) H (q + 1)) at hs
  change Function.Exact (restriction (convenientBoundary f) H (q + 1))
    (restriction (convenientCofiberInclusion f) H (q + 1)) at he
  refine ⟨firstCohomologyExact_of_cwOmegaMaps StableModels.cwOmegaMaps f hX hY
    (hΩ (convenientShift q H)).1 (η.app _) (hΩ _).2, ?_, ?_⟩
  · intro a
    change restriction (convenientBoundary f) H (q + 1) (s X a) = 0 ↔ _
    rw [hs (s X a)]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨(s Y).symm b, (s X).injective ?_⟩
      change cohomologySuspensionAddEquiv X H q (restriction f H q ((s Y).symm b)) = s X a
      rw [cohomologySuspensionAddEquiv_natural]
      change restriction (convenientSuspendedMap f) H (q + 1) (s Y ((s Y).symm b)) = s X a
      rw [AddEquiv.apply_symm_apply]
      exact hb
    · rintro ⟨b, rfl⟩
      exact ⟨s Y b, (cohomologySuspensionAddEquiv_natural f H q b).symm⟩
  · intro a
    rw [he a]
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨x, rfl⟩ := (s X).surjective b
      exact ⟨x, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨s X b, rfl⟩

theorem milnorExact_conditional
    (hw : JointGeometry.StableExact.Specs.Expected.wedgeCohomology.{u})
    : Expected.milnorExact.{u} := by
  obtain ⟨p, hShift⟩ := StableExact.Additivity.stableShiftAdditive.{u}
  let := p
  let : stableShiftEquivalence.{u}.functor.Additive := hShift
  refine ⟨p, ?_⟩
  intro A hA E t i P H q
  have h := representedConeExact P.map P.sourceCW P.targetCW H (q - 1)
  have h' := representedConeExact P.map P.sourceCW P.targetCW H (q - 1 + 1)
  have hm := milnorAtSuccessor hw hA t i P H (q - 1)
    (fun X j => cohomologySuspensionAddEquiv X H j) h.2.1 h.2.2 h'.1
  have hq : q - 1 + 1 = q := by omega
  rw [hq] at hm
  exact hm

theorem stableValue_conditional
    (hw : JointGeometry.StableExact.Specs.Expected.wedgeCohomology.{u})
    : Expected.stableValue.{u} := by
  obtain ⟨p, hp⟩ := milnorExact_conditional hw
  let := p
  refine ⟨p, ?_⟩
  intro A hA E t i P H q N hq hprev
  obtain ⟨k, _, hExact, hRange⟩ := hp hA t i P H q
  let V := stageEvaluation i H q
  let D := difference (A := fun n => Cohomology (A n) H q) (stageRestriction t H q)
  have hPrevious := (eventualDifference_conditional (A := fun n => Cohomology (A n) H (q - 1)) (stageRestriction t H (q - 1))).1
    ⟨N, fun n hn => (hprev n hn).2⟩
  have hV : Function.Injective V := by
    apply (injective_iff_map_eq_zero V).mpr
    intro x hx
    obtain ⟨c, hc⟩ := (hExact x).mp hx
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    have hzero : (QuotientAddGroup.mk z :
        (∀ n, Cohomology (A n) H (q - 1)) ⧸
          (difference (stageRestriction t H (q - 1))).range) = 0 :=
      (QuotientAddGroup.eq_zero_iff z).mpr (hPrevious z)
    rw [hzero, map_zero] at hc
    exact hc.symm
  let f : Cohomology E H q → D.ker := fun x =>
    ⟨V x, hRange ▸ (show V x ∈ V.range from ⟨x, rfl⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact hV (congrArg Subtype.val h)
    · intro z
      have hz : z.val ∈ V.range := hRange.symm ▸ z.property
      obtain ⟨x, hx⟩ := hz
      exact ⟨x, Subtype.ext hx⟩
  exact ((eventualDifference_conditional (A := fun n => Cohomology (A n) H q) (stageRestriction t H q)).2 N hq).comp hf


/-- The spectrum free in level `n` is the `n`-fold backward shift of
the suspension spectrum. -/
theorem freeAt_eq_shiftedSuspension (X : BasedSpace.{u}) (hX : IsCGWH X) (n : ℕ) :
    (freeAt X hX n).obj = backwardShift^[n] (suspensionSpectrum X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change backwardShift (freeAt X hX n).obj = _
    rw [ih, Function.iterate_succ_apply']

/-- The canonical stable-stage evaluation commutes with maps of shifted coefficients. -/
theorem stageEvaluation_natural [Preadditive (stableCategory.{u})]
    {A : ℕ → ConvenientSpectrum.{u}} {E H K : ConvenientSpectrum.{u}}
    (i : ∀ n, localized (A n) ⟶ localized E) (q : ℤ)
    (g : localized (convenientShift q H) ⟶ localized (convenientShift q K))
    (a : Cohomology E H q) (n : ℕ) :
    stageEvaluation i K q (a ≫ g) n = stageEvaluation i H q a n ≫ g := by
  change i n ≫ (a ≫ g) = (i n ≫ a) ≫ g
  exact (Category.assoc (i n) a g).symm

private def BasedInvertible {X Y : BasedSpace.{u}} (f : BasedMap X Y) : Prop :=
  ∃ g : BasedMap Y X, (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y

private theorem basedInvertible_id (X : BasedSpace.{u}) : BasedInvertible (BasedMap.id X) :=
  ⟨BasedMap.id X, fun _ => rfl, fun _ => rfl⟩

private theorem BasedInvertible.comp {X Y Z : BasedSpace.{u}}
    {f : BasedMap X Y} {g : BasedMap Y Z} (hg : BasedInvertible g) (hf : BasedInvertible f) :
    BasedInvertible (g.comp f) := by
  obtain ⟨f', hf₁, hf₂⟩ := hf
  obtain ⟨g', hg₁, hg₂⟩ := hg
  refine ⟨f'.comp g', ?_, ?_⟩
  · intro x
    change f' (g' (g (f x))) = x
    rw [hg₁, hf₁]
  · intro z
    change g (f (f' (g' z))) = z
    rw [hf₂, hg₂]

private theorem BasedInvertible.susp {X Y : BasedSpace.{u}}
    {f : BasedMap X Y} (hf : BasedInvertible f) : BasedInvertible (suspMap f) := by
  obtain ⟨g, h₁, h₂⟩ := hf
  refine ⟨suspMap g, ?_, ?_⟩
  · refine fun x => Quot.inductionOn x ?_
    rintro ⟨t, x⟩
    exact congrArg (suspMk X t) (h₁ x)
  · refine fun y => Quot.inductionOn y ?_
    rintro ⟨t, y⟩
    exact congrArg (suspMk Y t) (h₂ y)

private theorem freeAt_structure_invertible (n : ℕ) {X : BasedSpace.{u}}
    (hX : IsCGWH X) (m : ℕ) (hm : n ≤ m) :
    BasedInvertible ((freeAt X hX n).obj.structureMap m) := by
  induction n generalizing m with
  | zero => exact basedInvertible_id _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact ih m (by omega)

private theorem freeExtension_level_invertible (n : ℕ) (E : ConvenientSpectrum.{u})
    {X : BasedSpace.{u}} (hX : IsCGWH X) (a : BasedMap X (E.obj.stage n))
    (ha : BasedInvertible a)
    (hE : ∀ k, n ≤ k → BasedInvertible (E.obj.structureMap k))
    (m : ℕ) (hm : n ≤ m) : BasedInvertible ((freeExtension n E hX a).hom.level m) := by
  induction n generalizing E m with
  | zero =>
    induction m with
    | zero => exact ha
    | succ m ih => exact (hE m (Nat.zero_le m)).comp (ih (Nat.zero_le m)).susp
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      exact ih ⟨forwardShift E.obj, fun k => E.property (k + 1)⟩ a ha
        (fun k hk => hE (k + 1) (by omega)) m (by omega)

private theorem BasedInvertible.piMap_bijective {X Y : BasedSpace.{u}}
    {f : BasedMap X Y} (hf : BasedInvertible f) (k : ℕ) :
    Function.Bijective (piMap f k) := by
  obtain ⟨g, h₁, h₂⟩ := hf
  have hl : Function.LeftInverse (piMap g k) (piMap f k) := by
    rintro ⟨a⟩
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun x => h₁ (a x)
  have hr : Function.RightInverse (piMap g k) (piMap f k) := by
    rintro ⟨a⟩
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun x => h₂ (a x)
  exact ⟨hl.injective, hr.surjective⟩

private theorem stableEquivalence_of_eventual_level_inverse {E F : Spectrum.{u}}
    (f : E ⟶ F) (N : ℕ) (h : ∀ n, N ≤ n → BasedInvertible (f.level n)) :
    stableEquivalence f := by
  intro j
  let S : ℕ ⥤ ℕ := (show Monotone (fun n : ℕ => N + n) from fun _ _ h =>
    Nat.add_le_add_left h N).functor
  let : S.Final := Functor.final_of_exists_of_isFiltered S
    (fun n => ⟨n, ⟨homOfLE (Nat.le_add_left n N)⟩⟩)
    (fun {n k} a b => ⟨k, 𝟙 k, Subsingleton.elim _ _⟩)
  let α := stablePiNatTrans f j
  let β := Functor.whiskerLeft S α
  have (k : ℕ) : IsIso (β.app k) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (h (tailStart j + (N + k)) (by omega)).piMap_bijective _
  let : IsIso β := NatIso.isIso_of_isIso_app _
  have hcomm :
      colimMap β ≫ (Functor.Final.colimitIso S (stablePiDiagram F j)).hom =
        (Functor.Final.colimitIso S (stablePiDiagram E j)).hom ≫ colimMap α := by
    apply colimit.hom_ext
    intro k
    change colimit.ι _ k ≫ colimMap β ≫ _ = colimit.ι _ k ≫ _ ≫ colimMap α
    simp only [ι_colimMap_assoc, Functor.Final.ι_colimitIso_hom,
      Functor.Final.ι_colimitIso_hom_assoc, ι_colimMap]
    rfl
  let U := Functor.Final.colimitIso S (stablePiDiagram E j)
  change IsIso (colimMap α)
  have he : colimMap α =
      U.inv ≫ colimMap β ≫ (Functor.Final.colimitIso S (stablePiDiagram F j)).hom := by
    rw [hcomm]
    simp [U]
  rw [he]
  have : IsIso (colimMap β) := Functor.map_isIso colim β
  infer_instance

private theorem basedInvertible_cast_id {X Y : BasedSpace.{u}} (h : X = Y) :
    BasedInvertible (cast (congrArg (BasedMap X) h) (BasedMap.id X)) := by
  subst Y
  exact basedInvertible_id _

private theorem tailInclusion_invertible (E : ConvenientSpectrum.{u}) (n m : ℕ)
    (hm : n + 1 ≤ m) : BasedInvertible ((tailInclusion E n).hom.level m) := by
  apply freeExtension_level_invertible
  · exact basedInvertible_cast_id (freeAt_stage_succ _ _ _).symm
  · intro k hk
    exact freeAt_structure_invertible n _ k (by omega)
  · exact hm

theorem tailStable_conditional : Expected.tailStable.{u} := by
  intro E n
  exact stableEquivalence_of_eventual_level_inverse _ (n + 1) (tailInclusion_invertible E n)

open JointGeometry.StableModels.Specs (suspensionSpectrumExtension)

private def convenientForward (E : ConvenientSpectrum.{u}) : ConvenientSpectrum.{u} :=
  ⟨forwardShift E.obj, fun k => E.property (k + 1)⟩

private def convenientForwardMap {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    convenientForward E ⟶ convenientForward F :=
  ⟨⟨fun k => f.hom.level (k + 1), fun k => f.hom.commute (k + 1)⟩⟩

private theorem freeExtension_natural (n : ℕ) {E F : ConvenientSpectrum.{u}}
    (f : E ⟶ F) {X : BasedSpace.{u}} (hX : IsCGWH X) (a : BasedMap X (E.obj.stage n)) :
    freeExtension n E hX a ≫ f =
      freeExtension n F hX ((f.hom.level n).comp a) := by
  apply ObjectProperty.hom_ext
  apply SpectrumMap.ext
  intro k x
  induction n generalizing E F k with
  | zero =>
    induction k with
    | zero => rfl
    | succ k ih =>
      induction x using Quot.ind with
      | mk z =>
        obtain ⟨t, x⟩ := z
        change f.hom.level (k + 1)
            (E.obj.structureMap k (suspMk _ t ((suspensionSpectrumExtension a).level k x))) =
          F.obj.structureMap k (suspMk _ t
            ((suspensionSpectrumExtension ((f.hom.level 0).comp a)).level k x))
        rw [f.hom.commute]
        exact congrArg (fun z => F.obj.structureMap k (suspMk _ t z)) (ih x)
  | succ n ih =>
    cases k with
    | zero => exact (f.hom.level 0).point_eq
    | succ k => exact ih (convenientForwardMap f) a k x

private theorem freeExtension_start (n : ℕ) {E : ConvenientSpectrum.{u}} {X : BasedSpace.{u}}
    (hX : IsCGWH X) (a : BasedMap X (E.obj.stage n)) :
    (freeExtension n E hX a).hom.level n =
      cast (congrArg (fun Z => BasedMap Z (E.obj.stage n)) (freeAt_stage X hX n).symm) a := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih => exact ih (E := convenientForward E) a

private theorem freeExtension_start_succ (n : ℕ)
    {E : ConvenientSpectrum.{u}} {X : BasedSpace.{u}}
    (hX : IsCGWH X) (a : BasedMap X (E.obj.stage n)) :
    (freeExtension n E hX a).hom.level (n + 1) =
      cast (congrArg (fun Z => BasedMap Z (E.obj.stage (n + 1)))
          (freeAt_stage_succ X hX n).symm)
        ((E.obj.structureMap n).comp (suspMap a)) := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih => exact ih (E := convenientForward E) a

private theorem cast_comp_cast_id {X Y Z : BasedSpace.{u}} (h : X = Y) (a : BasedMap X Z) :
    (cast (congrArg (fun V => BasedMap V Z) h) a).comp
      (cast (congrArg (BasedMap X) h) (BasedMap.id X)) = a := by
  subst Y
  apply BasedMap.ext
  intro x
  rfl

private theorem cast_id_comp_cast {X Y Z : BasedSpace.{u}} (h : X = Y) (a : BasedMap Z X) :
    (cast (congrArg (fun V => BasedMap V X) h) (BasedMap.id X)).comp
      (cast (congrArg (BasedMap Z) h) a) = a := by
  subst Y
  apply BasedMap.ext
  intro x
  rfl

private theorem structureMap_comp_suspMap_id {X : BasedSpace.{u}} {Y : BasedSpace.{u}}
    (f : BasedMap (suspension X) Y) : f.comp (suspMap (BasedMap.id X)) = f := by
  apply BasedMap.ext
  intro x
  exact Quot.inductionOn x (fun _ => rfl)

private theorem tail_square (E : ConvenientSpectrum.{u}) (n : ℕ) :
    tailInclusion E n ≫ approximationMap E n =
      tailTransition E n ≫ approximationMap E (n + 1) := by
  unfold tailInclusion tailTransition
  erw [freeExtension_natural, freeExtension_natural]
  congr 1
  unfold approximationMap
  erw [freeExtension_start_succ, freeExtension_start, structureMap_comp_suspMap_id]
  erw [cast_comp_cast_id, cast_id_comp_cast]
  all_goals first | exact (freeAt_stage _ _ _).symm | exact (freeAt_stage_succ _ _ _).symm

/-- The strict stage comparisons are a cocone after inverting the tail inclusions. -/
theorem approximation_compatible (E : ConvenientSpectrum.{u}) (n : ℕ)
    (h : ∀ k, convenientStableEquivalence (tailInclusion E k)) :
    step E n h ≫ stableLocalization.map (approximationMap E (n + 1)) =
      stableLocalization.map (approximationMap E n) := by
  let : IsIso (stableLocalization.map (tailInclusion E n)) :=
    convenientStableEquivalence.Q_inverts _ (h n)
  have hs := congrArg (fun f => stableLocalization.map f) (tail_square E n)
  simp only [Functor.map_comp] at hs
  unfold step
  rw [Category.assoc, ← hs]
  exact IsIso.inv_hom_id_assoc _ _


private def localizedPiComparison (j : ℤ) :
    stableLocalization ⋙ localizedPi j ≅ convenientStages.ι ⋙ stablePiFunctor j :=
  Localization.fac (convenientStages.ι ⋙ stablePiFunctor j)
    (W := convenientStableEquivalence) (fun _ _ _ h => h j) convenientStableEquivalence.Q

private theorem basedInvertible_domain_cast_id {X Y : BasedSpace.{u}} (h : X = Y) :
    BasedInvertible (cast (congrArg (fun V => BasedMap V X) h) (BasedMap.id X)) := by
  subst Y
  exact basedInvertible_id _

private theorem approximationMap_start_invertible (E : ConvenientSpectrum.{u}) (n : ℕ) :
    BasedInvertible ((approximationMap E n).hom.level n) := by
  unfold approximationMap
  erw [freeExtension_start]
  exact basedInvertible_domain_cast_id (freeAt_stage _ _ _).symm

/-- Every stable homotopy class is already in the image of some free stage. -/
theorem approximation_pi_surjective (E : ConvenientSpectrum.{u}) (j : ℤ)
    (z : (localizedPi j).obj (localized E)) :
    ∃ n, ∃ x : (localizedPi j).obj (localized (approximation E n)),
      (localizedPi j).map (stableLocalization.map (approximationMap E n)) x = z := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u} _
  let e := localizedPiComparison j
  obtain ⟨k, a, ha⟩ := Concrete.colimit_exists_rep (stablePiDiagram E.obj j) (e.hom.app E z)
  let m := tailStart j + k
  let f := approximationMap E m
  have hpi : Function.Bijective
      ((stablePiNatTrans f.hom j).app k) :=
    (approximationMap_start_invertible E m).piMap_bijective (excessDegree j + k)
  obtain ⟨b, hb⟩ := hpi.2 a
  let x := colimit.ι (stablePiDiagram (approximation E m).obj j) k b
  refine ⟨m, e.inv.app (approximation E m) x, ?_⟩
  have he : e.inv.app (approximation E m) ≫ (localizedPi j).map (stableLocalization.map f) =
      stablePiMap f.hom j ≫ e.inv.app E := (e.inv.naturality f).symm
  have hstable : stablePiMap f.hom j x = e.hom.app E z := by
    have hm := ConcreteCategory.congr_hom (ι_colimMap (stablePiNatTrans f.hom j) k) b
    exact hm.trans ((congrArg (colimit.ι (stablePiDiagram E.obj j) k) hb).trans ha)
  change ((e.inv.app (approximation E m) ≫ (localizedPi j).map (stableLocalization.map f)) x) = z
  erw [he]
  change e.inv.app E (stablePiMap f.hom j x) = z
  rw [hstable]
  exact ConcreteCategory.congr_hom (e.app E).hom_inv_id z


private theorem piMap_rep {E F : Spectrum.{u}} (f : E ⟶ F) (j : ℤ) (k : ℕ)
    (a : (stablePiDiagram E j).obj k) :
    stablePiMap f j (colimit.ι (stablePiDiagram E j) k a) =
      colimit.ι (stablePiDiagram F j) k ((stablePiNatTrans f j).app k a) :=
  ConcreteCategory.congr_hom (ι_colimMap (stablePiNatTrans f j) k) a

private theorem step_fac (E : ConvenientSpectrum.{u}) (n : ℕ)
    (h : ∀ k, convenientStableEquivalence (tailInclusion E k)) :
    stableLocalization.map (tailInclusion E n) ≫ step E n h =
      stableLocalization.map (tailTransition E n) := by
  let : IsIso (stableLocalization.map (tailInclusion E n)) :=
    convenientStableEquivalence.Q_inverts _ (h n)
  unfold step
  exact IsIso.hom_inv_id_assoc _ _

private theorem approximation_rep_vanishes
    (E : ConvenientSpectrum.{u}) (j : ℤ) {B : AddCommGrpCat.{u}}
    (L : ∀ n, stablePi (approximation E n).obj j ⟶ B)
    (hL : ∀ n, stablePiMap (tailInclusion E n).hom j ≫ L n =
      stablePiMap (tailTransition E n).hom j ≫ L (n + 1))
    (k : ℕ) (n : ℕ) (hn : n ≤ tailStart j + k)
    (a : (stablePiDiagram (approximation E n).obj j).obj k)
    (ha : (stablePiNatTrans (approximationMap E n).hom j).app k a = 0) :
    L n (colimit.ι (stablePiDiagram (approximation E n).obj j) k a) = 0 := by
  refine Nat.decreasingInduction (motive := fun n _ =>
    ∀ a : (stablePiDiagram (approximation E n).obj j).obj k,
      (stablePiNatTrans (approximationMap E n).hom j).app k a = 0 →
      L n (colimit.ι (stablePiDiagram (approximation E n).obj j) k a) = 0)
    (fun n hn ih a ha => ?_) ?_ hn a ha
  · let F := tailInclusion E n
    let G := tailTransition E n
    have hF : Function.Bijective ((stablePiNatTrans F.hom j).app k) :=
      (tailInclusion_invertible E n _ hn).piMap_bijective _
    obtain ⟨b, hb⟩ := hF.2 a
    have hs (c : (stablePiDiagram (tailApproximation E n).obj j).obj k) :
        (stablePiNatTrans (approximationMap E n).hom j).app k
            ((stablePiNatTrans F.hom j).app k c) =
          (stablePiNatTrans (approximationMap E (n + 1)).hom j).app k
            ((stablePiNatTrans G.hom j).app k c) := by
      obtain ⟨c⟩ := c
      apply congrArg Quotient.mk'
      apply GenLoop.ext
      intro x
      exact congrArg (fun f : tailApproximation E n ⟶ E =>
        f.hom.level (tailStart j + k) (c x)) (tail_square E n)
    rw [← hb, ← piMap_rep]
    have hz := ConcreteCategory.congr_hom (hL n)
      (colimit.ι (stablePiDiagram (tailApproximation E n).obj j) k b)
    change L n (stablePiMap F.hom j _) = L (n + 1) (stablePiMap G.hom j _) at hz
    rw [hz, piMap_rep]
    apply ih
    rw [← hs, hb]
    exact ha
  · intro a ha
    have hh : Function.Injective
        ((stablePiNatTrans (approximationMap E (tailStart j + k)).hom j).app k) :=
      (approximationMap_start_invertible E (tailStart j + k)).piMap_bijective
        (excessDegree j + k) |>.1
    have hz := hh (ha.trans (map_zero _).symm)
    rw [hz, map_zero]
    exact map_zero (L (tailStart j + k)).hom

set_option backward.isDefEq.respectTransparency false in
theorem stabilization_conditional : Expected.stabilization.{u} := by
  let h : ∀ (E : ConvenientSpectrum.{u}) n, convenientStableEquivalence (tailInclusion E n) :=
    tailStable_conditional
  refine ⟨h, fun E => ⟨fun n => approximation_compatible E n (h E), ?_⟩⟩
  intro j
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u} _
  let K := localizedPi j
  let D := Functor.ofSequence (fun n => K.map (step E n (h E)))
  let c : Cocone D :=
    ⟨K.obj (localized E), NatTrans.ofSequence
      (fun n => K.map (stableLocalization.map (approximationMap E n))) (fun n => by
        erw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map, Category.comp_id,
          ← K.map_comp, approximation_compatible])⟩
  let μ := colimit.desc D c
  have hμ (n : ℕ) :
      colimit.ι D n ≫ μ = K.map (stableLocalization.map (approximationMap E n)) :=
    colimit.ι_desc c n
  have hsurj : Function.Surjective μ := by
    intro z
    obtain ⟨n, a, ha⟩ := approximation_pi_surjective E j z
    exact ⟨colimit.ι D n a, (ConcreteCategory.congr_hom (hμ n) a).trans ha⟩
  let e := localizedPiComparison j
  let L (n : ℕ) := e.inv.app (approximation E n) ≫ colimit.ι D n
  have hTransport {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y) :
      stablePiMap f.hom j ≫ e.inv.app Y =
        e.inv.app X ≫ K.map (stableLocalization.map f) :=
    e.inv.naturality f
  have hL (n : ℕ) : stablePiMap (tailInclusion E n).hom j ≫ L n =
      stablePiMap (tailTransition E n).hom j ≫ L (n + 1) := by
    have hw : K.map (step E n (h E)) ≫ colimit.ι D (n + 1) = colimit.ι D n := by
      have hw := colimit.w D (homOfLE (Nat.le_succ n))
      rwa [Functor.ofSequence_map_homOfLE_succ] at hw
    unfold L
    erw [← Category.assoc, hTransport, ← Category.assoc, hTransport]
    simp only [Category.assoc]
    erw [← hw, ← K.map_comp_assoc, step_fac]
  have hinj : Function.Injective μ := by
    apply (injective_iff_map_eq_zero μ.hom).mpr
    intro z hz
    obtain ⟨n, x, rfl⟩ := Concrete.colimit_exists_rep D z
    let y := e.hom.app (approximation E n) x
    have hy : e.inv.app (approximation E n) y = x :=
      ConcreteCategory.congr_hom (e.app (approximation E n)).hom_inv_id x
    have hzero : stablePiMap (approximationMap E n).hom j y = 0 := by
      have hm := ConcreteCategory.congr_hom (hμ n) x
      have hm' := ConcreteCategory.congr_hom (hTransport (approximationMap E n)) y
      change e.inv.app E (stablePiMap (approximationMap E n).hom j y) =
        K.map (stableLocalization.map (approximationMap E n)) (e.inv.app (approximation E n) y) at hm'
      change μ (colimit.ι D n x) =
        K.map (stableLocalization.map (approximationMap E n)) x at hm
      have heq := (hm'.trans (congrArg
        (fun z => K.map (stableLocalization.map (approximationMap E n)) z) hy)).trans
          (hm.symm.trans hz)
      exact (ConcreteCategory.bijective_of_isIso (e.inv.app E)).1
        (heq.trans (map_zero (e.inv.app E).hom).symm)
    let A := stablePiDiagram (approximation E n).obj j
    let B := stablePiDiagram E.obj j
    let η := stablePiNatTrans (approximationMap E n).hom j
    obtain ⟨k, a, hrep⟩ := Concrete.colimit_exists_rep A y
    have hrepZero : colimit.ι B k (η.app k a) = colimit.ι B k 0 := by
      rw [map_zero, ← piMap_rep, hrep]
      exact hzero
    obtain ⟨m, f, _, hm⟩ := Concrete.colimit_exists_of_rep_eq B (η.app k a) 0 hrepZero
    rw [map_zero] at hm
    let M := max m n
    let g : m ⟶ M := homOfLE (le_max_left _ _)
    let b := A.map (f ≫ g) a
    have hzero' : η.app M b = 0 := by
      have hn := ConcreteCategory.congr_hom (η.naturality (f ≫ g)) a
      change η.app M b = B.map (f ≫ g) (η.app k a) at hn
      rw [hn, Functor.map_comp, ConcreteCategory.comp_apply, hm, map_zero]
    have hrep' : colimit.ι A M b = y :=
      (ConcreteCategory.congr_hom (colimit.w A (f ≫ g)) a).trans hrep
    have hres := approximation_rep_vanishes E j L hL M n
      (by dsimp [M]; omega) b hzero'
    change L n (colimit.ι A M b) = 0 at hres
    rw [hrep'] at hres
    change colimit.ι D n (e.inv.app (approximation E n) y) = 0 at hres
    rwa [hy] at hres
  have : IsIso μ := (ConcreteCategory.isIso_iff_bijective μ).mpr ⟨hinj, hsurj⟩
  exact ⟨colimit.cocone D, asIso μ, ⟨colimit.isColimit D⟩, hμ⟩


section DirectSum

open scoped DirectSum

variable {A : ℕ → Type u} [∀ n, AddCommGroup (A n)]
variable (f : ∀ n, A n →+ A (n + 1))

/-- The covariant shift on the direct sum of the stages. -/
def directSumShift : (⨁ n, A n) →+ (⨁ n, A n) :=
  DirectSum.toAddMonoid fun n => (DirectSum.of A (n + 1)).comp (f n)

private theorem directSumShift_zero (x : ⨁ n, A n) : directSumShift f x 0 = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n a =>
    rw [directSumShift, DirectSum.toAddMonoid_of]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  | add x y hx hy => simp [hx, hy]

private theorem directSumShift_succ (x : ⨁ n, A n) (n : ℕ) :
    directSumShift f x (n + 1) = f n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k a =>
    rw [directSumShift, DirectSum.toAddMonoid_of]
    change DirectSum.of A (k + 1) (f k a) (n + 1) = f n (DirectSum.of A k a n)
    by_cases h : n = k
    · subst k
      simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (fun he => h (Nat.succ.inj he)),
        DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | add x y hx hy => simp [hx, hy]

/-- The direct sum has zero kernel for the telescope difference. -/
theorem directSumDifference_injective :
    Function.Injective (AddMonoidHom.id (⨁ n, A n) - directSumShift f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h (n : ℕ) : x n - directSumShift f x n = 0 :=
    congrArg (fun z : ⨁ n, A n => z n) hx
  ext n
  change x n = 0
  induction n with
  | zero =>
    have h₀ := h 0
    rwa [directSumShift_zero, sub_zero] at h₀
  | succ n ih =>
    have hs := h (n + 1)
    rwa [directSumShift_succ, ih, map_zero, sub_zero] at hs

private def directSumDiagram : ℕ ⥤ AddCommGrpCat.{u} :=
  Functor.ofSequence (X := fun n => AddCommGrpCat.of (A n)) (fun n => AddCommGrpCat.ofHom (f n))

/-- The structure map from the direct sum to the sequential colimit. -/
def directSumToColimit : (⨁ n, A n) →+ ↥(colimit (directSumDiagram f)) :=
  DirectSum.toAddMonoid fun n => (colimit.ι (directSumDiagram f) n).hom

set_option backward.isDefEq.respectTransparency false in
/-- The relations imposed by the direct sum difference present the colimit. -/
theorem directSumDifference_exact :
    Function.Exact (AddMonoidHom.id (⨁ n, A n) - directSumShift f) (directSumToColimit f) := by
  let D := directSumDiagram f
  let d := AddMonoidHom.id (⨁ n, A n) - directSumShift f
  let L := directSumToColimit f
  let Q := AddCommGrpCat.of ((⨁ n, A n) ⧸ d.range)
  let q := QuotientAddGroup.mk' d.range
  have hd n (a : A n) : d (DirectSum.of A n a) =
      DirectSum.of A n a - DirectSum.of A (n + 1) (f n a) := by
    change _ - directSumShift f _ = _
    rw [directSumShift, DirectSum.toAddMonoid_of]
    rfl
  have hq n (a : A n) :
      q (DirectSum.of A n a) = q (DirectSum.of A (n + 1) (f n a)) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← hd]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩
  let c : Cocone D :=
    ⟨Q, NatTrans.ofSequence (fun n => AddCommGrpCat.ofHom (q.comp (DirectSum.of A n))) (by
      intro n
      erw [show D.map (homOfLE (Nat.le_succ n)) = AddCommGrpCat.ofHom (f n) from
        Functor.ofSequence_map_homOfLE_succ _ n, Functor.const_obj_map, Category.comp_id]
      ext a
      exact (hq n a).symm)⟩
  have hg : (colimit.desc D c).hom.comp L = q := by
    apply DirectSum.addHom_ext
    intro n a
    change (colimit.desc D c) (L (DirectSum.of A n a)) = _
    unfold L directSumToColimit
    erw [DirectSum.toAddMonoid_of]
    exact ConcreteCategory.congr_hom (colimit.ι_desc c n) a
  have hL : L.comp d = 0 := by
    apply DirectSum.addHom_ext
    intro n a
    change L (d (DirectSum.of A n a)) = 0
    rw [hd, map_sub]
    unfold L directSumToColimit
    erw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, sub_eq_zero]
    have hw := colimit.w D (homOfLE (Nat.le_succ n))
    rw [show D.map (homOfLE (Nat.le_succ n)) = AddCommGrpCat.ofHom (f n) from
      Functor.ofSequence_map_homOfLE_succ _ n] at hw
    exact (ConcreteCategory.congr_hom hw a).symm
  intro x
  constructor
  · intro hx
    have hq0 : q x = 0 := by
      rw [← hg, AddMonoidHom.comp_apply, hx, map_zero]
    exact (QuotientAddGroup.eq_zero_iff x).mp hq0
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun hL y

end DirectSum


open private cwAdmitsSpectrumLifts mappingPathLiftMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

set_option backward.isDefEq.respectTransparency false in
private theorem Q_map_isIso_of_stable (j : ℤ) {X Y : ConvenientSpectrum.{u}}
    (f : X ⟶ Y) :
    IsIso ((localizedPi j).map (stableLocalization.map f)) ↔
      IsIso (stablePiMap f.hom j) := by
  let e := localizedPiComparison j
  let F := localizedPi j
  have eq : F.map (stableLocalization.map f) ≫ e.hom.app Y =
      e.hom.app X ≫ stablePiMap f.hom j := e.hom.naturality f
  constructor
  · intro hf
    have : IsIso (e.hom.app X ≫ stablePiMap f.hom j) := eq ▸ inferInstanceAs
      (IsIso (F.map (stableLocalization.map f) ≫ e.hom.app Y))
    exact IsIso.of_isIso_comp_left (e.hom.app X) (stablePiMap f.hom j)
  · intro hf
    have : IsIso (F.map (stableLocalization.map f) ≫ e.hom.app Y) := eq.symm ▸ IsIso.comp_isIso' (inferInstance : IsIso (e.hom.app X)) hf
    exact IsIso.of_isIso_comp_right (F.map (stableLocalization.map f)) (e.hom.app Y)

set_option backward.isDefEq.respectTransparency false in
/-- The localized stable homotopy functors jointly detect isomorphisms. -/
theorem isIso_of_localizedPi {X Y : ConvenientSpectrum.{u}}
    (g : localized X ⟶ localized Y) (hg : ∀ j : ℤ, IsIso ((localizedPi j).map g)) :
    IsIso g := by
  obtain ⟨C, w, hC, _, hw⟩ := JointGeometry.CWReplacement.cwReplacement X
  obtain ⟨Q, η, hQ⟩ := JointGeometry.CWReplacement.telescopeSpectrification.{u}
  have hη := (hQ Y).choose_spec.2.2.2
  let : IsIso (stableLocalization.map w) := convenientStableEquivalence.Q_inverts _ hw
  let : IsIso (stableLocalization.map (η.app Y)) := convenientStableEquivalence.Q_inverts _ hη.2
  obtain ⟨f, hf⟩ := (JointGeometry.StableModels.cwOmegaMaps C (Q.obj Y) hC hη.1).1
    (stableLocalization.map w ≫ g ≫ stableLocalization.map (η.app Y))
  change stableLocalization.map f = _ at hf
  have hst : convenientStableEquivalence f := by
    intro j
    apply (Q_map_isIso_of_stable j f).mp
    rw [hf]
    simp only [Functor.map_comp]
    let := hg j
    infer_instance
  let : IsIso (stableLocalization.map f) := convenientStableEquivalence.Q_inverts _ hst
  have : IsIso (stableLocalization.map w ≫ g ≫ stableLocalization.map (η.app Y)) :=
    hf ▸ inferInstanceAs (IsIso (stableLocalization.map f))
  have : IsIso (g ≫ stableLocalization.map (η.app Y)) :=
    IsIso.of_isIso_comp_left (stableLocalization.map w) _
  exact IsIso.of_isIso_comp_right g (stableLocalization.map (η.app Y))

set_option backward.isDefEq.respectTransparency false in
/-- A localized map out of a CW spectrum has a strict representative into
a CW model of the target. -/
theorem strictCWRepresentative {X Y : ConvenientSpectrum.{u}}
    (hX : HasCWStructure X.obj) (g : localized X ⟶ localized Y) :
    ∃ (Y' : ConvenientSpectrum.{u}) (e : localized Y' ≅ localized Y) (f : X ⟶ Y'),
      HasCWStructure Y'.obj ∧ stableLocalization.map f ≫ e.hom = g := by
  obtain ⟨Q, η, hQ⟩ := JointGeometry.CWReplacement.telescopeSpectrification.{u}
  have hη := (hQ Y).choose_spec.2.2.2
  obtain ⟨Y', w, hY', hw, hw'⟩ := JointGeometry.CWReplacement.cwReplacement (Q.obj Y)
  have hweq : convenientStableEquivalence w := hw'
  let : IsIso (stableLocalization.map w) := convenientStableEquivalence.Q_inverts _ hweq
  let : IsIso (stableLocalization.map (η.app Y)) := convenientStableEquivalence.Q_inverts _ hη.2
  obtain ⟨g', hg'⟩ := (JointGeometry.StableModels.cwOmegaMaps X (Q.obj Y) hX hη.1).1
    (g ≫ stableLocalization.map (η.app Y))
  obtain ⟨f, ⟨H⟩⟩ := mappingPathLiftMap w.hom (cwAdmitsSpectrumLifts hX) hw g'.hom
  have hf : stableLocalization.map (⟨f⟩ : X ⟶ Y') ≫ stableLocalization.map w =
      g ≫ stableLocalization.map (η.app Y) :=
    ((stableLocalization.map_comp _ _).symm.trans
      (JointGeometry.StableModels.localized_maps_eq_of_homotopy
        (f := (⟨f⟩ : X ⟶ Y') ≫ w) (g := g') H)).trans hg'
  let e := (asIso (stableLocalization.map w)).trans
    (asIso (stableLocalization.map (η.app Y))).symm
  refine ⟨Y', e, ⟨f⟩, hY', ?_⟩
  change stableLocalization.map (⟨f⟩ : X ⟶ Y') ≫ stableLocalization.map w ≫
    inv (stableLocalization.map (η.app Y)) = g
  rw [← Category.assoc, hf, Category.assoc, IsIso.hom_inv_id, Category.comp_id]


/-- The localized wedge difference and assembly map, with their restrictions
to the specified wedge inclusions. -/
theorem wedgeDifference [Preadditive (stableCategory.{u})]
    {A : ℕ → ConvenientSpectrum.{u}} {E : ConvenientSpectrum.{u}}
    (t : ∀ n, localized (A n) ⟶ localized (A (n + 1)))
    (i : ∀ n, localized (A n) ⟶ localized E)
    (hi : ∀ n, t n ≫ i (n + 1) = i n)
    (hW : IsColimit (Cofan.mk (localized (sequentialWedge A))
      (fun n : ULift.{u} ℕ => stableLocalization.map (sequentialSummand A n.down)))) :
    ∃ d : localized (sequentialWedge A) ⟶ localized (sequentialWedge A),
      ∃ b : localized (sequentialWedge A) ⟶ localized E,
        (∀ n, stableLocalization.map (sequentialSummand A n) ≫ d =
          stableLocalization.map (sequentialSummand A n) -
            t n ≫ stableLocalization.map (sequentialSummand A (n + 1))) ∧
        (∀ n, stableLocalization.map (sequentialSummand A n) ≫ b = i n) ∧ d ≫ b = 0 := by
  let ι n := stableLocalization.map (sequentialSummand A n)
  let d := hW.desc (Cofan.mk _ (fun n : ULift.{u} ℕ => ι n.down - t n.down ≫ ι (n.down + 1)))
  let b := hW.desc (Cofan.mk _ (fun n : ULift.{u} ℕ => i n.down))
  have hd (n : ℕ) : ι n ≫ d = ι n - t n ≫ ι (n + 1) :=
    hW.fac _ ⟨ULift.up n⟩
  have hb (n : ℕ) : ι n ≫ b = i n :=
    hW.fac _ ⟨ULift.up n⟩
  refine ⟨d, b, hd, hb, ?_⟩
  apply hW.hom_ext
  intro n
  change ι n.as.down ≫ (d ≫ b) = ι n.as.down ≫ 0
  rw [← Category.assoc, hd, Preadditive.sub_comp, Category.assoc, hb, hb, hi, sub_self,
    comp_zero]

private theorem factorThroughCone [Preadditive (stableCategory.{u})]
    {X Y E : ConvenientSpectrum.{u}} (f : X ⟶ Y)
    (hX : HasCWStructure X.obj) (hY : HasCWStructure Y.obj)
    (b : localized Y ⟶ localized E) (hb : stableLocalization.map f ≫ b = 0) :
    ∃ g : localized (convenientMappingCofiber f) ⟶ localized E,
      stableLocalization.map (convenientCofiberInclusion f) ≫ g = b := by
  obtain ⟨Q, η, hQ⟩ := CWReplacement.telescopeSpectrification.{u}
  have hη := (hQ E).choose_spec.2.2.2
  exact (firstCohomologyExact_of_cwOmegaMaps StableModels.cwOmegaMaps
    f hX hY hη.1 (η.app E) hη.2 b).mp hb

/-- A localized map on the original stable homotopy group objects. -/
def stablePiOfLocalized (j : ℤ) {X Y : ConvenientSpectrum.{u}}
    (g : localized X ⟶ localized Y) : stablePi X.obj j ⟶ stablePi Y.obj j :=
  (localizedPiComparison j).inv.app X ≫ (localizedPi j).map g ≫
    (localizedPiComparison j).hom.app Y

set_option backward.isDefEq.respectTransparency false in
theorem stablePiOfLocalized_strict (j : ℤ) {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y) :
    stablePiOfLocalized j (stableLocalization.map f) = stablePiMap f.hom j := by
  unfold stablePiOfLocalized
  erw [(localizedPiComparison j).hom.naturality f, ← Category.assoc,
    (localizedPiComparison j).inv_hom_id_app, Category.id_comp]
  rfl

private theorem compareExactCokernels {A B C G : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup G]
    (f : A →+ B) (i : B →+ C) (b : B →+ G) (g : C →+ G)
    (hi : Function.Surjective i) (hb : Function.Surjective b)
    (e₁ : Function.Exact f i) (e₂ : Function.Exact f b)
    (fac : g.comp i = b) : Function.Bijective g := by
  constructor
  · apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    obtain ⟨y, rfl⟩ := hi z
    have hy : b y = 0 := (DFunLike.congr_fun fac y).symm.trans hz
    exact (e₁ y).mpr ((e₂ y).mp hy)
  · intro z
    obtain ⟨y, rfl⟩ := hb z
    exact ⟨i y, DFunLike.congr_fun fac y⟩

open private mappingCone_isCG from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

set_option backward.isDefEq.respectTransparency false in
private theorem coneHomotopyCokernelAtSuccessor {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y)
    (hX : HasCWStructure X.obj) (hY : HasCWStructure Y.obj)
    (hf : ∀ j, Function.Injective (stablePiMap f.hom j)) (j : ℤ) :
    Function.Exact (stablePiMap f.hom (j + 1))
      (stablePiMap (convenientCofiberInclusion f).hom (j + 1)) ∧
    Function.Surjective (stablePiMap (convenientCofiberInclusion f).hom (j + 1)) := by
  let P := stablePiFunctor (j + 1)
  let r := spectrumReflectionMap (mappingCofiber f.hom)
    (fun n => mappingCone_isCG (f.hom.level n) (X.property n).1 (Y.property n).1)
  have : IsIso (P.map r) := StableExcision.cofiberReflection f hX hY (j + 1)
  let e := (asIso (P.map r)).addCommGroupIsoToAddEquiv
  let a := P.map (cofiberInclusion f.hom)
  let a' := P.map (convenientCofiberInclusion f).hom
  have ha : a' = a ≫ P.map r := P.map_comp _ _
  refine ⟨Function.Exact.of_ladder_addEquiv_of_exact (AddEquiv.refl _) (AddEquiv.refl _) e
    (show (P.map f.hom).hom = _ from rfl) (congrArg AddCommGrpCat.Hom.hom ha)
    (StableExcision.stableCofiber_exact_at_target f.hom (j + 1)), ?_⟩
  suffices h : Function.Surjective a by
    change Function.Surjective a'
    rw [ha]
    exact e.surjective.comp h
  have hs := StableExcision.stableSuspensionComparison.{u}
  let s := Classical.choose hs
  have hnat := (Classical.choose_spec hs).1 f.hom j
  let c := P.map (StableExcision.Specs.suspendedMap f.hom)
  have hc : Function.Injective c := by
    have hcomp : stablePiMap f.hom j ≫ (s Y.obj j).hom =
        (s X.obj j).hom ≫ c := hnat
    have hi : Function.Injective (stablePiMap f.hom j ≫ (s Y.obj j).hom :
        stablePi X.obj j ⟶ _) :=
      (s Y.obj j).addCommGroupIsoToAddEquiv.injective.comp (hf _)
    rw [hcomp] at hi
    exact Function.Injective.of_comp_right hi (s X.obj j).addCommGroupIsoToAddEquiv.surjective
  intro z
  apply (StableExcision.stableCofiber_exact_at_cone f.hom (j + 1) z).mp
  let b := P.map (StableExcision.Specs.cofiberBoundary f.hom)
  show b z = 0
  apply hc
  exact (StableExcision.stableCofiber_exact_at_suspension f.hom (j + 1)).apply_apply_eq_zero z
    |>.trans (map_zero c.hom).symm

set_option backward.isDefEq.respectTransparency false in
/-- A factorization of a homotopy cokernel through an injective map's
cofiber is an isomorphism if it presents the same cokernel in every degree. -/
theorem cofiberIso_of_homotopyCokernel
    {X Y E : ConvenientSpectrum.{u}} (f : X ⟶ Y)
    (hX : HasCWStructure X.obj) (hY : HasCWStructure Y.obj)
    (b : localized Y ⟶ localized E)
    (g : localized (convenientMappingCofiber f) ⟶ localized E)
    (fac : stableLocalization.map (convenientCofiberInclusion f) ≫ g = b)
    (hf : ∀ j, Function.Injective (stablePiMap f.hom j))
    (hk : ∀ j, Function.Exact (stablePiMap f.hom j) (stablePiOfLocalized j b))
    (hb : ∀ j, Function.Surjective (stablePiOfLocalized j b)) :
    IsIso g := by
  apply isIso_of_localizedPi g
  intro j
  have hcone := coneHomotopyCokernelAtSuccessor f hX hY hf (j - 1)
  rw [show j - 1 + 1 = j by omega] at hcone
  obtain ⟨hfirst, hs⟩ := hcone
  let e := localizedPiComparison j
  have hc : stablePiMap (convenientCofiberInclusion f).hom j ≫ stablePiOfLocalized j g =
      stablePiOfLocalized j b := by
    unfold stablePiOfLocalized
    erw [← Category.assoc, e.inv.naturality (convenientCofiberInclusion f)]
    simp only [Category.assoc]
    erw [← (localizedPi j).map_comp_assoc, fac]
  have hi : IsIso (stablePiOfLocalized j g) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact compareExactCokernels (stablePiMap f.hom j).hom
      (stablePiMap (convenientCofiberInclusion f).hom j).hom
      (stablePiOfLocalized j b).hom (stablePiOfLocalized j g).hom
      hs (hb j) hfirst (hk j) (congrArg AddCommGrpCat.Hom.hom hc)
  change IsIso (e.inv.app (convenientMappingCofiber f) ≫ (localizedPi j).map g ≫ e.hom.app E) at hi
  have hi' : IsIso ((localizedPi j).map g ≫ e.hom.app E) :=
    IsIso.of_isIso_comp_left (e.inv.app (convenientMappingCofiber f)) _
  exact IsIso.of_isIso_comp_right ((localizedPi j).map g) (e.hom.app E)


section FreeCW

open JointGeometry.SpaceCofibers.Specs (BasedPair Subcomplex subspace skeleton)
open JointGeometry.RelativeExcision.SuspensionPairs
open scoped unitInterval
open Set Topology

open private projectCell projectCell_dim projection_mem_projectCell
  suspensionProjection mathlibCellMap mathlibCellMap_open_image suspendedCWStructure
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs
open private skeleton_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private theorem suspension_skeletal (X : BasedCW.{u}) (m : ℕ) (t : I)
    (x : X.toBasedSpace) (hx : x ∈ skeleton X m) :
    suspMk X.toBasedSpace t x ∈ skeleton (suspensionCW X) (m + 1) := by
  let := JointGeometry.SpaceCofibers.cwStructure X
  let := P202.Topology.CellularApproximation.Cylinder.cylinderCWStructure X.toBasedSpace
  have h : (t, x) ∈ P202.Cellular.skeleton (I × X.toBasedSpace) ((m : ℤ) + 1) := by
    rw [P202.Topology.CellularApproximation.Cylinder.cylinderCW_skeleton]
    exact Or.inr ⟨mem_univ _, by simpa [add_sub_cancel_right, skeleton_eq X m] using hx⟩
  simp only [P202.Cellular.skeleton, mem_iUnion] at h
  obtain ⟨d, hd, c, hc⟩ := h
  let a := projectCell X ⟨d, c⟩
  let := (suspensionCW X).cells
  let := (suspensionCW X).hausdorff
  apply Topology.CWComplex.mem_skeleton_iff.mpr
  have ha : a.1 ≤ m + 1 := by
    have hdim : a.1 ≤ d := projectCell_dim X ⟨d, c⟩
    omega
  refine ⟨a.1, by exact_mod_cast ha, a.2, ?_⟩
  let := suspendedCWStructure X
  change suspMk X.toBasedSpace t x ∈
    mathlibCellMap (suspension X.toBasedSpace).point a.1 a.2 '' Metric.ball (0 : Fin a.1 → ℝ) 1
  rw [mathlibCellMap_open_image]
  exact projection_mem_projectCell X ⟨d, c⟩ hc

private def fullPair (X : BasedCW.{u}) : BasedPair X := by
  let := X.cells
  refine ⟨⟨Set.univ, (fun _ => Set.univ), isClosed_univ, ?_⟩, Set.mem_univ _⟩
  rw [empty_union]
  simpa using Topology.CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X.toBasedSpace))

private def fullPairHomeo (X : BasedCW.{u}) : X.toBasedSpace ≃ₜ subspace (fullPair X) where
  toFun x := ⟨x, Set.mem_univ _⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

private def suspensionStages (X : BasedCW.{u}) : ℕ → BasedCW.{u}
  | 0 => X
  | n + 1 => suspensionCW (suspensionStages X n)

private def suspensionStagesHomeo {Y : BasedSpace.{u}} (X : BasedCW.{u})
    (e : X.toBasedSpace ≃ₜ Y) (he : e X.point = Y.point) :
    ∀ n, { j : (suspensionStages X n).toBasedSpace ≃ₜ (suspensionSpectrum Y).stage n //
      j (suspensionStages X n).point = ((suspensionSpectrum Y).stage n).point }
  | 0 => ⟨e, he⟩
  | n + 1 =>
    let h := suspensionStagesHomeo X e he n
    ⟨suspensionHomeomorph h.val h.property, suspensionHomeomorph_point _ _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem suspensionSpectrum_cw {Y : BasedSpace.{u}} (X : BasedCW.{u})
    (e : X.toBasedSpace ≃ₜ Y) (he : e X.point = Y.point) :
    HasCWStructure (suspensionSpectrum Y) := by
  let j (n : ℕ) := (suspensionStagesHomeo X e he n).val
  refine ⟨suspensionStages X, j, fun n => (suspensionStagesHomeo X e he n).property, ?_, ?_⟩
  · intro n
    exact ⟨fullPair _, (j (n + 1)).symm.trans (fullPairHomeo _),
      fun x => by
        exact ((j (n + 1)).apply_symm_apply x).symm⟩
  · intro n m t x hx
    have h : j (n + 1) (suspMk (suspensionStages X n).toBasedSpace t x) =
        suspMk _ t (j n x) := rfl
    change (j (n + 1)).symm (suspMk _ t (j n x)) ∈ _
    erw [← h, (j (n + 1)).symm_apply_apply]
    exact suspension_skeletal _ m t x hx

private def pointCW : BasedCW.{u} := by
  let c : Topology.CWComplex (Set.univ : Set (PUnit : Type u)) :=
    Topology.CWComplex.ofDiscreteTopology
  refine ⟨zeroSpace, inferInstanceAs (T2Space (PUnit : Type u)), c, ?_⟩
  let d : Topology.CWComplex.cell (Set.univ : Set (PUnit : Type u)) 0 :=
    ⟨PUnit.unit, Set.mem_univ _⟩
  change ∃ d : Topology.CWComplex.cell (Set.univ : Set (PUnit : Type u)) 0,
    PUnit.unit ∈ Topology.CWComplex.openCell (C := (Set.univ : Set (PUnit : Type u))) 0 d
  refine ⟨d, ?_⟩
  rw [Topology.CWComplex.openCell_zero_eq_singleton (C := (Set.univ : Set (PUnit : Type u)))]
  exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)

open private exists_vertexPair from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs

private theorem point_mem_skeleton (X : BasedCW.{u}) (m : ℕ) :
    X.point ∈ skeleton X m := by
  let := X.cells
  obtain ⟨c, hc⟩ := X.pointCell
  let := X.hausdorff
  exact CWComplex.mem_skeleton_iff.mpr ⟨0, by simp, c, hc⟩

private theorem backwardShift_cw {E : Spectrum.{u}} (hE : HasCWStructure E) :
    HasCWStructure (backwardShift E) := by
  obtain ⟨X, e, hp, hf, hs⟩ := hE
  let Y : ℕ → BasedCW.{u} := fun | 0 => pointCW | n + 1 => X n
  let j : ∀ n, (Y n).toBasedSpace ≃ₜ (backwardShift E).stage n :=
    fun | 0 => Homeomorph.refl _ | n + 1 => e n
  refine ⟨Y, j, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => rfl
    | succ n => exact hp n
  · intro n
    cases n with
    | succ n => exact hf n
    | zero =>
      obtain ⟨A, hA⟩ := exists_vertexPair (X 0)
      let : Unique (subspace A) :=
        { default := (subspace A).point
          uniq := fun x => Subtype.ext (Set.mem_singleton_iff.mp (hA ▸ x.property)) }
      let : Unique (suspension (zeroSpace.{u})) :=
        { default := (suspension zeroSpace).point
          uniq := fun z => Quot.inductionOn z (fun ⟨t, x⟩ =>
            suspMk_eq_point (Or.inr (Or.inr (by exact @Subsingleton.elim (PUnit : Type u) inferInstance x PUnit.unit)))) }
      let j₀ := Homeomorph.homeomorphOfUnique (suspension (zeroSpace.{u})) (subspace A)
      refine ⟨A, j₀, fun z => ?_⟩
      change (E.stage 0).point = e 0 (j₀ z).val
      exact (hp 0).symm.trans (congrArg (e 0) (Set.mem_singleton_iff.mp
        (hA ▸ (j₀ z).property)).symm)
  · intro n m t x hx
    cases n with
    | succ n => exact hs n m t x hx
    | zero =>
      change (e 0).symm (E.stage 0).point ∈ skeleton (X 0) (m + 1)
      rw [← hp 0, (e 0).symm_apply_apply]
      exact point_mem_skeleton _ _

private theorem approximation_cw_of_stages (E : ConvenientSpectrum.{u})
    (h : HasCWStages E.obj) (n : ℕ) : HasCWStructure (approximation E n).obj := by
  obtain ⟨X, e, hp⟩ := h n
  have hfree (k : ℕ) : HasCWStructure
      (freeAt (E.obj.stage n) (E.property n) k).obj := by
    induction k with
    | zero => exact suspensionSpectrum_cw X e hp
    | succ k ih => exact backwardShift_cw ih
  exact hfree n

theorem approximation_cw (E : ConvenientSpectrum.{u}) (h : HasCWStructure E.obj) (n : ℕ) :
    HasCWStructure (approximation E n).obj := by
  obtain ⟨X, e, hp, _, _⟩ := h
  exact approximation_cw_of_stages E (fun k => ⟨X k, e k, hp k⟩) n

end FreeCW

section WedgeHomotopy

open scoped DirectSum

set_option backward.isDefEq.respectTransparency false in
private theorem stablePiOfLocalized_comp (j : ℤ) {X Y Z : ConvenientSpectrum.{u}}
    (f : localized X ⟶ localized Y) (g : localized Y ⟶ localized Z) :
    stablePiOfLocalized j (f ≫ g) = stablePiOfLocalized j f ≫ stablePiOfLocalized j g := by
  unfold stablePiOfLocalized
  erw [Functor.map_comp]
  simp only [Category.assoc]
  erw [reassoc_of% (localizedPiComparison j).hom_inv_id_app Y]

private def wedgeCoordinates {J : Type u} (A : J → ConvenientSpectrum.{u}) (j : ℤ)
    (h : Function.Bijective (wedgePiComparison A j)) :
    (⨁ i, stablePi (A i).obj j) ≃+ stablePi (convenientWedge A).obj j :=
  AddEquiv.ofBijective (wedgePiComparison A j) h

private theorem wedgeCoordinates_of {J : Type u} (A : J → ConvenientSpectrum.{u}) (j : ℤ)
    (h : Function.Bijective (wedgePiComparison A j)) [DecidableEq J] (i : J)
    (x : stablePi (A i).obj j) :
    wedgeCoordinates A j h (DirectSum.of _ i x) =
      stablePiMap (convenientWedgeSummand A i).hom j x := by
  change wedgePiComparison A j (DirectSum.of _ i x) = _
  unfold wedgePiComparison
  erw [DirectSum.toAddMonoid_of]

set_option backward.isDefEq.respectTransparency false in
private def mappedWedgeIsColimit {J : Type u} (A : J → ConvenientSpectrum.{u}) (j : ℤ)
    (h : Function.Bijective (wedgePiComparison A j)) :
    IsColimit ((localizedPi j).mapCocone (Cofan.mk (localized (convenientWedge A))
      (fun i => stableLocalization.map (convenientWedgeSummand A i)))) := by
  classical
  let F := localizedPi j
  let W := convenientWedge A
  let w i := stableLocalization.map (convenientWedgeSummand A i)
  let e := localizedPiComparison j
  let C := wedgeCoordinates A j h
  let desc (s : Cofan (fun i => F.obj (localized (A i)))) : F.obj (localized W) ⟶ s.pt :=
    e.hom.app W ≫ AddCommGrpCat.ofHom
      ((DirectSum.toAddMonoid fun i => (e.inv.app (A i) ≫ s.inj i).hom).comp C.symm.toAddMonoidHom)
  have fac (s : Cofan (fun i => F.obj (localized (A i)))) (i : J) :
      F.map (w i) ≫ desc s = s.inj i := by
    have hn : F.map (w i) ≫ e.hom.app W =
        e.hom.app (A i) ≫ stablePiMap (convenientWedgeSummand A i).hom j :=
      e.hom.naturality (convenientWedgeSummand A i)
    unfold desc
    rw [reassoc_of% hn]
    apply AddCommGrpCat.hom_ext
    ext x
    change (DirectSum.toAddMonoid _) (C.symm
      (stablePiMap (convenientWedgeSummand A i).hom j (e.hom.app (A i) x))) = s.inj i x
    rw [← wedgeCoordinates_of A j h, AddEquiv.symm_apply_apply, DirectSum.toAddMonoid_of]
    change s.inj i (e.inv.app (A i) (e.hom.app (A i) x)) = s.inj i x
    congr 1
    exact ConcreteCategory.congr_hom (e.hom_inv_id_app (A i)) x
  refine (isColimitMapCoconeCofanMkEquiv F (fun i => localized (A i)) w).symm ?_
  refine Cofan.IsColimit.mk (Cofan.mk (F.obj (localized W)) (fun i => F.map (w i)))
    desc (fun s i => fac s i) ?_
  intro s g hg
  apply (cancel_epi (e.inv.app W)).mp
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := C.surjective y
  have eq (i : J) (a : stablePi (A i).obj j) :
      g (e.inv.app W (C (DirectSum.of _ i a))) =
        desc s (e.inv.app W (C (DirectSum.of _ i a))) := by
    rw [wedgeCoordinates_of A j h]
    have hn : stablePiMap (convenientWedgeSummand A i).hom j ≫ e.inv.app W =
        e.inv.app (A i) ≫ F.map (w i) := e.inv.naturality (convenientWedgeSummand A i)
    have hx := ConcreteCategory.congr_hom hn a
    change e.inv.app W (stablePiMap (convenientWedgeSummand A i).hom j a) =
      F.map (w i) (e.inv.app (A i) a) at hx
    rw [hx]
    exact ConcreteCategory.congr_hom ((hg i).trans (fac s i).symm) (e.inv.app (A i) a)
  change g (e.inv.app W (C x)) = desc s (e.inv.app W (C x))
  induction x using DirectSum.induction_on with
  | zero =>
    change g.hom ((e.inv.app W).hom (C 0)) = (desc s).hom ((e.inv.app W).hom (C 0))
    rw [C.map_zero, (e.inv.app W).hom.map_zero, g.hom.map_zero, (desc s).hom.map_zero]
  | of i a => exact eq i a
  | add x y hx hy =>
    change g.hom ((e.inv.app W).hom (C (x + y))) =
      (desc s).hom ((e.inv.app W).hom (C (x + y)))
    simp only [map_add]
    exact congrArg₂ (· + ·) hx hy

private theorem cwLocalizedModel (X : stableCategory.{u}) :
    ∃ C : ConvenientSpectrum.{u}, HasCWStructure C.obj ∧ Nonempty (localized C ≅ X) := by
  let : stableLocalization.{u}.EssSurj := inferInstanceAs convenientStableEquivalence.{u}.Q.EssSurj
  let Y := stableLocalization.objPreimage X
  obtain ⟨C, w, hC, _, hw⟩ := JointGeometry.CWReplacement.cwReplacement Y
  let : IsIso (stableLocalization.map w) := convenientStableEquivalence.Q_inverts _ hw
  exact ⟨C, hC, ⟨(asIso (stableLocalization.map w)).trans (stableLocalization.objObjPreimageIso X)⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem localizedCoproducts {J : Type u}
    (hw : JointGeometry.StableExact.Specs.Expected.wedgeCoproduct.{u}) :
    HasColimitsOfShape (Discrete J) (stableCategory.{u}) := by
  classical
  refine ⟨fun K => ?_⟩
  choose A hA e using fun j : Discrete J => cwLocalizedModel.{u} (K.obj j)
  let θ : K ≅ Discrete.functor (fun i => localized (A ⟨i⟩)) :=
    Discrete.natIso fun j => (e j).some.symm
  let : HasColimit (Discrete.functor (fun i => localized (A ⟨i⟩))) :=
    ⟨⟨_, (hw (fun i => A ⟨i⟩) (fun i => hA ⟨i⟩)).some⟩⟩
  exact hasColimit_of_iso θ

set_option backward.isDefEq.respectTransparency false in
private theorem localizedPi_preservesCoproducts {J : Type u}
    (hw : JointGeometry.StableExact.Specs.Expected.wedgeCoproduct.{u})
    (hp : JointGeometry.StableExact.Specs.Expected.wedgePi.{u}) (j : ℤ) :
    PreservesColimitsOfShape (Discrete J) (localizedPi.{u} j) := by
  classical
  refine ⟨fun {K} => ?_⟩
  choose A hA e using fun i : Discrete J => cwLocalizedModel.{u} (K.obj i)
  let θ : K ≅ Discrete.functor (fun i => localized (A ⟨i⟩)) :=
    Discrete.natIso fun i => (e i).some.symm
  let : PreservesColimit (Discrete.functor (fun i => localized (A ⟨i⟩))) (localizedPi.{u} j) :=
    preservesColimit_of_preserves_colimit_cocone
      (hw (fun i => A ⟨i⟩) (fun i => hA ⟨i⟩)).some
      (mappedWedgeIsColimit (fun i => A ⟨i⟩) j (hp _ (fun i => hA ⟨i⟩) j))
  exact preservesColimit_of_iso_diagram (localizedPi j) θ.symm

private theorem localized_binaryCoproducts
    (hw : JointGeometry.StableExact.Specs.Expected.wedgeCoproduct.{u}) :
    HasBinaryCoproducts (stableCategory.{u}) := by
  let : HasColimitsOfShape (Discrete (ULift.{u} WalkingPair)) (stableCategory.{u}) :=
    localizedCoproducts hw
  exact hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift)

private theorem localizedPi_additive [Preadditive (stableCategory.{u})]
    (hw : JointGeometry.StableExact.Specs.Expected.wedgeCoproduct.{u})
    (hp : JointGeometry.StableExact.Specs.Expected.wedgePi.{u}) (j : ℤ) :
    (localizedPi j).Additive := by
  let : HasBinaryCoproducts (stableCategory.{u}) := localized_binaryCoproducts hw
  let : HasBinaryBiproducts (stableCategory.{u}) := HasBinaryBiproducts.of_hasBinaryCoproducts
  let : PreservesColimitsOfShape (Discrete (ULift.{u} WalkingPair)) (localizedPi j) :=
    localizedPi_preservesCoproducts hw hp j
  let : PreservesColimitsOfShape (Discrete WalkingPair) (localizedPi j) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) _
  let : HasColimitsOfShape (Discrete (ULift.{u} PEmpty.{1})) (stableCategory.{u}) :=
    localizedCoproducts hw
  let : PreservesColimitsOfShape (Discrete (ULift.{u} PEmpty.{1})) (localizedPi j) :=
    localizedPi_preservesCoproducts hw hp j
  let : HasColimitsOfShape (Discrete PEmpty.{1}) (stableCategory.{u}) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift)
  let : PreservesColimitsOfShape (Discrete PEmpty.{1}) (localizedPi j) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) _
  let : HasZeroObject (stableCategory.{u}) := hasZeroObject_of_hasInitial_object
  let : (localizedPi.{u} j).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_initial_object
  let : PreservesBinaryBiproducts (localizedPi j) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

end WedgeHomotopy

section TelescopeCone

open scoped DirectSum

set_option backward.isDefEq.respectTransparency false in
private theorem stablePiOfLocalized_sub [Preadditive (stableCategory.{u})]
    (j : ℤ) [(localizedPi j).Additive] {X Y : ConvenientSpectrum.{u}}
    (f g : localized X ⟶ localized Y) :
    stablePiOfLocalized j (f - g) = stablePiOfLocalized j f - stablePiOfLocalized j g := by
  simp only [stablePiOfLocalized, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub]

set_option backward.isDefEq.respectTransparency false in
private theorem stablePiOfLocalized_iso (j : ℤ) {X Y : ConvenientSpectrum.{u}}
    (e : localized X ≅ localized Y) : IsIso (stablePiOfLocalized j e.hom) := by
  unfold stablePiOfLocalized
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso'
    ((localizedPi j).map_isIso e.hom) inferInstance)

private theorem stablePiOfLocalized_bijective (j : ℤ) {X Y : ConvenientSpectrum.{u}}
    (e : localized X ≅ localized Y) : Function.Bijective (stablePiOfLocalized j e.hom) := by
  let := stablePiOfLocalized_iso j e
  exact ConcreteCategory.bijective_of_isIso _

private def sequentialCoordinates (A : ℕ → ConvenientSpectrum.{u}) (j : ℤ)
    (h : Function.Bijective (wedgePiComparison (fun i : ULift.{u} ℕ => A i.down) j)) :
    (⨁ n, stablePi (A n).obj j) ≃+ stablePi (sequentialWedge A).obj j :=
  (DirectSum.equivCongrLeft (Equiv.ulift : ULift.{u} ℕ ≃ ℕ).symm).trans
    (wedgeCoordinates (fun i : ULift.{u} ℕ => A i.down) j h)

set_option backward.isDefEq.respectTransparency false in
private theorem sequentialCoordinates_of (A : ℕ → ConvenientSpectrum.{u}) (j : ℤ)
    (h : Function.Bijective (wedgePiComparison (fun i : ULift.{u} ℕ => A i.down) j))
    (n : ℕ) (x : stablePi (A n).obj j) :
    sequentialCoordinates A j h (DirectSum.of _ n x) =
      stablePiOfLocalized j (stableLocalization.map (sequentialSummand A n)) x := by
  rw [stablePiOfLocalized_strict]
  let B (k : ℕ) : Type u := stablePi (A k).obj j
  let e : ℕ ≃ ULift.{u} ℕ := Equiv.ulift.symm
  change wedgeCoordinates (fun i : ULift.{u} ℕ => A i.down) j h
    (DirectSum.equivCongrLeft (β := B) e (DirectSum.of B n x)) = _
  have hx := DirectSum.equivCongrLeft_of (β := B) e (ULift.up n) x
  erw [hx]
  exact wedgeCoordinates_of (fun i : ULift.{u} ℕ => A i.down) j h (ULift.up n) x

set_option backward.isDefEq.respectTransparency false in
private theorem sequentialPiColimit (E : ConvenientSpectrum.{u})
    (h : Expected.tailStable.{u}) (j : ℤ) :
    let t := fun n => step E n (h E)
    let i := fun n => stableLocalization.map (approximationMap E n)
    let πt := fun n => (stablePiOfLocalized j (t n)).hom
    ∃ e : colimit (directSumDiagram πt) ≅ stablePi E.obj j,
      ∀ n, colimit.ι (directSumDiagram πt) n ≫ e.hom = stablePiOfLocalized j (i n) := by
  obtain ⟨h', hs⟩ := stabilization_conditional.{u}
  have : h' = h := Subsingleton.elim _ _
  subst h'
  obtain ⟨_, hsE⟩ := hs E
  obtain ⟨d, e, ⟨hd⟩, he⟩ := hsE j
  dsimp only
  let F := localizedPi j
  let φ := localizedPiComparison j
  let K := directSumDiagram (fun n => (stablePiOfLocalized j (step E n (h E))).hom)
  let D := Functor.ofSequence (fun n => F.map (step E n (h E)))
  let η : K ⟶ D := NatTrans.ofSequence (fun n => φ.inv.app (approximation E n)) (by
    intro n
    change K.map (homOfLE (Nat.le_succ n)) ≫ φ.inv.app (approximation E (n + 1)) =
      φ.inv.app (approximation E n) ≫ D.map (homOfLE (Nat.le_succ n))
    unfold K D directSumDiagram
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    change stablePiOfLocalized j (step E n (h E)) ≫ φ.inv.app (approximation E (n + 1)) = _
    simp [stablePiOfLocalized, φ, F])
  let : ∀ n, IsIso (η.app n) := fun n => inferInstanceAs (IsIso (φ.inv.app (approximation E n)))
  let : IsIso η := NatIso.isIso_of_isIso_app η
  let C := HasColimit.isoOfNatIso (asIso η)
  let U := (colimit.isColimit D).coconePointUniqueUpToIso hd
  refine ⟨C.trans (U.trans (e.trans (φ.app E))), fun n => ?_⟩
  change colimit.ι K n ≫ C.hom ≫ U.hom ≫ e.hom ≫ φ.hom.app E = _
  rw [HasColimit.ι_isoOfNatIso_hom_assoc]
  have hU : colimit.ι D n ≫ U.hom = d.ι.app n :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit D) hd n
  erw [reassoc_of% hU]
  change φ.inv.app (approximation E n) ≫ d.ι.app n ≫ e.hom ≫ φ.hom.app E = _
  rw [reassoc_of% he n]
  rfl

private theorem directSumToColimit_surjective {A : ℕ → Type u} [∀ n, AddCommGroup (A n)]
    (f : ∀ n, A n →+ A (n + 1)) : Function.Surjective (directSumToColimit f) := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u} _
  intro x
  obtain ⟨n, y, rfl⟩ := Concrete.colimit_exists_rep (directSumDiagram f) x
  exact ⟨DirectSum.of _ n y, DirectSum.toAddMonoid_of _ n y⟩

set_option backward.isDefEq.respectTransparency false in
private theorem telescopeHomotopyCoordinates
    [Preadditive (stableCategory.{u})]
    (hw : JointGeometry.StableExact.Specs.Expected.wedgeCoproduct.{u})
    (hp : JointGeometry.StableExact.Specs.Expected.wedgePi.{u})
    (E : ConvenientSpectrum.{u}) (hA : ∀ n, HasCWStructure (approximation E n).obj)
    (h : Expected.tailStable.{u}) {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y)
    (s : localized (sequentialWedge (approximation E)) ≅ localized X)
    (t : localized (sequentialWedge (approximation E)) ≅ localized Y)
    (b : localized Y ⟶ localized E)
    (hd : ∀ n, stableLocalization.map (sequentialSummand (approximation E) n) ≫ s.hom ≫
      stableLocalization.map f =
      stableLocalization.map (sequentialSummand (approximation E) n) ≫ t.hom -
        step E n (h E) ≫ stableLocalization.map (sequentialSummand (approximation E) (n + 1)) ≫ t.hom)
    (hb : ∀ n, stableLocalization.map (sequentialSummand (approximation E) n) ≫ t.hom ≫ b =
      stableLocalization.map (approximationMap E n)) (j : ℤ) :
    Function.Injective (stablePiMap f.hom j) ∧
    Function.Exact (stablePiMap f.hom j) (stablePiOfLocalized j b) ∧
    Function.Surjective (stablePiOfLocalized j b) := by
  classical
  let := localizedPi_additive hw hp j
  let A := approximation E
  let W := sequentialWedge A
  let hW := hp (fun i : ULift.{u} ℕ => A i.down) (fun i => hA i.down) j
  let C := sequentialCoordinates A j hW
  let S := (stablePiOfLocalized j s.hom).hom.comp C.toAddMonoidHom
  let T := (stablePiOfLocalized j t.hom).hom.comp C.toAddMonoidHom
  let πt := fun n => (stablePiOfLocalized j (step E n (h E))).hom
  let D := AddMonoidHom.id (⨁ n, stablePi (A n).obj j) - directSumShift πt
  let L := directSumToColimit πt
  obtain ⟨e, he⟩ := sequentialPiColimit E h j
  dsimp only at e he
  have hS : Function.Bijective S := (stablePiOfLocalized_bijective j s).comp C.bijective
  have hT : Function.Bijective T := (stablePiOfLocalized_bijective j t).comp C.bijective
  have hF : (stablePiMap f.hom j).hom.comp S = T.comp D := by
    apply DirectSum.addHom_ext
    intro n x
    change stablePiMap f.hom j (stablePiOfLocalized j s.hom (C (DirectSum.of _ n x))) =
      stablePiOfLocalized j t.hom (C (D (DirectSum.of _ n x)))
    have hD : D (DirectSum.of _ n x) = DirectSum.of _ n x -
        DirectSum.of _ (n + 1) (πt n x) := by
      change _ - directSumShift πt _ = _
      rw [directSumShift, DirectSum.toAddMonoid_of]
      rfl
    rw [hD, map_sub, map_sub]
    change stablePiMap f.hom j (stablePiOfLocalized j s.hom
      (sequentialCoordinates A j hW (DirectSum.of _ n x))) =
      stablePiOfLocalized j t.hom (sequentialCoordinates A j hW (DirectSum.of _ n x)) -
        stablePiOfLocalized j t.hom (sequentialCoordinates A j hW (DirectSum.of _ (n + 1) (πt n x)))
    simp only [sequentialCoordinates_of, stablePiOfLocalized_strict]
    have hdπ := congrArg (stablePiOfLocalized j) (hd n)
    simp only [stablePiOfLocalized_sub, stablePiOfLocalized_comp, stablePiOfLocalized_strict] at hdπ
    have hv := congrArg (fun z : stablePi (A n).obj j ⟶ stablePi Y.obj j => z.hom x) hdπ
    simpa only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_sub, AddMonoidHom.sub_apply,
      AddMonoidHom.comp_apply, πt] using hv
  have hB : (stablePiOfLocalized j b).hom.comp T = e.hom.hom.comp L := by
    apply DirectSum.addHom_ext
    intro n x
    change stablePiOfLocalized j b (stablePiOfLocalized j t.hom
        (sequentialCoordinates A j hW (DirectSum.of _ n x))) = e.hom (L (DirectSum.of _ n x))
    rw [sequentialCoordinates_of, stablePiOfLocalized_strict]
    have hn := congrArg (stablePiOfLocalized j) (hb n)
    simp only [stablePiOfLocalized_comp, stablePiOfLocalized_strict] at hn
    change _ = e.hom (directSumToColimit πt (DirectSum.of _ n x))
    unfold directSumToColimit
    erw [DirectSum.toAddMonoid_of]
    have h₁ := ConcreteCategory.congr_hom hn x
    have eq := he n
    rw [stablePiOfLocalized_strict] at eq
    have hh := ConcreteCategory.congr_hom eq x
    erw [ConcreteCategory.comp_apply] at hh
    exact h₁.trans hh.symm
  have facF x : stablePiMap f.hom j (S x) = T (D x) := DFunLike.congr_fun hF x
  have facB x : stablePiOfLocalized j b (T x) = e.hom (L x) := DFunLike.congr_fun hB x
  have hinj := directSumDifference_injective πt
  have hex := directSumDifference_exact πt
  have hsurj := directSumToColimit_surjective πt
  have he' := ConcreteCategory.bijective_of_isIso e.hom
  constructor
  · intro x y hh
    obtain ⟨z, rfl⟩ := hS.2 x
    obtain ⟨w, rfl⟩ := hS.2 y
    rw [facF, facF] at hh
    exact congrArg S (hinj (hT.1 hh))
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := hT.2 x
    rw [facB, ← map_zero e.hom.hom, he'.1.eq_iff, hex]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨S z, facF z⟩
    · rintro ⟨z, hz⟩
      obtain ⟨v, rfl⟩ := hS.2 z
      rw [facF] at hz
      exact ⟨v, hT.1 hz⟩
  · intro x
    obtain ⟨a, rfl⟩ := he'.2 x
    obtain ⟨y, rfl⟩ := hsurj a
    exact ⟨T y, facB y⟩

end TelescopeCone

set_option backward.isDefEq.respectTransparency false in
/-- The telescope is the strict cone representing the localized wedge difference. -/
theorem cofiberPresentation_conditional
    (hw : JointGeometry.StableExact.Specs.Expected.wedgeCoproduct.{u})
    (hp : JointGeometry.StableExact.Specs.Expected.wedgePi.{u})
    : Expected.cofiberPresentation.{u} := by
  intro p
  let := p
  refine ⟨tailStable_conditional, ?_⟩
  intro E hE
  let h := tailStable_conditional
  let A := approximation E
  let W := sequentialWedge A
  let a (n : ℕ) := stableLocalization.map (sequentialSummand A n)
  let t (n : ℕ) := step E n (h E)
  let i (n : ℕ) := stableLocalization.map (approximationMap E n)
  have hA : ∀ n, HasCWStructure (A n).obj := approximation_cw_of_stages E hE
  refine ⟨hA, ?_⟩
  have hCofan : IsColimit (Cofan.mk (localized W) (fun n : ULift.{u} ℕ => a n.down)) :=
    (hw (fun n : ULift.{u} ℕ => A n.down) (fun n => hA n.down)).some
  obtain ⟨d, b, hd, hb', hnull⟩ := wedgeDifference t i
    (fun n => approximation_compatible E n (h E)) hCofan
  obtain ⟨X, w, hX, _, hw'⟩ := JointGeometry.CWReplacement.cwReplacement W
  let : IsIso (stableLocalization.map w) := convenientStableEquivalence.Q_inverts _ hw'
  let isoX := (asIso (stableLocalization.map w)).symm
  obtain ⟨Y, y, f, hY, hf⟩ := strictCWRepresentative hX (isoX.inv ≫ d)
  let isoY := y.symm
  let b' := y.hom ≫ b
  have hf' : stableLocalization.map f = isoX.inv ≫ d ≫ isoY.hom := by
    apply (cancel_mono y.hom).mp
    rw [hf]
    simp [isoY, Category.assoc]
  have hbf : stableLocalization.map f ≫ b' = 0 := by
    change stableLocalization.map f ≫ y.hom ≫ b = 0
    rw [← Category.assoc, hf, Category.assoc, hnull, comp_zero]
  obtain ⟨g, hg⟩ := factorThroughCone f hX hY b' hbf
  have hds n : a n ≫ isoX.hom ≫ stableLocalization.map f =
      a n ≫ isoY.hom - t n ≫ a (n + 1) ≫ isoY.hom := by
    rw [hf', Iso.hom_inv_id_assoc, ← Category.assoc, hd]
    simp only [Preadditive.sub_comp, Category.assoc, a]
    rfl
  have hbs n : a n ≫ isoY.hom ≫ b' = i n := by
    change a n ≫ y.inv ≫ y.hom ≫ b = _
    rw [y.inv_hom_id_assoc, hb']
  have hπ j := telescopeHomotopyCoordinates hw hp E hA h f isoX isoY b' hds hbs j
  let : IsIso g := cofiberIso_of_homotopyCokernel f hX hY b' g hg
    (fun j => (hπ j).1) (fun j => (hπ j).2.1) (fun j => (hπ j).2.2)
  exact ⟨{ source := X
           target := Y
           map := f
           sourceCW := hX
           targetCW := hY
           sourceIso := isoX
           targetIso := isoY
           coneIso := asIso g
           difference_eq := hds
           inclusion_eq := fun n => by rw [show (asIso g).hom = g from rfl, hg]; exact hbs n }⟩

theorem cofiberPresentation : Expected.cofiberPresentation.{u} :=
  cofiberPresentation_conditional StableExact.wedgeCoproduct StableExact.wedgePi

theorem derivedCofiberPresentation : Expected.derivedCofiberPresentation.{u} := by
  intro p
  let := p
  obtain ⟨h, hc⟩ := cofiberPresentation.{u} p
  refine ⟨h, ?_⟩
  intro C E w hC hw
  obtain ⟨hA, ⟨P⟩⟩ := hc C hC
  have he : convenientStableEquivalence w :=
    CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence w.hom hw
  let : IsIso (stableLocalization.map w) := convenientStableEquivalence.Q_inverts _ he
  refine ⟨hA, ⟨{ P with
    coneIso := P.coneIso.trans (asIso (stableLocalization.map w))
    inclusion_eq := fun n => ?_ }⟩⟩
  rw [Functor.map_comp, ← P.inclusion_eq n]
  simp [Category.assoc]

/-- Every convenient spectrum has the telescope presentation of a
levelwise CW model, with its cofiber identified over the original spectrum. -/
theorem cofiberPresentation_of_replacement (p : Preadditive (stableCategory.{u})) :
    letI := p
    ∃ h : Expected.tailStable.{u}, ∀ E : ConvenientSpectrum.{u},
      ∃ (C : ConvenientSpectrum.{u}) (w : C ⟶ E),
        HasCWStructure C.obj ∧
        (∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (w.hom.level n).hom) ∧
        (∀ n, HasCWStructure (approximation C n).obj) ∧
        Nonempty (Presentation (approximation C) (fun n => step C n (h C)) E
          (fun n => stableLocalization.map (approximationMap C n ≫ w))) := by
  let := p
  obtain ⟨h, hd⟩ := derivedCofiberPresentation.{u} p
  refine ⟨h, fun E => ?_⟩
  obtain ⟨C, w, hC, hw, _⟩ := CWReplacement.cwReplacement E
  refine ⟨C, w, hC, hw, hd w ?_ hw⟩
  obtain ⟨X, e, hp, _, _⟩ := hC
  exact fun n => ⟨X n, e n, hp n⟩

theorem eventualDifference : Expected.eventualDifference.{u} := eventualDifference_conditional

theorem milnorExact : Expected.milnorExact.{u} :=
  milnorExact_conditional StableExact.wedgeCohomology

theorem stabilization : Expected.stabilization.{u} := stabilization_conditional

theorem stableValue : Expected.stableValue.{u} :=
  stableValue_conditional StableExact.wedgeCohomology

theorem tailStable : Expected.tailStable.{u} := tailStable_conditional

end JointGeometry.Telescope
