import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM_CharacteristicTwo
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces
import Mathlib.GroupTheory.OrderOfElement
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.AlexanderDuality
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.QuillenLocalization
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open JointGeometry.EMSpaces.Specs
open JointGeometry.EM.Specs
open JointGeometry.Homology.Specs
open JointGeometry.EMSpaces (SimplicialCocycle cocycleSpace realizedCocycleModel)
open scoped Simplicial
open scoped unitInterval Topology.Homotopy

universe u

namespace JointGeometry.EM.CharacteristicTwo

open private pullback_comp_apply pullback_id_apply precomposeBased postcomposeBased
  basedHomotopyInverse
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

open P202Specs.Topology P202.Topology in
private theorem weakEquivalence_of_basedInverse {X Y : BasedSpace.{u}}
    {f : BasedMap X Y} (hf : HasBasedInverse f) : IsWeakHomotopyEquivalence f.hom := by
  obtain ⟨g, hleft, hright⟩ := hf
  have hl := (weakHomotopyEquivalence_homotopic_iff hleft.homotopic).mpr
    (homeomorph_weakHomotopyEquivalence (Homeomorph.refl X))
  have hr := (weakHomotopyEquivalence_homotopic_iff hright.homotopic).mpr
    (homeomorph_weakHomotopyEquivalence (Homeomorph.refl Y))
  constructor
  · have hgf := hl.1
    have hfg := hr.1
    change Function.Bijective (componentMap (g.hom.comp f.hom)) at hgf
    change Function.Bijective (componentMap (f.hom.comp g.hom)) at hfg
    rw [componentMap_comp] at hgf hfg
    exact hgf.of_comp_left (Function.Injective.of_comp hfg.injective)
  · intro n x
    let f₀ : PointedMap X Y x (f x) := ⟨f.hom, rfl⟩
    let g₀ : PointedMap Y X (f x) (g (f x)) := ⟨g.hom, rfl⟩
    let f₁ : PointedMap X Y (g (f x)) (f (g (f x))) := ⟨f.hom, rfl⟩
    have hgf : Function.Bijective (higherInduced n (g₀.comp f₀)) := hl.2 n x
    have hfg : Function.Bijective (higherInduced n (f₁.comp g₀)) := hr.2 n (f x)
    rw [higherInduced_comp, MonoidHom.coe_comp] at hgf hfg
    exact hgf.of_comp_left (Function.Injective.of_comp hfg.injective)

private theorem isOmega (D : Family.{u}) :
    JointGeometry.CWReplacement.Specs.IsOmegaSpectrum (spectrum D).obj := by
  intro n
  have eq : JointGeometry.CWReplacement.Specs.adjoint (D.sigma n) =
      loopAdjoint (D.sigma n) := by
    apply BasedMap.ext
    intro x
    apply Path.ext
    funext t
    rfl
  change P202Specs.Topology.IsWeakHomotopyEquivalence
    (JointGeometry.CWReplacement.Specs.adjoint (D.sigma n)).hom
  rw [eq]
  exact weakEquivalence_of_basedInverse (D.loopEquiv n)

private abbrev coefficientSpace := JointGeometry.EMSpaces.zeroModel.{u}

private theorem coefficient_eq_zero_or_one (x : F₂) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private def evaluateOne : basedHomotopyClasses coefficientSpace.toBasedSpace
    coefficientSpace.toBasedSpace → F₂ := by
  letI : DiscreteTopology coefficientSpace.toBasedSpace := discreteTopology_bot _
  refine Quotient.lift (fun f => (show ULift.{u} F₂ from f (ULift.up 1)).down) ?_
  intro f g h
  obtain ⟨H⟩ := h
  have he : H (0, (ULift.up 1 : coefficientSpace.toBasedSpace)) =
      H (1, (ULift.up 1 : coefficientSpace.toBasedSpace)) :=
    PreconnectedSpace.constant inferInstance
      (H.continuous.comp (continuous_id.prodMk continuous_const))
  exact congrArg ULift.down ((H.apply_zero _).symm.trans (he.trans (H.apply_one _)))

private theorem evaluateOne_injective : Function.Injective evaluateOne.{u} := by
  intro a b
  refine Quotient.inductionOn₂ a b (fun f g h => ?_)
  apply congrArg (Quotient.mk _)
  apply BasedMap.ext
  intro x
  obtain ⟨r⟩ := (show ULift.{u} F₂ from x)
  rcases coefficient_eq_zero_or_one r with rfl | rfl
  · exact f.point_eq.trans g.point_eq.symm
  · exact ULift.ext h

private abbrev SphereMaps (D : Family.{u}) :=
  stableLocalization.obj (convenientSuspensionSpectrum coefficientSpace) ⟶
    stableLocalization.obj (spectrum D)

/-- In the stable category the group of maps from the free spectrum on the
pointed two-element space into this Eilenberg–Mac Lane spectrum has exponent
dividing two. -/
theorem two_nsmul_from_sphere [Preadditive stableCategory.{u}] (D : Family.{u})
    (f : SphereMaps D) :
    (2 : ℕ) • f = 0 := by
  obtain ⟨a, _⟩ := JointGeometry.StableModels.suspensionSpectrumAdjunctionOmega
    coefficientSpace (spectrum D) (isOmega D)
  obtain ⟨b, _⟩ := D.represents 0 coefficientSpace
  obtain ⟨c, _⟩ := JointGeometry.EMSpaces.zeroModel_represents.{u} coefficientSpace
  let e : SphereMaps D ≃ _ := a.symm.trans (b.trans c.symm)
  let eval := evaluateOne ∘ e
  have hi : Function.Injective eval := evaluateOne_injective.comp e.injective
  letI : Finite (SphereMaps D) :=
    Finite.of_injective eval hi
  have hc := Nat.card_le_card_of_injective eval hi
  rw [Nat.card_eq_fintype_card (α := F₂), ZMod.card] at hc
  have hp := Nat.card_pos (α := SphereMaps D)
  have hd : Nat.card (SphereMaps D) ∣ 2 := by
    interval_cases hn : Nat.card (SphereMaps D) <;> decide
  obtain ⟨k, hk⟩ := hd
  rw [hk, mul_comm, mul_nsmul, card_nsmul_eq_zero']

/-- An injective restriction from stable endomorphisms to the sphere test
group suffices to establish the characteristic-two identity. -/
theorem twoId_of_sphere_detection [Preadditive stableCategory.{u}] (D : Family.{u})
    (a : SphereMaps D)
    (detect : Function.Injective (fun f : stableLocalization.obj (spectrum D) ⟶ stableLocalization.obj (spectrum D) => a ≫ f)) :
    (2 : ℕ) • 𝟙 (stableLocalization.obj (spectrum D)) = 0 := by
  apply detect
  change a ≫ ((2 : ℕ) • 𝟙 _) = a ≫ 0
  rw [Preadditive.comp_nsmul, Category.comp_id, CategoryTheory.Limits.comp_zero]
  exact two_nsmul_from_sphere D a

open private realizationCohomologyIso cochainCohomologyClass
  cochainCohomologyClass_surjective pullback_homotopic
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

private theorem representatives_equivalent {n : ℕ} {X Y : BasedCW.{u}}
    {x : reducedHC F₂ X.space n} {y : reducedHC F₂ Y.space n}
    (hx : Represents n X x) (hy : Represents n Y y) :
    ∃ f : BasedMap X.toBasedSpace Y.toBasedSpace, HasBasedInverse f := by
  obtain ⟨ex, hex⟩ := hx Y
  obtain ⟨ey, hey⟩ := hy X
  obtain ⟨a, ha⟩ := ey.surjective x
  obtain ⟨b, hb⟩ := ex.surjective y
  obtain ⟨f, rfl⟩ := Quotient.exists_rep a
  obtain ⟨g, rfl⟩ := Quotient.exists_rep b
  rw [hey] at ha
  rw [hex] at hb
  obtain ⟨ex', hex'⟩ := hx X
  obtain ⟨ey', hey'⟩ := hy Y
  refine ⟨f, g, Quotient.exact (ex'.injective ?_), Quotient.exact (ey'.injective ?_)⟩
  · rw [hex', hex', pullback_comp_apply, hb, ha, pullback_id_apply]
  · rw [hey', hey', pullback_comp_apply, ha, hb, pullback_id_apply]

private theorem pullback_bijective_of_basedInverse {X Y : BasedSpace.{u}}
    {f : BasedMap X Y} (hf : HasBasedInverse f) (q : ℤ) :
    Function.Bijective (pullback F₂ q f) := by
  obtain ⟨g, hgf, hfg⟩ := hf
  have hl : Function.LeftInverse (pullback F₂ q g) (pullback F₂ q f) := by
    intro y
    rw [← pullback_comp_apply, pullback_homotopic hfg.homotopic, pullback_id_apply]
  have hr : Function.RightInverse (pullback F₂ q g) (pullback F₂ q f) := by
    intro x
    rw [← pullback_comp_apply, pullback_homotopic hgf.homotopic, pullback_id_apply]
  exact ⟨hl.injective, hr.surjective⟩

private theorem cohomology_equiv_of_basedInverse {X Y : BasedSpace.{u}}
    {f : BasedMap X Y} (hf : HasBasedInverse f) (q : ℤ) :
    Nonempty (reducedHC F₂ Y.space q ≃ reducedHC F₂ X.space q) :=
  ⟨Equiv.ofBijective (pullback F₂ q f) (pullback_bijective_of_basedInverse hf q)⟩

open Simplicial CategoryTheory in
private theorem cocycles_below_stage_subsingleton {m n : ℕ} (hm : 0 < m) (hn : m < n) :
    Subsingleton (SimplicialCocycle (cocycleSpace.{u} n) m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let X := cocycleSpace.{u} n
  letI : Subsingleton (X _⦋d + 1⦌) := JointGeometry.EMSpaces.cocycleSpace_subsingleton hn
  refine ⟨fun a b => SimplicialCocycle.ext_cochain fun p => ?_⟩
  have hd : p ∈ X.degenerate (d + 1) := by
    have eq : p = X.σ 0 (SimplicialCocycle.zero Δ[d] n) := Subsingleton.elim _ _
    rw [eq]
    exact SSet.σ_mem_degenerate X 0 _
  exact (a.normalized p hd).trans (b.normalized p hd).symm

/-- The positive cohomology below the representing degree vanishes. -/
theorem reducedHC_subsingleton_below_stage (D : Family.{u}) {m n : ℕ}
    (hm : 0 < m) (hn : m < n) : Subsingleton (reducedHC F₂ (D.K n).space m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨f, hf⟩ := representatives_equivalent (D.represents (k + 1))
    (JointGeometry.EMSpaces.realizedCocycleModel_represents k)
  obtain ⟨e⟩ := cohomology_equiv_of_basedInverse hf (j + 1)
  letI := cocycles_below_stage_subsingleton (Nat.succ_pos j) hn
  have hs := (cochainCohomologyClass_surjective (cocycleSpace.{u} (k + 1)) j).subsingleton
  letI := hs
  let i := (realizationCohomologyIso (cocycleSpace.{u} (k + 1)) j).toLinearEquiv.toEquiv
  exact (e.symm.trans i).injective.subsingleton

/-- For a positive-degree Eilenberg–Mac Lane stage the zero-degree reduced
cohomology vanishes, since the stage is path connected. -/
theorem reducedHC_zero_subsingleton (D : Family.{u}) {n : ℕ} (hn : 0 < n) :
    Subsingleton (reducedHC F₂ (D.K n).space 0) := by
  letI : PathConnectedSpace (D.K n).toBasedSpace := (D.homotopyGroups n).2.2.1 hn
  let e := JointGeometry.EMSpaces.zeroCohomologyEquiv (D.K n).toBasedSpace
  have hs : Subsingleton {v : ZerothHomotopy (D.K n).toBasedSpace → F₂ //
      v (ZerothHomotopy.mk (D.K n).point) = 0} := by
    constructor
    intro a b
    apply Subtype.ext
    funext c
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    have he : ZerothHomotopy.mk x = ZerothHomotopy.mk (D.K n).point :=
      ZerothHomotopy.sound (PathConnectedSpace.joined x (D.K n).point).some
    rw [he, a.property, b.property]
  exact e.symm.injective.subsingleton

private abbrev topSimplex (n : ℕ) : (Δ[n] : SSet.{u}) _⦋n⦌ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 _)

private theorem evaluateTopSimplex_injective (n : ℕ) :
    Function.Injective (fun a : (cocycleSpace.{u} n) _⦋n⦌ => a.cochain (topSimplex n)) := by
  intro a b he
  apply SimplicialCocycle.ext_cochain
  intro x
  by_cases hx : x ∈ (Δ[n] : SSet.{u}).degenerate n
  · exact (a.normalized x hx).trans (b.normalized x hx).symm
  · have hn := (SSet.mem_nonDegenerate_iff_notMem_degenerate _ x).mpr hx
    rw [SSet.stdSimplex.nonDegenerate_top_dim, Set.mem_singleton_iff] at hn
    subst x
    exact he

private theorem firstCocycle_card_le_two (n : ℕ) :
    let A := SimplicialCocycle (cocycleSpace.{u} (n + 1)) (n + 1)
    Finite A ∧ Nat.card A ≤ 2 := by
  classical
  let X := cocycleSpace.{u} (n + 1)
  let z : X _⦋n + 1⦌ := SimplicialCocycle.zero Δ[n + 1] (n + 1)
  let w : X _⦋n + 1⦌ := if h : ∃ x : X _⦋n + 1⦌, x ≠ z then h.choose else z
  let eval (a : SimplicialCocycle X (n + 1)) := a.cochain w
  have hi : Function.Injective eval := by
    intro a b he
    apply SimplicialCocycle.ext_cochain
    intro x
    by_cases hx : x = z
    · have hz : X.σ 0 (SimplicialCocycle.zero Δ[n] (n + 1)) = z := rfl
      have hd : x ∈ X.degenerate (n + 1) := by
        rw [hx, ← hz]
        exact SSet.σ_mem_degenerate X 0 _
      exact (a.normalized x hd).trans (b.normalized x hd).symm
    · let h : ∃ y : X _⦋n + 1⦌, y ≠ z := ⟨x, hx⟩
      have hw : w ≠ z := by simpa only [w, dite_eq_left h] using h.choose_spec
      have atOne (y : X _⦋n + 1⦌) (hy : y ≠ z) : y.cochain (topSimplex (n + 1)) = 1 := by
        refine (coefficient_eq_zero_or_one _).resolve_left (fun hz => hy ?_)
        apply evaluateTopSimplex_injective (n + 1)
        exact hz
      have exw := evaluateTopSimplex_injective (n + 1) ((atOne x hx).trans (atOne w hw).symm)
      exact exw.symm ▸ he
  refine ⟨Finite.of_injective eval hi, ?_⟩
  simpa only [Nat.card_eq_fintype_card (α := F₂), ZMod.card] using
    Nat.card_le_card_of_injective eval hi

/-- The first positive cohomology of the representing stage has at most
two elements. The bound applies to any of the frozen representing families. -/
theorem reducedHC_first_card_le_two (D : Family.{u}) {n : ℕ} (hn : 0 < n) :
    let A := reducedHC F₂ (D.K n).space n
    Finite A ∧ Nat.card A ≤ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨f, hf⟩ := representatives_equivalent (D.represents (k + 1))
    (JointGeometry.EMSpaces.realizedCocycleModel_represents k)
  obtain ⟨e⟩ := cohomology_equiv_of_basedInverse hf (k + 1)
  let i := (realizationCohomologyIso (cocycleSpace.{u} (k + 1)) k).toLinearEquiv.toEquiv
  let e' := i.symm.trans e
  obtain ⟨hfinite, hcard⟩ := firstCocycle_card_le_two.{u} k
  letI := hfinite
  let f := e' ∘ cochainCohomologyClass (X := cocycleSpace.{u} (k + 1)) (n := k)
  have hs : Function.Surjective f :=
    e'.surjective.comp (cochainCohomologyClass_surjective _ _)
  refine ⟨Finite.of_surjective f hs, ?_⟩
  exact (Nat.card_le_card_of_surjective f hs).trans hcard

open private suspensionBasedCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW

private theorem reducedHC_nontrivial_on_a_space (D : Family.{u}) (n : ℕ) :
    ∃ X : BasedCW.{u}, Nontrivial (reducedHC F₂ X.space n) := by
  induction n with
  | zero =>
    obtain ⟨e, _⟩ := JointGeometry.EMSpaces.zeroModel_represents.{u} coefficientSpace
    refine ⟨coefficientSpace, ?_⟩
    let a : basedHomotopyClasses coefficientSpace.toBasedSpace coefficientSpace.toBasedSpace :=
      Quotient.mk _ (BasedMap.id coefficientSpace.toBasedSpace)
    let b : basedHomotopyClasses coefficientSpace.toBasedSpace coefficientSpace.toBasedSpace :=
      Quotient.mk _
      (BasedMap.const coefficientSpace.toBasedSpace coefficientSpace.toBasedSpace)
    refine ⟨⟨e a, e b, fun he => ?_⟩⟩
    have h := congrArg evaluateOne (e.injective he)
    exact (one_ne_zero : (1 : F₂) ≠ 0) h
  | succ n ih =>
    obtain ⟨X, ⟨a, b, hab⟩⟩ := ih
    let Y := suspensionBasedCW X
    refine ⟨Y, ?_⟩
    have hi := (D.suspensionIso X n).toLinearEquiv.injective
    have h : Nontrivial (reducedHC F₂ (suspension X.toBasedSpace).space ((n : ℤ) + 1)) :=
      ⟨⟨(D.suspensionIso X n).hom a, (D.suspensionIso X n).hom b, fun he => hab (hi he)⟩⟩
    change Nontrivial (reducedHC F₂ (suspension X.toBasedSpace).space ((n + 1 : ℕ) : ℤ))
    simpa only [Nat.cast_succ] using h

private theorem universal_ne_zero (D : Family.{u}) (n : ℕ) : D.universal n ≠ 0 := by
  intro h
  obtain ⟨X, hn⟩ := reducedHC_nontrivial_on_a_space D n
  letI := hn
  obtain ⟨e, he⟩ := D.represents n X
  obtain ⟨z, hz⟩ := exists_ne (0 : reducedHC F₂ X.space n)
  obtain ⟨a, ha⟩ := e.surjective z
  obtain ⟨a', rfl⟩ := Quotient.exists_rep a
  rw [he, h, map_zero] at ha
  exact hz ha.symm

private theorem eq_zero_or_of_card_le_two {A : Type*} [Zero A] [Finite A]
    (h : Nat.card A ≤ 2) {a : A} (ha : a ≠ 0) (x : A) : x = 0 ∨ x = a := by
  letI := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at h
  by_contra! hx
  exact (not_lt_of_ge h) (Fintype.two_lt_card_iff.mpr ⟨x, a, 0, hx.2, hx.1, ha⟩)

/-- Suspension followed by the structure map detects cohomology classes in
the first nonzero degree at a single representing stage. -/
theorem structure_pullback_injective (D : Family.{u}) (n : ℕ) :
    Function.Injective (pullback F₂ (n + 1 : ℤ) (D.sigma n)) := by
  obtain ⟨hfinite, hcard⟩ := reducedHC_first_card_le_two D (Nat.succ_pos n)
  simp only [Nat.cast_succ] at hfinite hcard
  letI := hfinite
  let p := pullback F₂ (n + 1 : ℤ) (D.sigma n)
  have hc (x) : x = 0 ∨ x = D.universal (n + 1) :=
    eq_zero_or_of_card_le_two hcard (universal_ne_zero D (n + 1)) x
  have hn : p (D.universal (n + 1)) ≠ 0 := by
    rw [D.universalSuspension]
    intro he
    apply universal_ne_zero D n
    apply (D.suspensionIso (D.K n) n).toLinearEquiv.injective
    simpa using he
  intro x y h
  change p x = p y at h
  rcases hc x with rfl | rfl <;> rcases hc y with rfl | rfl
  · rfl
  · exact False.elim (hn (h.symm.trans p.hom.map_zero))
  · exact False.elim (hn (h.trans p.hom.map_zero))
  · rfl

open private extendSuspensionHomotopy from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

private theorem suspension_basedInverse {X Y : BasedSpace.{u}} {f : BasedMap X Y}
    (hf : HasBasedInverse f) : HasBasedInverse (suspMap f) := by
  obtain ⟨g, hgf, hfg⟩ := hf
  have sid (Z : BasedSpace.{u}) :
      suspMap (BasedMap.id Z) = BasedMap.id (suspension Z) := by
    apply BasedMap.ext
    intro x
    exact Quot.inductionOn x (fun _ => rfl)
  have sc {A B C : BasedSpace.{u}} (a : BasedMap A B) (b : BasedMap B C) :
      suspMap (b.comp a) = (suspMap b).comp (suspMap a) := by
    apply BasedMap.ext
    intro x
    exact Quot.inductionOn x (fun _ => rfl)
  refine ⟨suspMap g, ?_, ?_⟩
  · obtain ⟨H⟩ := hgf
    have h := extendSuspensionHomotopy H (BasedMap.id _)
    change (suspMap (g.comp f)).hom.HomotopyRel (suspMap (BasedMap.id X)).hom _ at h
    rw [sc, sid] at h
    exact ⟨h⟩
  · obtain ⟨H⟩ := hfg
    have h := extendSuspensionHomotopy H (BasedMap.id _)
    change (suspMap (f.comp g)).hom.HomotopyRel (suspMap (BasedMap.id Y)).hom _ at h
    rw [sc, sid] at h
    exact ⟨h⟩

private theorem commutes_on_suspension {E F : Spectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    (f.level (n + 1)).comp (E.structureMap n) =
      (F.structureMap n).comp (suspMap (f.level n)) := by
  apply BasedMap.ext
  intro x
  refine Quot.inductionOn x (fun p => ?_)
  exact f.commute n p.1 p.2

/-- Single-stage detection descends along a strict levelwise based homotopy
equivalence into the specified Eilenberg–Mac Lane spectrum. -/
theorem structure_pullback_injective_of_comparison
    {E : Spectrum.{u}} (D : Family.{u}) (r : E ⟶ (spectrum D).obj)
    (hr : ∀ n, HasBasedInverse (r.level n)) (n : ℕ) :
    Function.Injective (pullback F₂ (n + 1 : ℤ) (E.structureMap n)) := by
  intro x y h
  let p := pullback F₂ (n + 1 : ℤ) (r.level (n + 1))
  have hp : Function.Bijective p := pullback_bijective_of_basedInverse (hr (n + 1)) _
  obtain ⟨a, rfl⟩ := hp.surjective x
  obtain ⟨b, rfl⟩ := hp.surjective y
  apply congrArg (fun z => p z)
  apply structure_pullback_injective D n
  apply (pullback_bijective_of_basedInverse (suspension_basedInverse (hr n)) (n + 1 : ℤ)).injective
  change pullback F₂ _ (E.structureMap n) (pullback F₂ _ (r.level (n + 1)) a) =
    pullback F₂ _ (E.structureMap n) (pullback F₂ _ (r.level (n + 1)) b) at h
  rw [← pullback_comp_apply, ← pullback_comp_apply, commutes_on_suspension] at h
  simp only [pullback_comp_apply] at h
  exact h

private def basedMapOfHomeomorph {X Y : BasedSpace.{u}} (e : X ≃ₜ Y)
    (h : e X.point = Y.point) : BasedMap X Y := ⟨⟨e, e.continuous⟩, h⟩

private theorem basedInverse_of_weak_equivalence_from_cw
    {X : BasedSpace.{u}} {Y : BasedCW.{u}} (f : BasedMap X Y.toBasedSpace)
    (hf : P202Specs.Topology.IsWeakHomotopyEquivalence f.hom)
    (hX : ∃ C : BasedCW.{u}, ∃ e : C.toBasedSpace ≃ₜ X, e C.point = X.point) :
    HasBasedInverse f := by
  obtain ⟨C, e, he⟩ := hX
  let a := basedMapOfHomeomorph e he
  let b := basedMapOfHomeomorph e.symm (e.symm_apply_eq.mpr he.symm)
  let CC := JointGeometry.SpaceCofibers.basedCellular C
  let CY := JointGeometry.SpaceCofibers.basedCellular Y
  letI : P202.Cellular.CWStructure C.toBasedSpace := CC.cellular
  letI : P202.Cellular.CWStructure Y.toBasedSpace := CY.cellular
  have hw := P202.Topology.weakHomotopyEquivalence_comp a.hom f.hom
    (P202.Topology.homeomorph_weakHomotopyEquivalence e) hf
  have h := @basedHomotopyInverse C.toBasedSpace Y.toBasedSpace CC.cellular CY.cellular
    CC.vertex CY.vertex (f.comp a)
    (P202.Topology.whitehead (f.comp a).hom hw)
  obtain ⟨g, hg, hk⟩ := h
  refine ⟨a.comp g, ?_, ?_⟩
  · have h := postcomposeBased (precomposeBased hg b) a
    have hleft : a.comp (((g.comp (f.comp a)).comp b)) = (a.comp g).comp f :=
      BasedMap.ext (fun x => congrArg (fun z => a (g (f z))) (e.apply_symm_apply x))
    have hright : a.comp ((BasedMap.id C.toBasedSpace).comp b) = BasedMap.id X :=
      BasedMap.ext e.apply_symm_apply
    change (a.comp ((g.comp (f.comp a)).comp b)).hom.HomotopicRel
      (a.comp ((BasedMap.id C.toBasedSpace).comp b)).hom {X.point} at h
    rw [hleft, hright] at h
    exact h
  · exact hk

open JointGeometry.CWReplacement.Specs in
/-- Choose a stable CW replacement whose level comparisons with the
representing spectrum are based homotopy equivalences. -/
theorem exists_cwComparison (D : Family.{u}) :
    ∃ (C : ConvenientSpectrum.{u}) (r : C ⟶ spectrum D),
      HasCWStructure C.obj ∧ convenientStableEquivalence r ∧
      (∀ n, HasBasedInverse (r.hom.level n)) := by
  obtain ⟨C, r, hC, hweak, hstable⟩ := JointGeometry.CWReplacement.cwReplacement (spectrum D)
  refine ⟨C, r, hC, hstable, fun n => ?_⟩
  obtain ⟨X, e, he, _, _⟩ := hC
  exact basedInverse_of_weak_equivalence_from_cw (Y := D.K n)
    (r.hom.level n) (hweak n) ⟨X n, e n, he n⟩

private theorem homotopic_of_pullback_universal_eq (D : Family.{u}) (n : ℕ)
    {X : BasedSpace.{u}} (hX : ∃ C : BasedCW.{u}, ∃ e : C.toBasedSpace ≃ₜ X, e C.point = X.point)
    {f g : BasedMap X (D.K n).toBasedSpace}
    (h : pullback F₂ n f (D.universal n) = pullback F₂ n g (D.universal n)) :
    f.hom.HomotopicRel g.hom {X.point} := by
  obtain ⟨C, e, he⟩ := hX
  let a := basedMapOfHomeomorph e he
  let b := basedMapOfHomeomorph e.symm (e.symm_apply_eq.mpr he.symm)
  obtain ⟨v, hv⟩ := D.represents n C
  have h' : (f.comp a).hom.HomotopicRel (g.comp a).hom {C.point} := by
    apply Quotient.exact (v.injective ?_)
    rw [hv, hv, pullback_comp_apply, pullback_comp_apply, h]
  have hf : (f.comp a).comp b = f := BasedMap.ext (fun x => congrArg f (e.apply_symm_apply x))
  have hg : (g.comp a).comp b = g := BasedMap.ext (fun x => congrArg g (e.apply_symm_apply x))
  have hh := precomposeBased h' b
  rw [hf, hg] at hh
  exact hh

/-- Two strict maps from a levelwise CW model of the representing spectrum
are homotopic at every level if their zeroth levels are based homotopic. -/
theorem level_homotopies_of_level_zero
    {E : Spectrum.{u}} (D : Family.{u}) (r f g : E ⟶ (spectrum D).obj)
    (hr : ∀ n, HasBasedInverse (r.level n))
    (hCW : ∀ n, ∃ C : BasedCW.{u}, ∃ e : C.toBasedSpace ≃ₜ E.stage n, e C.point = (E.stage n).point)
    (h₀ : (f.level 0).hom.HomotopicRel (g.level 0).hom {(E.stage 0).point}) :
    ∀ n, (f.level n).hom.HomotopicRel (g.level n).hom {(E.stage n).point} := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih =>
    apply homotopic_of_pullback_universal_eq D (n + 1) (hCW (n + 1))
    apply structure_pullback_injective_of_comparison D r hr n
    change pullback F₂ (n + 1 : ℤ) (E.structureMap n)
        (pullback F₂ (n + 1 : ℤ) (f.level (n + 1)) (D.universal (n + 1))) =
      pullback F₂ (n + 1 : ℤ) (E.structureMap n)
        (pullback F₂ (n + 1 : ℤ) (g.level (n + 1)) (D.universal (n + 1)))
    let k : ℤ := (n : ℤ) + 1
    let ev (m : BasedMap (suspension (E.stage n)) (D.K (n + 1)).toBasedSpace) :=
      pullback F₂ k m (D.universal (n + 1))
    have hf := (pullback_comp_apply (E.structureMap n) (f.level (n + 1)) k
      (D.universal (n + 1))).symm.trans (congrArg ev (commutes_on_suspension f n))
    have hg := (pullback_comp_apply (E.structureMap n) (g.level (n + 1)) k
      (D.universal (n + 1))).symm.trans (congrArg ev (commutes_on_suspension g n))
    obtain ⟨H⟩ := ih
    have he := congrArg (fun m => m (D.universal (n + 1)))
      (pullback_homotopic ⟨(extendSuspensionHomotopy H (D.sigma n)).toHomotopy⟩ k)
    exact hf.trans (he.trans hg.symm)

/-- For a levelwise CW model of a representing stage the group of classes
from its double suspension to the next representing stage is trivial. -/
theorem double_suspension_classes_subsingleton (D : Family.{u}) (n : ℕ) (X : BasedCW.{u})
    {r : BasedMap X.toBasedSpace (D.K n).toBasedSpace} (hr : HasBasedInverse r) :
    Subsingleton (basedHomotopyClasses (suspension (suspension X.toBasedSpace))
      (D.K (n + 1)).toBasedSpace) := by
  let Y := suspensionBasedCW X
  let Z := suspensionBasedCW Y
  let q : ℤ := (n : ℤ) - 1
  have hq : q + 1 + 1 = (n + 1 : ℕ) := by dsimp [q]; omega
  have hn : Subsingleton (reducedHC F₂ (D.K n).space q) := by
    rcases n with _ | n
    · letI : Nonempty (D.K 0).space := ⟨(D.K 0).point⟩
      exact ModuleCat.subsingleton_of_isZero
        (P202.AlexanderDuality.reducedCohomology_negative F₂ (D.K 0).space q (by decide))
    · rcases n with _ | n
      · exact reducedHC_zero_subsingleton D (n := 1) (by decide)
      · have he : q = (n + 1 : ℕ) := by dsimp [q]; omega
        rw [he]
        exact reducedHC_subsingleton_below_stage D (Nat.succ_pos n) (Nat.lt_succ_self (n + 1))
  letI := hn
  obtain ⟨e⟩ := cohomology_equiv_of_basedInverse hr q
  letI := e.symm.injective.subsingleton
  let s := (D.suspensionIso X q).toLinearEquiv.toEquiv
  let t := (D.suspensionIso Y (q + 1)).toLinearEquiv.toEquiv
  have hs : Subsingleton (reducedHC F₂ Z.space (q + 1 + 1)) :=
    (s.trans t).symm.injective.subsingleton
  rw [hq] at hs
  letI := hs
  obtain ⟨a, _⟩ := D.represents (n + 1) Z
  exact a.injective.subsingleton

open JointGeometry.CWReplacement.Specs JointGeometry.StableModels.Specs in
private theorem sphere_detection_of_rectification (D : Family.{u})
    (rectify : ∀ (C : ConvenientSpectrum.{u}) (r f g : C ⟶ spectrum D),
      HasCWStructure C.obj → (∀ n, HasBasedInverse (r.hom.level n)) →
      (∀ n, (f.hom.level n).hom.HomotopicRel (g.hom.level n).hom {(C.obj.stage n).point}) →
      Nonempty (SpectrumHomotopy f.hom g.hom)) :
    ∃ a : SphereMaps D, Function.Injective (fun b : stableLocalization.obj (spectrum D) ⟶
      stableLocalization.obj (spectrum D) => a ≫ b) := by
  obtain ⟨C, r, hC, hr, hi⟩ := exists_cwComparison D
  obtain ⟨e, he⟩ := (D.homotopyGroups 0).2.2.2 rfl
  let v : BasedMap coefficientSpace.toBasedSpace (D.K 0).toBasedSpace :=
    basedMapOfHomeomorph e.symm (e.symm_apply_eq.mpr he.symm)
  obtain ⟨t, htr, _⟩ := hi 0
  let s₀ := t.comp v
  let s : convenientSuspensionSpectrum coefficientSpace ⟶ C :=
    ⟨suspensionSpectrumExtension s₀⟩
  let L := stableLocalization.{u}
  let a : SphereMaps D := L.map (s ≫ r)
  refine ⟨a, ?_⟩
  intro b c h
  obtain ⟨rep, compare⟩ := JointGeometry.StableModels.cwOmegaMaps C (spectrum D) hC (isOmega D)
  obtain ⟨f, hf⟩ := rep (L.map r ≫ b)
  obtain ⟨g, hg⟩ := rep (L.map r ≫ c)
  change L.map f = L.map r ≫ b at hf
  change L.map g = L.map r ≫ c at hg
  have hsg : L.map (s ≫ f) = L.map (s ≫ g) := by
    rw [L.map_comp, L.map_comp, hf, hg, ← Category.assoc, ← Category.assoc, ← L.map_comp]
    exact h
  obtain ⟨z, hz⟩ := JointGeometry.StableModels.suspensionSpectrumAdjunctionOmega
    coefficientSpace (spectrum D) (isOmega D)
  have hlevel : ((f.hom.level 0).comp s₀).hom.HomotopicRel
      ((g.hom.level 0).comp s₀).hom {coefficientSpace.point} := by
    apply Quotient.exact (z.injective ?_)
    rw [hz, hz]
    have hs₁ : (⟨suspensionSpectrumExtension ((f.hom.level 0).comp s₀)⟩ :
        convenientSuspensionSpectrum coefficientSpace ⟶ spectrum D) = s ≫ f := by
      apply ObjectProperty.hom_ext convenientStages
      exact JointGeometry.StableModels.extension_of_level_zero (s.hom ≫ f.hom)
    have hs₂ : (⟨suspensionSpectrumExtension ((g.hom.level 0).comp s₀)⟩ :
        convenientSuspensionSpectrum coefficientSpace ⟶ spectrum D) = s ≫ g := by
      apply ObjectProperty.hom_ext convenientStages
      exact JointGeometry.StableModels.extension_of_level_zero (s.hom ≫ g.hom)
    rw [hs₁, hs₂]
    exact hsg
  have h₀ : (f.hom.level 0).hom.HomotopicRel (g.hom.level 0).hom {(C.obj.stage 0).point} := by
    let w := (basedMapOfHomeomorph e he).comp (r.hom.level 0)
    have hsw : s₀.comp w = t.comp (r.hom.level 0) := by
      exact BasedMap.ext (fun x => congrArg t (e.symm_apply_apply (r.hom.level 0 x)))
    have hsi : (s₀.comp w).hom.HomotopicRel (BasedMap.id _).hom {(C.obj.stage 0).point} := hsw ▸ htr
    have hmid := precomposeBased hlevel w
    have hleft := postcomposeBased hsi (f.hom.level 0)
    have hright := postcomposeBased hsi (g.hom.level 0)
    exact hleft.symm.trans (hmid.trans hright)
  have hlev (n : ℕ) := level_homotopies_of_level_zero D r.hom f.hom g.hom hi
    (by obtain ⟨X, p, hp, _, _⟩ := hC; exact fun k => ⟨X k, p k, hp k⟩) h₀ n
  have heq := (compare f g).2 (rectify C r f g hC hi hlev)
  change L.map f = L.map g at heq
  rw [hf, hg] at heq
  haveI : IsIso (L.map r) := MorphismProperty.Q_inverts _ r hr
  exact (cancel_epi (L.map r)).mp heq

open private probeEval probeEval_quotient from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

/-- Compact-open families with locally compact parameter can be evaluated
jointly on a compactly generated source. -/
theorem continuous_family_eval {T X Y : Type*}
    [TopologicalSpace T] [LocallyCompactSpace T] [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] [TopologicalSpace Y]
    (F : C(T, C(X, Y))) : Continuous (fun p : T × X => F p.1 p.2) := by
  apply (probeEval_quotient X).continuous_lift_prod_right
  refine (continuous_sigma (f := fun p : Σ i : (Σ K : CompHaus.{u}, C(K, X)), i.1 × T =>
    F p.2.2 (probeEval X p.1 p.2.1)) fun i => ?_).comp
      ((Homeomorph.prodComm T _).trans Homeomorph.sigmaProdDistrib).continuous
  let G : C(T, C(i.1, Y)) :=
    ⟨fun t => (F t).comp i.2, (ContinuousMap.continuous_precomp i.2).comp F.continuous⟩
  exact (ContinuousMap.continuous_uncurry_of_continuous G).comp continuous_swap

/-- Compact-open based mapping space. -/
abbrev BasedMappingSpace (X Y : BasedSpace.{u}) :=
  { f : C(X, Y) // f X.point = Y.point }

def basedMappingSpacePoint (X Y : BasedSpace.{u}) : BasedMappingSpace X Y :=
  ⟨ContinuousMap.const X Y.point, rfl⟩

/-- Collapse the two ends and the basepoint track of a loop of based maps. -/
private def suspensionMapOfLoop {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    (p : Path (basedMappingSpacePoint X Y) (basedMappingSpacePoint X Y)) :
    BasedMap (suspension X) Y := by
  let F : C(I, C(X, Y)) := ⟨fun t => (p t).val, continuous_subtype_val.comp p.continuous⟩
  refine suspDesc ⟨fun a => (p a.1).val a.2, continuous_family_eval F⟩ ?_
  rintro ⟨t, x⟩ (ht | ht | hx)
  · change t = 0 at ht
    subst t
    exact congrArg (fun f : BasedMappingSpace X Y => f.val x) p.source
  · change t = 1 at ht
    subst t
    exact congrArg (fun f : BasedMappingSpace X Y => f.val x) p.target
  · change x = X.point at hx
    subst x
    exact (p t).property

/-- The triviality of suspension classes makes loops at the constant based
map nullhomotopic. -/
theorem basedMappingSpace_loop_null {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    (h : Subsingleton (basedHomotopyClasses (suspension X) Y))
    (p : Path (basedMappingSpacePoint X Y) (basedMappingSpacePoint X Y)) :
    p.Homotopic (Path.refl (basedMappingSpacePoint X Y)) := by
  let f := suspensionMapOfLoop p
  let c := BasedMap.const (suspension X) Y
  have hfc : f.hom.HomotopicRel c.hom {(suspension X).point} :=
    Quotient.exact (h.elim ⟦f⟧ ⟦c⟧)
  obtain ⟨H⟩ := hfc
  let F : C((I × I) × X, Y) :=
    ⟨fun a => H (a.1.1, suspMk X a.1.2 a.2),
      H.continuous.comp (continuous_fst.fst.prodMk
        ((continuous_suspMk X).comp (continuous_fst.snd.prodMk continuous_snd)))⟩
  have base (a : I × I) : F.curry a X.point = Y.point := by
    change H (a.1, suspMk X a.2 X.point) = _
    rw [suspMk_eq_point (Or.inr (Or.inr rfl))]
    exact (H.eq_fst _ (Set.mem_singleton _)).trans f.point_eq
  refine ⟨{
    toFun := fun a => ⟨F.curry a, base a⟩
    continuous_toFun := F.curry.continuous.subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    apply Subtype.ext
    ext x
    exact H.apply_zero (suspMk X t x)
  · intro t
    apply Subtype.ext
    ext x
    exact H.apply_one (suspMk X t x)
  · intro s t ht
    apply Subtype.ext
    ext x
    change H (s, suspMk X t x) = (p t).val x
    have hpoint : suspMk X t x = (suspension X).point := by
      rcases ht with ht | ht
      · exact suspMk_eq_point (Or.inl ht)
      · exact suspMk_eq_point (Or.inr (Or.inl ht))
    rw [hpoint]
    exact (H.eq_fst s (Set.mem_singleton _)).trans
      ((congrArg f hpoint).symm)


private abbrev MappingLoops (X Y : BasedSpace.{u}) :=
  Path (basedMappingSpacePoint X Y) (basedMappingSpacePoint X Y)

/-- Adjoint a jointly continuous family on a reduced suspension, with no topology
assumption on the family parameter. -/
private def loopFamilyOfSuspension {T : Type*} [TopologicalSpace T]
    {X Y : BasedSpace.{u}} (F : C(T × suspension X, Y))
    (hF : ∀ t, F (t, (suspension X).point) = Y.point) :
    C(T, MappingLoops X Y) := by
  let G : C((T × I) × X, Y) := ⟨fun p => F (p.1.1, suspMk X p.1.2 p.2),
    F.continuous.comp (continuous_fst.fst.prodMk
      ((continuous_suspMk X).comp (continuous_fst.snd.prodMk continuous_snd)))⟩
  have hp (p : T × I) : G.curry p X.point = Y.point := by
    change F (p.1, suspMk X p.2 X.point) = _
    rw [suspMk_eq_point (Or.inr (Or.inr rfl))]
    exact hF _
  let B : C(T × I, BasedMappingSpace X Y) :=
    ⟨fun p => ⟨G.curry p, hp p⟩, G.curry.continuous.subtype_mk _⟩
  refine ⟨fun t => {
    toFun := fun s => B (t, s)
    continuous_toFun := B.continuous.comp (continuous_const.prodMk continuous_id)
    source' := ?_
    target' := ?_ }, Path.continuous_uncurry_iff.mp B.continuous⟩
  · apply Subtype.ext
    ext x
    change F (t, suspMk X 0 x) = Y.point
    rw [suspMk_eq_point (Or.inl rfl)]
    exact hF _
  · apply Subtype.ext
    ext x
    change F (t, suspMk X 1 x) = Y.point
    rw [suspMk_eq_point (Or.inr (Or.inl rfl))]
    exact hF _

private def suspensionOfLoopFamily {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X] (F : C(T, MappingLoops X Y)) :
    C(T × suspension X, Y) := by
  have hc : Continuous (fun p : T × I => F p.1 p.2) :=
    Path.continuous_uncurry_iff.mpr F.continuous
  let G : C(T × I, C(X, Y)) := ⟨fun p => (F p.1 p.2).val, continuous_subtype_val.comp hc⟩
  refine ⟨fun p => suspensionMapOfLoop (F p.1) p.2, ?_⟩
  apply (isQuotientMap_quot_mk (r := collapseRel
    (fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point))).continuous_lift_prod_right
  exact (continuous_family_eval G).comp
    ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)

private theorem mappingLoops_refl_null {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    (h : Subsingleton (basedHomotopyClasses (suspension (suspension X)) Y))
    (p : Path (Path.refl (basedMappingSpacePoint X Y)) (Path.refl (basedMappingSpacePoint X Y))) :
    p.Homotopic (Path.refl (Path.refl (basedMappingSpacePoint X Y))) := by
  let F := suspensionOfLoopFamily p.toContinuousMap
  have hend (t : I) (ht : t = 0 ∨ t = 1) (z : suspension X) : F (t, z) = Y.point := by
    change suspensionMapOfLoop (p t) z = _
    rcases ht with rfl | rfl
    all_goals
      first | rw [p.source] | rw [p.target]
      induction z using Quot.ind with
      | mk a => exact rfl
  have hpoint (t : I) : F (t, (suspension X).point) = Y.point :=
    (suspensionMapOfLoop (p t)).point_eq
  let f := suspDesc F (fun a ha => by
    rcases ha with h₀ | h₁ | h₂
    · exact hend _ (Or.inl h₀) _
    · exact hend _ (Or.inr h₁) _
    · change F (a.1, a.2) = _
      rw [h₂]
      exact hpoint _)
  let c := BasedMap.const (suspension (suspension X)) Y
  obtain ⟨H⟩ : f.hom.HomotopicRel c.hom {(suspension (suspension X)).point} :=
    Quotient.exact (h.elim ⟦f⟧ ⟦c⟧)
  let J : C((I × I) × suspension X, Y) :=
    ⟨fun a => H (a.1.1, suspMk (suspension X) a.1.2 a.2),
      H.continuous.comp (continuous_fst.fst.prodMk
        ((continuous_suspMk _).comp (continuous_fst.snd.prodMk continuous_snd)))⟩
  have hb (a : I × I) : J (a, (suspension X).point) = Y.point := by
    change H (a.1, suspMk _ a.2 (suspension X).point) = _
    rw [suspMk_eq_point (Or.inr (Or.inr rfl))]
    exact (H.eq_fst _ (Set.mem_singleton _)).trans f.point_eq
  let L := loopFamilyOfSuspension J hb
  refine ⟨{
    toFun := L
    continuous_toFun := L.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    apply Path.ext
    funext s
    apply Subtype.ext
    ext x
    exact H.apply_zero (suspMk (suspension X) t (suspMk X s x))
  · intro t
    apply Path.ext
    funext s
    apply Subtype.ext
    ext x
    exact H.apply_one (suspMk (suspension X) t (suspMk X s x))
  · intro a t ht
    apply Path.ext
    funext s
    apply Subtype.ext
    ext x
    change H (a, suspMk (suspension X) t (suspMk X s x)) = (p t s).val x
    have he : suspMk (suspension X) t (suspMk X s x) =
        (suspension (suspension X)).point :=
      suspMk_eq_point (ht.elim Or.inl (fun ht => Or.inr (Or.inl ht)))
    rw [he]
    exact (H.eq_fst a (Set.mem_singleton _)).trans ((congrArg f he).symm)


open private translateLoop translateLoop_weak from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.QuillenLocalization

open KTheoryFoundations.TopologyModelSpec in
private theorem loop_space_paths_homotopic {M : Type u} [TopologicalSpace M] {m : M}
    (h : ∀ p : Path (Path.refl m) (Path.refl m), p.Homotopic (Path.refl (Path.refl m)))
    {a b : Path m m} (p q : Path a b) : p.Homotopic q := by
  let e := Path.refl m
  have he : Subsingleton (FundamentalGroup (Path m m) e) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective x.toPath
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective y.toPath
    change FundamentalGroup.fromPath x.toPath = FundamentalGroup.fromPath y.toPath
    rw [← hp, ← hq, Path.Homotopic.Quotient.eq.mpr ((h p).trans (h q).symm)]
  letI := he
  letI : Subsingleton (PiSucc 0 e) := (piOneIso e).injective.subsingleton
  let j := translateLoop a
  have hj := (translateLoop_weak a).2 0 e
  letI : Subsingleton (PiSucc 0 (j e)) := hj.surjective.subsingleton
  letI : Subsingleton (FundamentalGroup (Path m m) (j e)) := (piOneIso (j e)).surjective.subsingleton
  let d : Path (j e) a :=
    ⟨⟨(Path.Homotopy.transRefl a).eval,
      Path.continuous_uncurry_iff.mp (Path.Homotopy.transRefl a).continuous⟩,
      Path.Homotopy.eval_zero _, Path.Homotopy.eval_one _⟩
  have ha := (FundamentalGroup.fundamentalGroupMulEquivOfPath d).surjective.subsingleton
  have hl : Path.Homotopic.Quotient.mk (p.trans q.symm) =
      Path.Homotopic.Quotient.refl a :=
    congrArg FundamentalGroup.toPath (ha.elim
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q.symm))) 1)
  apply Path.Homotopic.Quotient.eq.mp
  have hk := congrArg (fun k => Path.Homotopic.Quotient.trans k
    (Path.Homotopic.Quotient.mk q)) hl
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.mk_symm] using hk


private theorem suspension_tracks_compare {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    (h : Subsingleton (basedHomotopyClasses (suspension (suspension X)) Y))
    (U V : C(I × suspension X, Y))
    (hU : ∀ t, U (t, (suspension X).point) = Y.point)
    (hV : ∀ t, V (t, (suspension X).point) = Y.point)
    (he : ∀ t, t = 0 ∨ t = 1 → ∀ z, U (t, z) = V (t, z)) :
    ∃ J : C((I × I) × suspension X, Y),
      (∀ t z, J ((0, t), z) = U (t, z)) ∧
      (∀ t z, J ((1, t), z) = V (t, z)) ∧
      ∀ s t, t = 0 ∨ t = 1 → ∀ z, J ((s, t), z) = U (t, z) := by
  let a := loopFamilyOfSuspension U hU
  let b := loopFamilyOfSuspension V hV
  have hab (t : I) (ht : t = 0 ∨ t = 1) : a t = b t := by
    apply Path.ext
    funext s
    apply Subtype.ext
    ext x
    exact he t ht (suspMk X s x)
  let p : Path (a 0) (a 1) := ⟨a, rfl, rfl⟩
  let q : Path (a 0) (a 1) := ⟨b, (hab 0 (Or.inl rfl)).symm, (hab 1 (Or.inr rfl)).symm⟩
  obtain ⟨H⟩ := loop_space_paths_homotopic (mappingLoops_refl_null h) p q
  let J := suspensionOfLoopFamily H.toHomotopy.toContinuousMap
  have va (t : I) (z : suspension X) : suspensionMapOfLoop (a t) z = U (t, z) := by
    induction z using Quot.ind with
    | mk w => exact rfl
  have vb (t : I) (z : suspension X) : suspensionMapOfLoop (b t) z = V (t, z) := by
    induction z using Quot.ind with
    | mk w => exact rfl
  refine ⟨J, ?_, ?_, ?_⟩
  · intro t z
    change suspensionMapOfLoop (H (0, t)) z = _
    rw [H.apply_zero]
    exact va t z
  · intro t z
    change suspensionMapOfLoop (H (1, t)) z = _
    rw [H.apply_one]
    exact vb t z
  · intro s t ht z
    change suspensionMapOfLoop (H (s, t)) z = _
    rw [H.eq_fst s ht]
    exact va t z

open P202.Cellular P202Specs.Topology.HomotopyExtension in
/-- Extend a deformation of a homotopy on a subcomplex, fixing the two end faces. -/
private theorem extend_cw_track {W : BasedCW.{u}} {Y : BasedSpace.{u}} (A : BasedPair W)
    {f g : BasedMap W.toBasedSpace Y}
    (H : f.hom.HomotopyRel g.hom {W.point})
    (J : C((I × I) × subspace A, Y))
    (h0 : ∀ t (x : subspace A), J ((0, t), x) = H (t, x.val))
    (he : ∀ s t, t = 0 ∨ t = 1 → ∀ x : subspace A, J ((s, t), x) = H (t, x.val))
    (hb : ∀ t, J ((1, t), (subspace A).point) = Y.point) :
    ∃ K : f.hom.HomotopyRel g.hom {W.point},
      ∀ t (x : subspace A), K (t, x.val) = J ((1, t), x) := by
  classical
  letI := W.cells
  letI : CWStructure W.toBasedSpace := JointGeometry.SpaceCofibers.cwStructure W
  let P := JointGeometry.SpaceCofibers.toP202Subcomplex W A.subcomplex
  have hP := JointGeometry.SpaceCofibers.toP202Subcomplex_carrier W A.subcomplex
  letI := P202.Topology.CellularApproximation.Cylinder.cylinderCWStructure W.toBasedSpace
  obtain ⟨B, hB⟩ :=
    P202.Topology.CellularApproximation.Cylinder.cylinderCW_relativeSubcomplex W.toBasedSpace P
  have memB (z : I × W.toBasedSpace) :
      z ∈ B.carrier ↔ z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ A.subcomplex := by
    rw [hB, cylinderRelativeSet, hP]
    rfl
  let F : I × B → Y := fun p =>
    if h : p.2.val.2 ∈ A.subcomplex then J ((p.1, p.2.val.1), ⟨p.2.val.2, h⟩)
    else H p.2.val
  have onEnds (p : I × B) (hp : p.2.val.1 = 0 ∨ p.2.val.1 = 1) :
      F p = H p.2.val := by
    dsimp only [F]
    split_ifs with hx
    · exact he _ _ hp ⟨_, hx⟩
    · rfl
  let ends : Set (I × B) := {p | p.2.val.1 = 0 ∨ p.2.val.1 = 1}
  let axis : Set (I × B) := {p | p.2.val.2 ∈ A.subcomplex}
  have ct : Continuous (fun p : I × B => p.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have cx : Continuous (fun p : I × B => p.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have closedEnds : IsClosed ends := (isClosed_singleton.union isClosed_singleton).preimage ct
  have closedAxis : IsClosed axis := A.subcomplex.closed.preimage cx
  have cover : ends ∪ axis = Set.univ := Set.eq_univ_of_forall fun p =>
    ((memB p.2.val).mp p.2.property).elim (fun h => Or.inl (Or.inl h))
      (fun h => h.elim (fun ht => Or.inl (Or.inr ht)) Or.inr)
  have cEnds : ContinuousOn F ends :=
    (H.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.congr onEnds
  have cAxis : ContinuousOn F axis := by
    rw [continuousOn_iff_continuous_domRestrict]
    let a : axis → subspace A := fun p => ⟨p.val.2.val.2, p.property⟩
    have ca : Continuous a := (cx.comp continuous_subtype_val).subtype_mk _
    have cj := J.continuous.comp
      (((continuous_fst.prodMk ct).comp continuous_subtype_val).prodMk ca)
    apply cj.congr
    intro p
    change J ((p.val.1, p.val.2.val.1), a p) = F p.val
    have hx : p.val.2.val.2 ∈ A.subcomplex := p.property
    dsimp only [F, a]
    rw [dite_eq_left hx]
  have cF : Continuous F :=
    continuousOn_univ.mp (cover ▸ cEnds.union_of_isClosed cAxis closedEnds closedAxis)
  let terminal : C(B, Y) := ⟨fun p => F (1, p), cF.comp (continuous_const.prodMk continuous_id)⟩
  let deformation : (H.toHomotopy.toContinuousMap.comp (subcomplexInclusion B)).Homotopy terminal :=
    { toFun := F
      continuous_toFun := cF
      map_zero_left := fun p => by
        change F (0, p) = H p.val
        dsimp only [F]
        split_ifs with hx
        · exact h0 _ ⟨_, hx⟩
        · rfl
      map_one_left := fun _ => rfl }
  obtain ⟨G, D, hD⟩ := P202.Topology.cwHomotopyExtension (I × W.toBasedSpace) Y B
    H.toHomotopy.toContinuousMap terminal deformation
  have atTerminal (z : I × W.toBasedSpace) (hz : z ∈ B.carrier) : G z = F (1, ⟨z, hz⟩) :=
    (D.apply_one z).symm.trans (hD 1 ⟨z, hz⟩)
  have hAxis (t : I) (x : subspace A) : G (t, x.val) = J ((1, t), x) :=
    (atTerminal _ ((memB _).mpr (Or.inr (Or.inr x.property)))).trans (dite_eq_left x.property)
  refine ⟨{
    toContinuousMap := G
    map_zero_left := fun x =>
      (atTerminal _ ((memB _).mpr (Or.inl rfl))).trans
        ((onEnds _ (Or.inl rfl)).trans (H.apply_zero x))
    map_one_left := fun x =>
      (atTerminal _ ((memB _).mpr (Or.inr (Or.inl rfl)))).trans
        ((onEnds _ (Or.inr rfl)).trans (H.apply_one x))
    prop' := ?_ }, hAxis⟩
  intro t x hx
  have eq : x = W.point := hx
  subst x
  exact (hAxis t (subspace A).point).trans ((hb t).trans f.point_eq.symm)


private theorem based_classes_subsingleton_of_inverse {X Z Y : BasedSpace.{u}}
    {a : BasedMap X Z} (ha : HasBasedInverse a)
    (h : Subsingleton (basedHomotopyClasses Z Y)) :
    Subsingleton (basedHomotopyClasses X Y) := by
  obtain ⟨b, hb, _⟩ := ha
  constructor
  intro x y
  refine Quotient.inductionOn₂ x y fun f g => ?_
  have hfg : (f.comp b).hom.HomotopicRel (g.comp b).hom {Z.point} :=
    Quotient.exact (h.elim ⟦f.comp b⟧ ⟦g.comp b⟧)
  have hl : ((f.comp b).comp a).hom.HomotopicRel f.hom {X.point} := postcomposeBased hb f
  have hr : ((g.comp b).comp a).hom.HomotopicRel g.hom {X.point} := postcomposeBased hb g
  exact Quotient.sound (hl.symm.trans ((precomposeBased hfg a).trans hr))

private def pullHomotopy {X Z Y : BasedSpace.{u}} {f g : BasedMap Z Y}
    (H : f.hom.HomotopyRel g.hom {Z.point}) (a : BasedMap X Z) :
    (f.comp a).hom.HomotopyRel (g.comp a).hom {X.point} where
  toHomotopy := H.toHomotopy.compContinuousMap a.hom
  prop' t x hx := H.eq_fst t (by
    rw [Set.mem_singleton_iff.mp hx]
    change a X.point ∈ _
    rw [a.point_eq]
    exact Set.mem_singleton _)

private theorem rectify_level
    {E F : Spectrum.{u}} (f g : E ⟶ F) (n : ℕ)
    [UCompactlyGeneratedSpace.{u} (E.stage n)]
    (W : BasedCW.{u}) (e : W.toBasedSpace ≃ₜ E.stage (n + 1))
    (he : e W.point = (E.stage (n + 1)).point)
    (A : BasedPair W) (j : suspension (E.stage n) ≃ₜ subspace A)
    (hj : ∀ z, E.structureMap n z = e (j z).val)
    (hs : Subsingleton (basedHomotopyClasses (suspension (suspension (E.stage n)))
      (F.stage (n + 1))))
    (H : (f.level n).hom.HomotopyRel (g.level n).hom {(E.stage n).point})
    (K : (f.level (n + 1)).hom.HomotopyRel (g.level (n + 1)).hom {(E.stage (n + 1)).point}) :
    ∃ L : (f.level (n + 1)).hom.HomotopyRel (g.level (n + 1)).hom {(E.stage (n + 1)).point},
      ∀ s t x, L (s, E.structureMap n (suspMk (E.stage n) t x)) =
        F.structureMap n (suspMk (F.stage n) t (H (s, x))) := by
  let k := E.structureMap n
  let a := basedMapOfHomeomorph e he
  let b := basedMapOfHomeomorph e.symm (e.symm_apply_eq.mpr he.symm)
  let T := extendSuspensionHomotopy H (F.structureMap n)
  let U := (K.toHomotopy.compContinuousMap k.hom).toContinuousMap
  let V := T.toHomotopy.toContinuousMap
  have hU (t : I) : U (t, (suspension (E.stage n)).point) = (F.stage (n + 1)).point := by
    change K (t, k (suspension (E.stage n)).point) = _
    rw [k.point_eq]
    exact (K.eq_fst _ (Set.mem_singleton _)).trans (f.level (n + 1)).point_eq
  have hV (t : I) : V (t, (suspension (E.stage n)).point) = (F.stage (n + 1)).point :=
    (T.eq_fst _ (Set.mem_singleton _)).trans (BasedMap.point_eq _)
  have ht (t : I) (h : t = 0 ∨ t = 1) (z : suspension (E.stage n)) : U (t, z) = V (t, z) := by
    change K (t, k z) = T (t, z)
    rcases h with rfl | rfl
    · rw [K.apply_zero, T.apply_zero]
      exact congrArg (fun m => m.hom z) (commutes_on_suspension f n)
    · rw [K.apply_one, T.apply_one]
      exact congrArg (fun m => m.hom z) (commutes_on_suspension g n)
  obtain ⟨J, hJ0, hJ1, hJe⟩ := suspension_tracks_compare hs U V hU hV ht
  let J' : C((I × I) × subspace A, F.stage (n + 1)) :=
    ⟨fun p => J (p.1, j.symm p.2),
      J.continuous.comp (continuous_fst.prodMk (j.symm.continuous.comp continuous_snd))⟩
  have hk (z : subspace A) : k (j.symm z) = e z.val :=
    (hj (j.symm z)).trans (congrArg (fun w : subspace A => e w.val) (j.apply_symm_apply z))
  have hp : j.symm (subspace A).point = (suspension (E.stage n)).point := by
    apply j.injective
    apply Subtype.ext
    rw [j.apply_symm_apply]
    apply e.injective
    exact he.trans (k.point_eq.symm.trans (hj _))
  obtain ⟨G, hG⟩ := extend_cw_track A (pullHomotopy K a) J'
    (fun t z => (hJ0 t (j.symm z)).trans (congrArg (fun x => K (t, x)) (hk z)))
    (fun s t h z => (hJe s t h (j.symm z)).trans (congrArg (fun x => K (t, x)) (hk z)))
    (fun t => by
      change J ((1, t), j.symm (subspace A).point) = _
      rw [hp, hJ1]
      exact hV t)
  have hcomp (m : BasedMap (E.stage (n + 1)) (F.stage (n + 1))) : (m.comp a).comp b = m :=
    BasedMap.ext (fun x => congrArg m (e.apply_symm_apply x))
  let L : (f.level (n + 1)).hom.HomotopyRel (g.level (n + 1)).hom {(E.stage (n + 1)).point} :=
    (pullHomotopy G b).cast (congrArg BasedMap.hom (hcomp _)) (congrArg BasedMap.hom (hcomp _))
  refine ⟨L, fun s t x => ?_⟩
  let z := suspMk (E.stage n) t x
  change G (s, e.symm (k z)) = T (s, z)
  rw [show k z = e (j z).val from hj z, e.symm_apply_apply, hG]
  change J ((1, s), j.symm (j z)) = V (s, z)
  rw [j.symm_apply_apply, hJ1]

open JointGeometry.CWReplacement.Specs JointGeometry.StableModels.Specs in
private theorem rectify_em_homotopies (D : Family.{u}) (C : ConvenientSpectrum.{u})
    (r f g : C ⟶ spectrum D)
    (hC : HasCWStructure C.obj) (hr : ∀ n, HasBasedInverse (r.hom.level n))
    (h : ∀ n, (f.hom.level n).hom.HomotopicRel (g.hom.level n).hom {(C.obj.stage n).point}) :
    Nonempty (SpectrumHomotopy f.hom g.hom) := by
  obtain ⟨X, e, he, hA, _⟩ := hC
  have step (n : ℕ) (H : (f.hom.level n).hom.HomotopyRel (g.hom.level n).hom
      {(C.obj.stage n).point}) :
      ∃ L : (f.hom.level (n + 1)).hom.HomotopyRel (g.hom.level (n + 1)).hom
          {(C.obj.stage (n + 1)).point},
        ∀ s t x, L (s, C.obj.structureMap n (suspMk (C.obj.stage n) t x)) =
          (spectrum D).obj.structureMap n
            (suspMk ((spectrum D).obj.stage n) t (H (s, x))) := by
    obtain ⟨A, j, hj⟩ := hA n
    letI : UCompactlyGeneratedSpace.{u} (C.obj.stage n) := (C.property n).1
    have hi : HasBasedInverse (BasedMap.id (D.K n).toBasedSpace) :=
      ⟨BasedMap.id _, ContinuousMap.HomotopicRel.refl _, ContinuousMap.HomotopicRel.refl _⟩
    have hs := based_classes_subsingleton_of_inverse (suspension_basedInverse
      (suspension_basedInverse (hr n))) (double_suspension_classes_subsingleton D n (D.K n) hi)
    exact rectify_level f.hom g.hom n (X (n + 1)) (e (n + 1)) (he (n + 1))
      A j hj hs H (Classical.choice (h (n + 1)))
  let H : ∀ n, (f.hom.level n).hom.HomotopyRel (g.hom.level n).hom {(C.obj.stage n).point} :=
    Nat.rec (Classical.choice (h 0)) (fun n H => Classical.choose (step n H))
  exact ⟨⟨H, fun n => Classical.choose_spec (step n (H n))⟩⟩

/-- Restriction along a stable map from the sphere detects stable endomorphisms
of the specified mod-two Eilenberg–Mac Lane spectrum. -/
theorem sphere_detects_endomorphisms (D : Family.{u}) :
    ∃ a : SphereMaps D, Function.Injective (fun b : stableLocalization.obj (spectrum D) ⟶
      stableLocalization.obj (spectrum D) => a ≫ b) :=
  sphere_detection_of_rectification D (rectify_em_homotopies D)

/-- The identity of the mod-two Eilenberg–Mac Lane spectrum is killed by two. -/
theorem twoId [Preadditive stableCategory.{u}] (D : Family.{u}) :
    (2 : ℕ) • 𝟙 (stableLocalization.obj (spectrum D)) = 0 := by
  obtain ⟨a, ha⟩ := sphere_detects_endomorphisms D
  exact twoId_of_sphere_detection D a ha

end JointGeometry.EM.CharacteristicTwo
