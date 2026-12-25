import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_MixedCupConnection
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.ChainLongExactSequence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LefschetzAbsoluteCohomology

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open P202Specs.CohomologyPairs
open P202Specs.CupProduct
open P202Specs.RelativeCupProduct (relativeCocycleValue relativePullback forget)
open P202Specs.ChainLES (connecting)
open P202.RelativeCupProduct
open P202.CupProduct (ordinaryCochainsEquiv_d ordinaryCochainsEquiv_pullback cup_natural
  cup_boundary_left cup_cocycle cocycleValue_delta cocycleValue_injective cycleCup
  cocycleValue_cycleCup hCup_rep classMap classMap_surjective hPullback_homologyπ
  cocycleValue_pullback)

universe w

namespace JointGeometry.MOCoalgebra

open Homology.Specs (Pair HC HCR)

local notation "𝔽" => ZMod 2
local notation "C" => ordinaryCochains 𝔽 𝔽
local notation "R" => relativeCochains 𝔽 𝔽
local notation "J" => relativeToAbsolute 𝔽 𝔽
local notation "S" => cochainSequence 𝔽 𝔽
local notation "hS" => P202.CohomologyPairs.short_exact 𝔽 𝔽

private lemma relativeValue_injective (P : Pair.{w}) (n : ℕ) :
    Function.Injective (relativeValueLinear 𝔽 P n) :=
  (ordinaryCochainsEquiv 𝔽 𝔽 P.space n).injective.comp
    ((P202.ChainLES.module_hypothesis (S P)).mp (hS P) (n : ℤ)).1

private lemma relativeCycleValue_injective (P : Pair.{w}) (n : ℕ) :
    Function.Injective (relativeCocycleValue 𝔽 P n) :=
  (relativeValue_injective P n).comp
    ((ModuleCat.mono_iff_injective ((R P).iCycles (n : ℤ))).mp inferInstance)

private lemma relativeValue_lift (P : Pair.{w}) (n : ℕ) (v : Cochain 𝔽 P.space n)
    (hv : v ∈ vanishingCochains 𝔽 𝔽 P n) :
    ∃ z : (R P).X (n : ℤ), relativeValueLinear 𝔽 P n z = v := by
  let v' := (ordinaryCochainsEquiv 𝔽 𝔽 P.space n).symm v
  have hzero : (S P).g.f (n : ℤ) v' = 0 := by
    apply (ordinaryCochainsEquiv 𝔽 𝔽 P.sub n).injective
    change ordinaryCochainsEquiv 𝔽 𝔽 P.sub n
      (((ordinaryCochainFunctor 𝔽 𝔽).map P.inclusion.op).f (n : ℤ) v') = ordinaryCochainsEquiv 𝔽 𝔽 P.sub n (0 : (C P.sub).X (n : ℤ))
    rw [ordinaryCochainsEquiv_pullback, map_zero]
    exact (congrArg (pullback 𝔽 P.inclusion n)
      ((ordinaryCochainsEquiv 𝔽 𝔽 P.space n).apply_symm_apply v)).trans hv
  obtain ⟨z, hz⟩ :=
    ((P202.ChainLES.module_hypothesis (S P)).mp (hS P) (n : ℤ)).2.1 v' hzero
  refine ⟨z, ?_⟩
  change ordinaryCochainsEquiv 𝔽 𝔽 P.space n ((S P).f.f (n : ℤ) z) = v
  rw [hz]
  exact (ordinaryCochainsEquiv 𝔽 𝔽 P.space n).apply_symm_apply v

private def mixedCochain (P : Pair.{w}) (p q : ℕ) (a : (R P).X (p : ℤ))
    (b : Cochain 𝔽 P.space q) : (R P).X ((p + q : ℕ) : ℤ) :=
  (relativeValue_lift P (p + q) _
    (cup_vanishes_left 𝔽 P p q _ b (relativeValue_vanishes 𝔽 P p a))).choose

private lemma mixedCochain_value (P : Pair.{w}) (p q : ℕ)
    (a : (R P).X (p : ℤ)) (b : Cochain 𝔽 P.space q) :
    relativeValueLinear 𝔽 P (p + q) (mixedCochain P p q a b) =
      cup 𝔽 P.space p q (relativeValueLinear 𝔽 P p a) b :=
  (relativeValue_lift P (p + q) _
    (cup_vanishes_left 𝔽 P p q _ b (relativeValue_vanishes 𝔽 P p a))).choose_spec

private def mixedCycle (P : Pair.{w}) (p q : ℕ)
    (a : (R P).cycles (p : ℤ)) (b : (C P.space).cycles (q : ℤ)) :
    (R P).cycles ((p + q : ℕ) : ℤ) :=
  cycleOfElement 𝔽 (R P) (p + q)
    (mixedCochain P p q ((R P).iCycles (p : ℤ) a) (cocycleValue 𝔽 P.space q b)) (by
      apply relativeValue_injective P (p + q + 1)
      rw [relativeValueLinear_d, mixedCochain_value, map_zero]
      exact cup_cocycle 𝔽 P.space p q _ _ (relativeCocycleValue_delta 𝔽 P p a)
        (cocycleValue_delta 𝔽 P.space q b))

private lemma mixedCycle_value (P : Pair.{w}) (p q : ℕ)
    (a : (R P).cycles (p : ℤ)) (b : (C P.space).cycles (q : ℤ)) :
    relativeCocycleValue 𝔽 P (p + q) (mixedCycle P p q a b) =
      cup 𝔽 P.space p q (relativeCocycleValue 𝔽 P p a) (cocycleValue 𝔽 P.space q b) := by
  unfold relativeCocycleValue mixedCycle
  rw [iCycles_cycleOfElement]
  exact mixedCochain_value P p q _ _

private def mixedCycleLinear (P : Pair.{w}) (p q : ℕ) (b : (C P.space).cycles (q : ℤ)) :
    (R P).cycles (p : ℤ) →ₗ[𝔽] (R P).cycles ((p + q : ℕ) : ℤ) where
  toFun a := mixedCycle P p q a b
  map_add' a a' := by
    change mixedCycle P p q (a + a') b = mixedCycle P p q a b + mixedCycle P p q a' b
    apply relativeCycleValue_injective P (p + q)
    change _ = relativeCycleValueLinear 𝔽 P (p + q) (_ + _)
    rw [map_add]
    change _ = relativeCocycleValue 𝔽 P (p + q) _ + relativeCocycleValue 𝔽 P (p + q) _
    rw [mixedCycle_value, mixedCycle_value, mixedCycle_value]
    change cup 𝔽 P.space p q (relativeCycleValueLinear 𝔽 P p (a + a')) _ = _
    rw [map_add, map_add, LinearMap.add_apply]
    rfl
  map_smul' r a := by
    change mixedCycle P p q (r • a) b = r • mixedCycle P p q a b
    apply relativeCycleValue_injective P (p + q)
    change _ = relativeCycleValueLinear 𝔽 P (p + q) (r • _)
    rw [map_smul]
    change _ = r • relativeCocycleValue 𝔽 P (p + q) _
    rw [mixedCycle_value, mixedCycle_value]
    change cup 𝔽 P.space p q (relativeCycleValueLinear 𝔽 P p (r • a)) _ = _
    rw [map_smul, map_smul, LinearMap.smul_apply]
    rfl

private lemma relative_class_zero_of_primitive (P : Pair.{w}) (t n : ℕ) (ht : t = n + 1)
    (a : (R P).cycles (t : ℤ)) (c : (R P).X (n : ℤ))
    (hc : castCochain 𝔽 ht (relativeCocycleValue 𝔽 P t a) =
      delta 𝔽 P.space n (relativeValueLinear 𝔽 P n c)) :
    relativeClassMap 𝔽 P t a = 0 := by
  subst t
  apply (relative_class_zero_iff 𝔽 P n a).mpr
  refine ⟨c, relativeValue_injective P (n + 1) ?_⟩
  rw [relativeValueLinear_d]
  exact hc.symm

private def mixedCycleClass (P : Pair.{w}) (p q : ℕ) (b : (C P.space).cycles (q : ℤ)) :
    (R P).cycles (p : ℤ) →ₗ[𝔽] HCR 𝔽 P ((p + q : ℕ) : ℤ) :=
  (relativeClassMap 𝔽 P (p + q)).comp (mixedCycleLinear P p q b)

private lemma mixedCycleClass_zero (P : Pair.{w}) (p q : ℕ)
    (b : (C P.space).cycles (q : ℤ)) (a : (R P).cycles (p : ℤ))
    (ha : relativeClassMap 𝔽 P p a = 0) : mixedCycleClass P p q b a = 0 := by
  cases p with
  | zero => rw [relative_class_zero_degree_zero 𝔽 P a ha, map_zero]
  | succ p =>
    obtain ⟨c, hc⟩ := (relative_class_zero_iff 𝔽 P p a).mp ha
    change relativeClassMap 𝔽 P (p + 1 + q) (mixedCycle P (p + 1) q a b) = 0
    apply relative_class_zero_of_primitive P (p + 1 + q) (p + q) (by omega)
      (mixedCycle P (p + 1) q a b) (mixedCochain P p q c (cocycleValue 𝔽 P.space q b))
    rw [mixedCycle_value, mixedCochain_value]
    have hd : relativeCocycleValue 𝔽 P (p + 1) a =
        delta 𝔽 P.space p (relativeValueLinear 𝔽 P p c) :=
      (congrArg (relativeValueLinear 𝔽 P (p + 1)) hc.symm).trans (relativeValueLinear_d 𝔽 P p c)
    rw [hd]
    exact cup_boundary_left 𝔽 P.space p q _ _ (cocycleValue_delta 𝔽 P.space q b)

/-- Right cup by a chosen absolute cocycle on ordinary relative cohomology. -/
def mixedCupClass (P : Pair.{w}) (p q : ℕ) (b : (C P.space).cycles (q : ℤ)) :
    HCR 𝔽 P p →ₗ[𝔽] HCR 𝔽 P ((p + q : ℕ) : ℤ) :=
  (relativeClassMap 𝔽 P p).liftOfSurjective (relativeClassMap_surjective 𝔽 P p)
    ⟨mixedCycleClass P p q b, fun a ha => mixedCycleClass_zero P p q b a ha⟩

private lemma mixedCupClass_cycle (P : Pair.{w}) (p q : ℕ) (a : (R P).cycles (p : ℤ))
    (b : (C P.space).cycles (q : ℤ)) :
    mixedCupClass P p q b (relativeClassMap 𝔽 P p a) =
      relativeClassMap 𝔽 P (p + q) (mixedCycle P p q a b) := by
  change mixedCupClass P p q b (relativeClassMap 𝔽 P p a) = mixedCycleClass P p q b a
  unfold mixedCupClass
  exact LinearMap.equivOfSurjective_apply (f := relativeClassMap 𝔽 P p)
    (g := mixedCycleClass P p q b) (relativeClassMap_surjective 𝔽 P p)
    (fun z hz => mixedCycleClass_zero P p q b z hz)

theorem mixedCupClass_rep (P : Pair.{w}) (p q : ℕ) (a : (R P).cycles (p : ℤ))
    (b : (C P.space).cycles (q : ℤ)) :
    ∃ c : (R P).cycles ((p + q : ℕ) : ℤ),
      relativeCocycleValue 𝔽 P (p + q) c =
        cup 𝔽 P.space p q (relativeCocycleValue 𝔽 P p a) (cocycleValue 𝔽 P.space q b) ∧
      mixedCupClass P p q b (relativeClassMap 𝔽 P p a) = relativeClassMap 𝔽 P (p + q) c :=
  ⟨mixedCycle P p q a b, mixedCycle_value P p q a b, mixedCupClass_cycle P p q a b⟩

theorem mixedCupClass_natural {P Q : Pair.{w}} (f : P ⟶ Q) (p q : ℕ) (a : HCR 𝔽 Q p)
    (b : (C Q.space).cycles (q : ℤ)) :
    relativePullback 𝔽 f (p + q) (mixedCupClass Q p q b a) =
      mixedCupClass P p q (cyclesMap ((ordinaryCochainFunctor 𝔽 𝔽).map f.map.op) (q : ℤ) b)
        (relativePullback 𝔽 f p a) := by
  obtain ⟨a, rfl⟩ := relativeClassMap_surjective 𝔽 Q p a
  rw [mixedCupClass_cycle, relativePullback_class, relativePullback_class, mixedCupClass_cycle]
  congr 1
  apply relativeCycleValue_injective P (p + q)
  rw [relativeCocycleValue_pullback, mixedCycle_value, mixedCycle_value,
    relativeCocycleValue_pullback, cocycleValue_pullback, cup_natural]

private lemma forget_cycle (P : Pair.{w}) (p : ℕ) (a : (R P).cycles (p : ℤ)) :
    forget 𝔽 P p (relativeClassMap 𝔽 P p a) =
      classMap 𝔽 P.space p (cyclesMap (J P) (p : ℤ) a) :=
  congrArg (fun f => f a) (homologyπ_naturality (J P) (p : ℤ))

private lemma forget_cycle_value (P : Pair.{w}) (p : ℕ) (a : (R P).cycles (p : ℤ)) :
    cocycleValue 𝔽 P.space p (cyclesMap (J P) (p : ℤ) a) = relativeCocycleValue 𝔽 P p a :=
  congrArg (fun f => ordinaryCochainsEquiv 𝔽 𝔽 P.space p (f a)) (cyclesMap_i (J P) (p : ℤ))

theorem mixedCupClass_forget (P : Pair.{w}) (p q : ℕ) (a : HCR 𝔽 P p)
    (b : (C P.space).cycles (q : ℤ)) :
    forget 𝔽 P (p + q) (mixedCupClass P p q b a) =
      Homology.Specs.cup 𝔽 P.space p q (forget 𝔽 P p a) (classMap 𝔽 P.space q b) := by
  obtain ⟨a, rfl⟩ := relativeClassMap_surjective 𝔽 P p a
  change _ = P202.CupProduct.hCup 𝔽 P.space p q _ _
  rw [mixedCupClass_cycle, forget_cycle, forget_cycle, hCup_rep]
  congr 1
  apply cocycleValue_injective 𝔽 P.space (p + q)
  rw [forget_cycle_value, mixedCycle_value, cocycleValue_cycleCup, forget_cycle_value]

private lemma cast_d_value (X : TopCat.{w}) (n t : ℕ) (h : t = n + 1)
    (c : (C X).X (n : ℤ)) :
    castCochain 𝔽 h (ordinaryCochainsEquiv 𝔽 𝔽 X t ((C X).d (n : ℤ) (t : ℤ) c)) =
      delta 𝔽 X n (ordinaryCochainsEquiv 𝔽 𝔽 X n c) := by
  subst t
  exact ordinaryCochainsEquiv_d 𝔽 X n c

private lemma castCochain_injective (X : TopCat.{w}) {i j : ℕ} (h : i = j) :
    Function.Injective (castCochain 𝔽 (X := X) h) := by
  subst j
  exact fun _ _ h => h

/-- The positive connecting map is compatible with right cup by an ambient
cocycle. A lift of the base cocycle is multiplied before taking its boundary. -/
theorem connecting_mixedCupClass (P : Pair.{w}) (p q : ℕ) (a : HC 𝔽 P.sub p)
    (b : (C P.space).cycles (q : ℤ)) :
    connecting (hS P) ((p + q : ℕ) : ℤ) ((p + 1 + q : ℕ) : ℤ) (by simp [add_right_comm])
      (Homology.Specs.cup 𝔽 P.sub p q a (hPullback 𝔽 P.inclusion q (classMap 𝔽 P.space q b))) =
    mixedCupClass P (p + 1) q b (connecting (hS P) (p : ℤ) ((p + 1 : ℕ) : ℤ) (by simp) a) := by
  obtain ⟨a, rfl⟩ := classMap_surjective 𝔽 P.sub p a
  have ha : (C P.sub).d (p : ℤ) ((p + 1 : ℕ) : ℤ) ((C P.sub).iCycles (p : ℤ) a) = 0 :=
    congrArg (fun f => f a) ((C P.sub).iCycles_d (p : ℤ) ((p + 1 : ℕ) : ℤ))
  obtain ⟨c, hc, x, ⟨hx, hxc⟩, _⟩ :=
    P202.ChainLES.lifts_exist (S P) (hS P) (p : ℤ) ((p + 1 : ℕ) : ℤ) (by simp) _ ha
  change (C P.space).X (p : ℤ) at c
  change (R P).X ((p + 1 : ℕ) : ℤ) at x
  let x' : (R P).cycles ((p + 1 : ℕ) : ℤ) := (R P).cyclesMk x _ rfl (hxc _)
  have hxi : (R P).iCycles ((p + 1 : ℕ) : ℤ) x' = x := (R P).i_cyclesMk _ _ _ _
  have hbound : (S P).f.f ((p + 1 : ℕ) : ℤ) ((R P).iCycles ((p + 1 : ℕ) : ℤ) x') =
      (C P.space).d (p : ℤ) ((p + 1 : ℕ) : ℤ) c := by
    rw [hxi]
    exact hx
  have hconnect := P202.LefschetzAbsoluteCohomology.connecting_rep 𝔽 (S P) (hS P)
    (p : ℤ) ((p + 1 : ℕ) : ℤ) (by simp) a c hc x' hbound
  change _ = mixedCupClass P (p + 1) q b
    (connecting (hS P) (p : ℤ) ((p + 1 : ℕ) : ℤ) (by simp) ((S P).X₃.homologyπ (p : ℤ) a))
  rw [hconnect]
  change _ = mixedCupClass P (p + 1) q b (relativeClassMap 𝔽 P (p + 1) x')
  rw [mixedCupClass_cycle]
  let b' := cyclesMap ((ordinaryCochainFunctor 𝔽 𝔽).map P.inclusion.op) (q : ℤ) b
  change connecting (hS P) _ _ _ (P202.CupProduct.hCup 𝔽 P.sub p q
    (classMap 𝔽 P.sub p a) (hPullback 𝔽 P.inclusion q ((C P.space).homologyπ (q : ℤ) b))) = _
  rw [hPullback_homologyπ, hCup_rep]
  let c' := (ordinaryCochainsEquiv 𝔽 𝔽 P.space (p + q)).symm
    (cup 𝔽 P.space p q (ordinaryCochainsEquiv 𝔽 𝔽 P.space p c) (cocycleValue 𝔽 P.space q b))
  have hc'val : ordinaryCochainsEquiv 𝔽 𝔽 P.space (p + q) c' =
      cup 𝔽 P.space p q (ordinaryCochainsEquiv 𝔽 𝔽 P.space p c) (cocycleValue 𝔽 P.space q b) :=
    (ordinaryCochainsEquiv 𝔽 𝔽 P.space (p + q)).apply_symm_apply _
  have hc' : (S P).g.f ((p + q : ℕ) : ℤ) c' =
      (C P.sub).iCycles ((p + q : ℕ) : ℤ) (cycleCup 𝔽 P.sub p q a b') := by
    apply (ordinaryCochainsEquiv 𝔽 𝔽 P.sub (p + q)).injective
    change ordinaryCochainsEquiv 𝔽 𝔽 P.sub (p + q)
      (((ordinaryCochainFunctor 𝔽 𝔽).map P.inclusion.op).f ((p + q : ℕ) : ℤ) c') =
        cocycleValue 𝔽 P.sub (p + q) (cycleCup 𝔽 P.sub p q a b')
    have hcval := congrArg (ordinaryCochainsEquiv 𝔽 𝔽 P.sub p) hc
    change ordinaryCochainsEquiv 𝔽 𝔽 P.sub p
      (((ordinaryCochainFunctor 𝔽 𝔽).map P.inclusion.op).f (p : ℤ) c) =
        cocycleValue 𝔽 P.sub p a at hcval
    rw [ordinaryCochainsEquiv_pullback] at hcval
    rw [ordinaryCochainsEquiv_pullback, hc'val, cup_natural, hcval, cocycleValue_cycleCup]
    rw [cocycleValue_pullback 𝔽 P.inclusion q b]
  have hx' : (S P).f.f ((p + 1 + q : ℕ) : ℤ)
      ((R P).iCycles ((p + 1 + q : ℕ) : ℤ) (mixedCycle P (p + 1) q x' b)) =
      (C P.space).d ((p + q : ℕ) : ℤ) ((p + 1 + q : ℕ) : ℤ) c' := by
    apply (ordinaryCochainsEquiv 𝔽 𝔽 P.space (p + 1 + q)).injective
    apply castCochain_injective P.space (show p + 1 + q = p + q + 1 by omega)
    change castCochain 𝔽 _ (relativeCocycleValue 𝔽 P (p + 1 + q) (mixedCycle P (p + 1) q x' b)) =
      castCochain 𝔽 _ (ordinaryCochainsEquiv 𝔽 𝔽 P.space (p + 1 + q)
        ((C P.space).d ((p + q : ℕ) : ℤ) ((p + 1 + q : ℕ) : ℤ) c'))
    have hxval := congrArg (ordinaryCochainsEquiv 𝔽 𝔽 P.space (p + 1)) hbound
    change relativeCocycleValue 𝔽 P (p + 1) x' =
      ordinaryCochainsEquiv 𝔽 𝔽 P.space (p + 1) ((C P.space).d (p : ℤ) ((p + 1 : ℕ) : ℤ) c)
      at hxval
    rw [mixedCycle_value, hxval, ordinaryCochainsEquiv_d, cast_d_value, hc'val]
    exact cup_boundary_left 𝔽 P.space p q _ _ (cocycleValue_delta 𝔽 P.space q b)
  exact P202.LefschetzAbsoluteCohomology.connecting_rep 𝔽 (S P) (hS P) _ _
    (by simp [add_right_comm]) (cycleCup 𝔽 P.sub p q a b') c' hc' (mixedCycle P (p + 1) q x' b) hx'

/-- The mixed product and its laws for arbitrary singular pairs. -/
def mixedCupProduct : Specs.MixedCupProduct.{w} where
  product := mixedCupClass
  represents := mixedCupClass_rep
  natural := mixedCupClass_natural
  forget_product := mixedCupClass_forget
  connecting_product := connecting_mixedCupClass

theorem mixedCupProduct_exists : Specs.mixedCupProduct_exists_type.{w} := ⟨mixedCupProduct⟩

end JointGeometry.MOCoalgebra
