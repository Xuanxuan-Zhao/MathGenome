import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeExcision
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_OpenCover
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_ConeTriad
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs

noncomputable section

open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open JointGeometry.SpaceCofibers.Specs.ConeGeometry
open KTheoryFoundations.TopologyModelSpec (piSuccMap)
open Set CategoryTheory Topology
open KTheoryFoundations.TopologyModelSpec (IsWeakEquivalence)
open KTheoryFoundations.Topology (whiteheadCompatibility)
open private mapFiberAt mapFiberAt_weakEquivalence homeomorphWeakEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping

open private homotopyEquivalence_isWeakEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

universe u

namespace JointGeometry.RelativeExcision

open JointGeometry.RelativeExcision.Specs

theorem relativePi_eq_relativeDiskHomotopy {X : BasedCW.{u}} (A : BasedPair X) (n : ℕ) :
    relativePi (inclusion A) n =
      KTheoryFoundations.RelativeDiskHomotopySpec.RelativePi n
        (P := pair A) ⟨X.point, A.point_mem⟩ := rfl

theorem relativePi_subsingleton {A X : BasedSpace.{u}} (j : BasedMap A X)
    {r n : ℕ} (h : PairConnectedThrough j r) (hn : n + 2 ≤ r) :
    Subsingleton (relativePi j n) :=
  (h.2 (by omega)).2 (n + 1) (by omega) (by omega)

theorem suspendPositive_eq_suspendPi (A : BasedSpace.{u}) (n : ℕ) :
    suspendPositive A (n + 1) = suspendPi A n := rfl

abbrev mapFiber := @OpenCover.Specs.mapFiber

theorem mapFiber_isWeakEquivalence {A B X Y : BasedSpace.{u}}
    {j : BasedMap A X} {k : BasedMap B Y}
    (a : BasedMap A B) (b : BasedMap X Y) (h : ∀ x, b (j x) = k (a x))
    (ha : IsWeakEquivalence a.hom) (hb : IsWeakEquivalence b.hom) :
    IsWeakEquivalence (mapFiber a b h).hom := by
  let h' : TopCat.ofHom j.hom ≫ TopCat.ofHom b.hom = TopCat.ofHom a.hom ≫ TopCat.ofHom k.hom :=
    TopCat.hom_ext (ContinuousMap.ext h)
  exact mapFiberAt_weakEquivalence (TopCat.ofHom a.hom) (TopCat.ofHom b.hom)
    h' X.point Y.point b.point_eq ha hb

private theorem pointedPi_bijective {X Y : BasedSpace.{u}} (b : BasedMap X Y)
    (hb : IsWeakEquivalence b.hom) (n : ℕ) :
    Function.Bijective (piSuccMap n (pointedMap b)) := by
  obtain ⟨Y, y⟩ := Y
  obtain ⟨b, h⟩ := b
  change C(X, Y) at b
  change b X.point = y at h
  subst y
  exact hb.2 n X.point

private instance zeroSpaceSubsingleton : Subsingleton zeroSpace :=
  inferInstanceAs (Subsingleton PUnit)

private theorem constToPoint_isWeakEquivalence (X : BasedSpace.{u}) [ContractibleSpace X] :
    IsWeakEquivalence (BasedMap.const X zeroSpace).hom := by
  let f := (BasedMap.const X zeroSpace).hom
  let g := (BasedMap.const zeroSpace X).hom
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  have H' : (ContinuousMap.id X).Homotopy (ContinuousMap.const X X.point) :=
    H.trans (H.symm.compContinuousMap (ContinuousMap.const X X.point))
  exact (whiteheadCompatibility _).mpr
    (P202.Topology.weakHomotopyEquivalence_of_deformation f g (fun _ => Subsingleton.elim _ _) H')

private theorem connectedThrough_of_weak {X Y : BasedSpace.{u}} (b : BasedMap X Y)
    (hb : IsWeakEquivalence b.hom) {c : ℕ} (hY : ConnectedThrough Y c) :
    ConnectedThrough X c := by
  refine ⟨?_, ?_⟩
  · let := hY.1
    refine pathConnectedSpace_iff_zerothHomotopy.mpr
      ⟨⟨ZerothHomotopy.mk X.point⟩, ?_⟩
    exact ⟨fun x y => hb.1.injective (Subsingleton.elim _ _)⟩
  · intro i hi h
    cases i with
    | zero => omega
    | succ n =>
      let := hY.2 (n + 1) (Nat.succ_pos _) h
      exact ⟨fun x y => (pointedPi_bijective b hb n).injective (Subsingleton.elim _ _)⟩

private def fiberOverPointHomeomorph (A : BasedSpace.{u}) :
    fiber (BasedMap.const A zeroSpace) ≃ₜ A where
  toFun p := p.val.1
  invFun a := ⟨(a, ContinuousMap.const I zeroSpace.point), rfl, rfl⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

/-- Forget the path in a homotopy fiber. -/
def projectFiber {A X : BasedSpace.{u}} (j : BasedMap A X) : BasedMap (fiber j) A :=
  ⟨⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩, rfl⟩

theorem projectFiber_isWeakEquivalence {A X : BasedSpace.{u}} (j : BasedMap A X)
    [ContractibleSpace X] : IsWeakEquivalence (projectFiber j).hom := by
  let k := BasedMap.const A zeroSpace
  let b := BasedMap.const X zeroSpace
  have h : ∀ a, b (j a) = k (BasedMap.id A a) := fun _ => rfl
  let f := mapFiber (BasedMap.id A) b h
  let e := fiberOverPointHomeomorph A
  have hf : IsWeakEquivalence f.hom :=
    mapFiber_isWeakEquivalence _ _ _ (homeomorphWeakEquivalence (Homeomorph.refl A))
      (constToPoint_isWeakEquivalence X)
  have he := homeomorphWeakEquivalence e
  exact (whiteheadCompatibility _).mpr
    (P202.Topology.weakHomotopyEquivalence_comp _ _ ((whiteheadCompatibility _).mp hf)
      ((whiteheadCompatibility _).mp he))

/-- For a map to a contractible based space the path fiber has the connectivity
of the source, via comparison with the fiber of the map to a point. -/
theorem pairConnectedThrough_of_contractible {A X : BasedSpace.{u}} (j : BasedMap A X)
    [ContractibleSpace X] {c : ℕ} (hA : ConnectedThrough A c) :
    PairConnectedThrough j (c + 1) := by
  refine ⟨inferInstance, fun _ => ?_⟩
  change ConnectedThrough (fiber j) c
  exact connectedThrough_of_weak (projectFiber j) (projectFiber_isWeakEquivalence j) hA

/-- The cone pair is one degree more connected than the base. -/
theorem cone_pairConnectedThrough (A : BasedSpace.{u}) {c : ℕ}
    (hA : ConnectedThrough A c) : PairConnectedThrough (coneBase A) (c+1) := by
  let := JointGeometry.SpaceCofibers.ConeGeometry.coneContractible A
  exact pairConnectedThrough_of_contractible (coneBase A) hA

def mapRelativePi {A B X Y : BasedSpace.{u}} {j : BasedMap A X} {k : BasedMap B Y}
    (a : BasedMap A B) (b : BasedMap X Y) (h : ∀ x, b (j x) = k (a x)) (n : ℕ) :
    relativePi j n →* relativePi k n :=
  piSuccMap n (pointedMap (mapFiber a b h))

/-- The induced homotopy map commutes with taking the quotient of the free face. -/
theorem collapsePi_comp {A B X Y Z : BasedSpace.{u}} {j : BasedMap A X} {k : BasedMap B Y}
    (a : BasedMap A B) (b : BasedMap X Y) (h : ∀ x, b (j x) = k (a x))
    (q : BasedMap Y Z) (hq : ∀ y, q (k y) = Z.point) (n : ℕ) :
    (collapsePi k q hq n).comp (mapRelativePi a b h n) =
      collapsePi j (q.comp b) (fun x => (congrArg q (h x)).trans (hq (a x))) n := by
  ext z
  refine Quotient.inductionOn z (fun g => ?_)
  apply congrArg Quotient.mk'
  exact GenLoop.ext _ _ (fun _ => rfl)

def appendTime (n : ℕ) : C((Fin n → I) × I, Fin (n + 1) → I) :=
  ⟨fun z => Fin.snoc z.1 z.2, continuous_pi fun i => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply k).comp continuous_fst
    · simpa only [Fin.snoc_last] using
        (continuous_snd : Continuous (Prod.snd : (Fin n → I) × I → I))⟩

private abbrev fromPoint (Y : BasedSpace.{u}) := BasedMap.const zeroSpace Y

private def toPointFiber {D : Type*} [TopologicalSpace D] {Y : BasedSpace.{u}}
    (F : C(D × I, Y)) (h₀ : ∀ d, F (d, 0) = Y.point) (h₁ : ∀ d, F (d, 1) = Y.point) :
    C(D, fiber (fromPoint Y)) :=
  ⟨fun d => ⟨(zeroSpace.point, F.curry d), h₀ d, h₁ d⟩,
    (continuous_const.prodMk F.curry.continuous).subtype_mk _⟩

private def curryAbsolute {Y : BasedSpace.{u}} {n : ℕ} (g : CubicalLoop (n+1) Y) :
    CubicalLoop n (fiber (fromPoint Y)) :=
  ⟨toPointFiber (g.val.comp (appendTime n))
      (fun v => g.property _ ⟨Fin.last n, Or.inl (by simp [appendTime])⟩)
      (fun v => g.property _ ⟨Fin.last n, Or.inr (by simp [appendTime])⟩),
    by
      rintro v ⟨i, hi⟩
      apply Subtype.ext
      refine Prod.ext (Subsingleton.elim _ _) (ContinuousMap.ext fun t => ?_)
      exact g.property _ ⟨i.castSucc, by simpa only [appendTime, ContinuousMap.coe_mk, Fin.snoc_castSucc] using hi⟩⟩

private theorem curryAbsolute_homotopic {Y : BasedSpace.{u}} {n : ℕ}
    {g g' : CubicalLoop (n+1) Y} (h : GenLoop.Homotopic g g') :
    GenLoop.Homotopic (curryAbsolute g) (curryAbsolute g') := by
  obtain ⟨H⟩ := h
  let F : C((I × (Fin n → I)) × I, Y) :=
    H.toHomotopy.toContinuousMap.comp ⟨fun z => (z.1.1, appendTime n (z.1.2, z.2)),
      (continuous_fst.comp continuous_fst).prodMk ((appendTime n).continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  have h₀ (p : I × (Fin n → I)) : F (p, 0) = Y.point := by
    have hb : Fin.snoc p.2 (0 : I) ∈ Cube.boundary (Fin (n+1)) :=
      ⟨Fin.last n, Or.inl (by simp)⟩
    exact (H.eq_fst p.1 hb).trans (g.property _ hb)
  have h₁ (p : I × (Fin n → I)) : F (p, 1) = Y.point := by
    have hb : Fin.snoc p.2 (1 : I) ∈ Cube.boundary (Fin (n+1)) :=
      ⟨Fin.last n, Or.inr (by simp)⟩
    exact (H.eq_fst p.1 hb).trans (g.property _ hb)
  refine ⟨⟨⟨toPointFiber F h₀ h₁, ?_, ?_⟩, ?_⟩⟩
  · intro v
    apply Subtype.ext
    exact Prod.ext rfl (ContinuousMap.ext fun t => H.apply_zero (appendTime n (v, t)))
  · intro v
    apply Subtype.ext
    exact Prod.ext rfl (ContinuousMap.ext fun t => H.apply_one (appendTime n (v, t)))
  · rintro s v ⟨i, hi⟩
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun t => ?_)
    have hb : appendTime n (v, t) ∈ Cube.boundary (Fin (n+1)) :=
      ⟨i.castSucc, by simpa only [appendTime, ContinuousMap.coe_mk, Fin.snoc_castSucc] using hi⟩
    exact H.eq_fst s hb

/-- Collapsing a point subspace recovers the absolute homotopy group, with
the same cube coordinates as the relative quotient map. -/
theorem collapsePi_fromPoint_bijective (Y : BasedSpace.{u}) (n : ℕ) :
    Function.Bijective (collapsePi (fromPoint Y) (BasedMap.id Y) (fun _ => rfl) n) := by
  let c := collapsePi (fromPoint Y) (BasedMap.id Y) (fun _ => rfl) n
  let g : HomotopyGroup.Pi ((n+1)+1) Y Y.point → relativePi (fromPoint Y) n :=
    Quotient.map curryAbsolute (fun _ _ h => curryAbsolute_homotopic h)
  have h₁ : Function.LeftInverse g c := by
    intro z
    refine Quotient.inductionOn z (fun f => ?_)
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro v
    apply Subtype.ext
    refine Prod.ext (Subsingleton.elim _ _) (ContinuousMap.ext fun t => ?_)
    change ((f (Fin.init (appendTime _ (v,t)))).val.2 ((appendTime _ (v,t)) (Fin.last _))) = _
    simp only [appendTime, ContinuousMap.coe_mk]
    rw [Fin.init_snoc, Fin.snoc_last]
  have h₂ : Function.RightInverse g c := by
    intro z
    refine Quotient.inductionOn z (fun f => ?_)
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro v
    change f (appendTime _ (Fin.init v, v (Fin.last _))) = f v
    exact congrArg f (Fin.snoc_init_self v)
  exact ⟨h₁.injective, h₂.surjective⟩

/-- The radial path starts at the cone base and ends at the cone point. -/
def coneFiberSection (A : BasedSpace.{u}) : BasedMap A (fiber (coneBase A)) where
  hom := by
    let F : C(A × I, reducedCone A) :=
      (coneMk A).comp ⟨fun p => (unitInterval.symm p.2, p.1),
        (unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst⟩
    refine ⟨fun a => ⟨(a, F.curry a), ?_, ?_⟩,
      (continuous_id.prodMk F.curry.continuous).subtype_mk _⟩
    · change coneMk A (unitInterval.symm 0, a) = _
      rw [unitInterval.symm_zero]
      rfl
    · change coneMk A (unitInterval.symm 1, a) = _
      rw [unitInterval.symm_one]
      exact coneMk_eq_point (Or.inl rfl)
  point_eq := by
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun t => ?_)
    exact coneMk_eq_point (Or.inr rfl)

theorem coneFiberSection_pi_bijective (A : BasedSpace.{u}) (n : ℕ) :
    Function.Bijective (piSuccMap n (pointedMap (coneFiberSection A))) := by
  let := JointGeometry.SpaceCofibers.ConeGeometry.coneContractible A
  let p := projectFiber (coneBase A)
  let g := coneFiberSection A
  have h := pointedPi_bijective p (projectFiber_isWeakEquivalence (coneBase A)) n
  have hg : Function.RightInverse (piSuccMap n (pointedMap g)) (piSuccMap n (pointedMap p)) := by
    intro x
    refine Quotient.inductionOn x (fun f => ?_)
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => rfl)
  refine ⟨hg.injective, fun y => ⟨piSuccMap n (pointedMap p) y, ?_⟩⟩
  apply h.injective
  exact hg (piSuccMap n (pointedMap p) y)

abbrev coneToSuspension := ConeTriad.Specs.coneToSuspension

theorem coneToSuspension_on_base (A : BasedSpace.{u}) (a : A) :
    coneToSuspension A (coneBase A a) = (suspension A).point :=
  suspMk_eq_point (Or.inl unitInterval.symm_one)

/-- The cone representative followed by collapsing the cone base is exactly
the suspension of the original representative. -/
theorem suspendPositive_via_cone (A : BasedSpace.{u}) (n : ℕ) :
    suspendPositive A n =
      collapsePi (coneBase A) (coneToSuspension A) (coneToSuspension_on_base A) n ∘
        piSuccMap n (pointedMap (coneFiberSection A)) := by
  funext q
  refine Quotient.inductionOn q (fun g => ?_)
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  intro v
  change suspMk A (v (Fin.last (n+1))) (g (Fin.init v)) =
    suspMk A (unitInterval.symm (unitInterval.symm (v (Fin.last (n+1))))) (g (Fin.init v))
  rw [unitInterval.symm_symm]

theorem suspendPositive_range_via_cone (A : BasedSpace.{u}) (n : ℕ) :
    let q := collapsePi (coneBase A) (coneToSuspension A) (coneToSuspension_on_base A) n
    (Function.Bijective q ↔ Function.Bijective (suspendPositive A n)) ∧
      (Function.Surjective q ↔ Function.Surjective (suspendPositive A n)) := by
  rw [suspendPositive_via_cone]
  let q := collapsePi (coneBase A) (coneToSuspension A) (coneToSuspension_on_base A) n
  let e := piSuccMap n (pointedMap (coneFiberSection A))
  have he : Function.Bijective e := coneFiberSection_pi_bijective A n
  change (Function.Bijective q ↔ Function.Bijective (q ∘ e)) ∧
    (Function.Surjective q ↔ Function.Surjective (q ∘ e))
  exact ⟨⟨fun h => h.comp he, fun h => ⟨h.injective.of_comp_right he.surjective,
      h.surjective.of_comp⟩⟩,
    ⟨fun h => h.comp he.surjective, fun h => h.of_comp⟩⟩

abbrev includeAttachedCone {X : BasedCW.{u}} (A : BasedPair X) :=
  ConeTriad.Specs.includeAttachedCone (inclusion A)

theorem includeAttachedCone_base {X : BasedCW.{u}} (A : BasedPair X) (a : subspace A) :
    coneInclusion (inclusion A) (inclusion A a) =
      includeAttachedCone A (coneBase (subspace A) a) :=
  ConeTriad.includeAttachedCone_base (inclusion A) a

theorem collapseCone_includeAttachedCone {X : BasedCW.{u}} (A : BasedPair X)
    (z : reducedCone (subspace A)) :
    collapseCone A (includeAttachedCone A z) = (quotient A).point :=
  Quotient.inductionOn z (fun _ => rfl)

private theorem collapsePi_bijective_of_contractible {A X Y : BasedSpace.{u}}
    (j : BasedMap A X) [ContractibleSpace A] (q : BasedMap X Y)
    (hq : ∀ a, q (j a) = Y.point) (hweak : IsWeakEquivalence q.hom) (n : ℕ) :
    Function.Bijective (collapsePi j q hq n) := by
  let a := BasedMap.const A zeroSpace
  have h : ∀ x, q (j x) = fromPoint Y (a x) := hq
  let w := mapFiber a q h
  have hw : IsWeakEquivalence w.hom :=
    mapFiber_isWeakEquivalence a q h (constToPoint_isWeakEquivalence A) hweak
  have hm : Function.Bijective (mapRelativePi a q h n) := pointedPi_bijective w hw n
  have he := collapsePi_comp a q h (BasedMap.id Y) (fun _ => rfl) n
  exact he ▸ (collapsePi_fromPoint_bijective Y n).comp hm

private theorem isWeakEquivalence_of_basedInverse {X Y : BasedSpace.{u}} (b : BasedMap X Y)
    (h : HasBasedInverse b) : IsWeakEquivalence b.hom := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := h
  exact homotopyEquivalence_isWeakEquivalence ⟨b.hom, g.hom, ⟨H.toHomotopy⟩, ⟨K.toHomotopy⟩⟩

/-- Collapsing the attached cone induces the comparison isomorphism from
the relative group of the attached cone to the absolute quotient group. -/
theorem collapseAttachedCone_bijective {X : BasedCW.{u}} (A : BasedPair X) (n : ℕ) :
    Function.Bijective
      (collapsePi (includeAttachedCone A) (collapseCone A) (collapseCone_includeAttachedCone A) n) := by
  let := JointGeometry.SpaceCofibers.ConeGeometry.coneContractible (subspace A)
  exact collapsePi_bijective_of_contractible (includeAttachedCone A) (collapseCone A)
    (collapseCone_includeAttachedCone A)
    (isWeakEquivalence_of_basedInverse _ (SpaceCofibers.Assembly.quotientHomotopyEquivalence A)) n

/-- The quotient map in the excision statement is the comparison through the
relative group of the attached cone. -/
theorem quotientPi_factorization {X : BasedCW.{u}} (A : BasedPair X) (n : ℕ) :
    (collapsePi (includeAttachedCone A) (collapseCone A) (collapseCone_includeAttachedCone A) n).comp
      (mapRelativePi (coneBase (subspace A)) (coneInclusion (inclusion A))
        (includeAttachedCone_base A) n) = quotientPi A n := by
  rw [collapsePi_comp]
  rfl

/-- Transfer the excision range through the attached-cone comparison. -/
theorem quotientPi_range_of_mappingCone {X : BasedCW.{u}} (A : BasedPair X) (n : ℕ) :
    let e := mapRelativePi (coneBase (subspace A)) (coneInclusion (inclusion A))
      (includeAttachedCone_base A) n
    (Function.Bijective e ↔ Function.Bijective (quotientPi A n)) ∧
      (Function.Surjective e ↔ Function.Surjective (quotientPi A n)) := by
  have comparison := collapseAttachedCone_bijective A n
  let d := collapsePi (includeAttachedCone A) (collapseCone A) (collapseCone_includeAttachedCone A) n
  let e := mapRelativePi (coneBase (subspace A)) (coneInclusion (inclusion A))
    (includeAttachedCone_base A) n
  have hfactor := quotientPi_factorization A n
  change d.comp e = quotientPi A n at hfactor
  rw [← hfactor]
  change (Function.Bijective e ↔ Function.Bijective (d ∘ e)) ∧
    (Function.Surjective e ↔ Function.Surjective (d ∘ e))
  refine ⟨⟨fun h => comparison.comp h, ?_⟩, ⟨fun h => comparison.surjective.comp h, ?_⟩⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro x y he
      exact h.injective (congrArg d he)
    · intro y
      obtain ⟨x, hx⟩ := h.surjective (d y)
      exact ⟨x, comparison.injective hx⟩
  · intro h y
    obtain ⟨x, hx⟩ := h (d y)
    exact ⟨x, comparison.injective hx⟩



private theorem connectedThrough_to_weak {X Y : BasedSpace.{u}} (b : BasedMap X Y)
    (hb : IsWeakEquivalence b.hom) {c : ℕ} (hX : ConnectedThrough X c) :
    ConnectedThrough Y c := by
  refine ⟨?_, ?_⟩
  · let := hX.1
    exact pathConnectedSpace_iff_zerothHomotopy.mpr
      ⟨⟨ZerothHomotopy.mk Y.point⟩, hb.1.surjective.subsingleton⟩
  · intro i hi h
    cases i with
    | zero => omega
    | succ n =>
      let := hX.2 (n + 1) (Nat.succ_pos _) h
      exact (pointedPi_bijective b hb n).surjective.subsingleton

private theorem pairConnectedThrough_iff_of_weak {A B X Y : BasedSpace.{u}}
    {j : BasedMap A X} {k : BasedMap B Y}
    (a : BasedMap A B) (b : BasedMap X Y) (h : ∀ x, b (j x) = k (a x))
    (ha : IsWeakEquivalence a.hom) (hb : IsWeakEquivalence b.hom) (r : ℕ) :
    PairConnectedThrough j r ↔ PairConnectedThrough k r := by
  have hf := mapFiber_isWeakEquivalence a b h ha hb
  constructor
  · intro hj
    exact ⟨(connectedThrough_to_weak b hb (c := 0) ⟨hj.1, by omega⟩).1,
      fun hr => connectedThrough_to_weak (mapFiber a b h) hf (hj.2 hr)⟩
  · intro hk
    exact ⟨(connectedThrough_of_weak b hb (c := 0) ⟨hk.1, by omega⟩).1,
      fun hr => connectedThrough_of_weak (mapFiber a b h) hf (hk.2 hr)⟩

private def intoSubset {X W : BasedSpace.{u}} (f : BasedMap X W) {S : Set W}
    (hp : W.point ∈ S) (hf : ∀ x, f x ∈ S) : BasedMap X (OpenCover.Specs.basedSubset W S hp) :=
  ⟨⟨fun x => ⟨f x, hf x⟩, f.hom.continuous.subtype_mk _⟩, Subtype.ext f.point_eq⟩

private theorem intoSubset_isWeakEquivalence {X W : BasedSpace.{u}} (f : BasedMap X W)
    (hf : IsEmbedding f) {S V : Set W} (hS : range f = S)
    (d : ConeTriad.Specs.Deformation V S) (hp : W.point ∈ V)
    (hV : ∀ x, f x ∈ V) : IsWeakEquivalence (intoSubset f hp hV).hom := by
  subst S
  let hpt : W.point ∈ range f := ⟨X.point, f.point_eq⟩
  let i := ConeTriad.Specs.subsetMap (hS := hpt) (hV := hp) d.subset
  have hi := isWeakEquivalence_of_basedInverse i (ConeTriad.subsetMap_hasBasedInverse d hpt)
  let E := hf.toHomeomorph
  have he := homeomorphWeakEquivalence E
  let e : C(X, OpenCover.Specs.basedSubset W (range f) hpt) := (E : C(X, range f))
  have he' : IsWeakEquivalence e := he
  have hcomp : i.hom.comp e = (intoSubset f hp hV).hom := ContinuousMap.ext fun _ => rfl
  rw [← hcomp]
  exact (whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_comp
    e i.hom ((whiteheadCompatibility _).mp he') ((whiteheadCompatibility _).mp hi))

private theorem bijective_iff_of_commuting_square {A B C D : Type*}
    {f : A → B} {g : C → D} {u : A → C} {v : B → D}
    (hu : Function.Bijective u) (hv : Function.Bijective v) (h : g ∘ u = v ∘ f) :
    (Function.Bijective g ↔ Function.Bijective f) ∧
      (Function.Surjective g ↔ Function.Surjective f) := by
  have commute (a : A) : g (u a) = v (f a) := congrFun h a
  have hs : Function.Surjective g ↔ Function.Surjective f := by
    constructor
    · intro hg b
      obtain ⟨c, hc⟩ := hg (v b)
      obtain ⟨a, rfl⟩ := hu.surjective c
      exact ⟨a, hv.injective ((commute a).symm.trans hc)⟩
    · intro hf d
      obtain ⟨b, rfl⟩ := hv.surjective d
      obtain ⟨a, rfl⟩ := hf b
      exact ⟨u a, commute a⟩
  refine ⟨⟨fun hg => ⟨?_, hs.mp hg.surjective⟩, fun hf => ⟨?_, hs.mpr hf.surjective⟩⟩, hs⟩
  · intro a b hab
    apply hu.injective
    apply hg.injective
    rw [commute a, commute b, hab]
  · intro a b hab
    obtain ⟨x, rfl⟩ := hu.surjective a
    obtain ⟨y, rfl⟩ := hu.surjective b
    rw [commute x, commute y] at hab
    exact congrArg u (hf.injective (hv.injective hab))

private theorem attachedCone_range {A X : BasedSpace.{u}} [T1Space A] (j : BasedMap A X)
    (hj : IsClosedEmbedding j) {N M : Set (mappingCone j)}
    (hp : (mappingCone j).point ∈ range (coneInclusion j) ∩
      range (ConeTriad.Specs.includeAttachedCone j))
    (hN : range (coneInclusion j) ∩ range (ConeTriad.Specs.includeAttachedCone j) ⊆ N)
    (hM : range (coneInclusion j) ∩ range (ConeTriad.Specs.includeAttachedCone j) ⊆ M)
    (hOpen : ConeTriad.Specs.OpenComparison
      (range (coneInclusion j)) (range (ConeTriad.Specs.includeAttachedCone j)) N M hp hN hM)
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hA : PathConnectedSpace A)
    (hX : PairConnectedThrough j r) (hC : PairConnectedThrough (coneBase A) s) :
    let e := fun n => mapRelativePi (coneBase A) (coneInclusion j)
      (ConeTriad.includeAttachedCone_base j) n
    (∀ n : ℕ, n + 2 < r + s → Function.Bijective (e n)) ∧
    (∀ n : ℕ, n + 2 = r + s → Function.Surjective (e n)) := by
  let W := mappingCone j
  let i := coneInclusion j
  let k := ConeTriad.Specs.includeAttachedCone j
  let U := range i ∪ M
  let V := range k ∪ N
  have pU : W.point ∈ U := Or.inl hp.1
  have pV : W.point ∈ V := Or.inl hp.2
  obtain ⟨hoU, hoV, hcov, ⟨dU⟩, ⟨dV⟩, ⟨dI⟩, _, _⟩ := hOpen
  let eU := intoSubset i pU (fun x => Or.inl ⟨x, rfl⟩)
  let eV := intoSubset k pV (fun x => Or.inl ⟨x, rfl⟩)
  let eI := intoSubset (i.comp j) (show W.point ∈ U ∩ V from ⟨pU, pV⟩)
    (fun a => ⟨Or.inl ⟨j a, rfl⟩,
      Or.inl ⟨coneBase A a, (ConeTriad.includeAttachedCone_base j a).symm⟩⟩)
  have hi := ConeTriad.coneInclusion_closedEmbedding j
  have hk := ConeTriad.includeAttachedCone_closedEmbedding j hj
  have hU : IsWeakEquivalence eU.hom := intoSubset_isWeakEquivalence i hi.isEmbedding
    rfl dU pU _
  have hV : IsWeakEquivalence eV.hom := intoSubset_isWeakEquivalence k hk.isEmbedding
    rfl dV pV _
  have hI : IsWeakEquivalence eI.hom := intoSubset_isWeakEquivalence (i.comp j)
    (hi.isEmbedding.comp hj.isEmbedding) (ConeTriad.mappingCone_intersection j).symm dI _ _
  let u := OpenCover.Specs.subsetInclusion (hs := show W.point ∈ U ∩ V from ⟨pU, pV⟩)
    (ht := pU) inter_subset_left
  let v := OpenCover.Specs.subsetInclusion (hs := show W.point ∈ U ∩ V from ⟨pU, pV⟩)
    (ht := pV) inter_subset_right
  have hu : ∀ a, eU (j a) = u (eI a) := fun _ => rfl
  have hv : ∀ a, eV (coneBase A a) = v (eI a) := fun a =>
    Subtype.ext (ConeTriad.includeAttachedCone_base j a).symm
  have hpc := (connectedThrough_to_weak eI hI (c := 0) ⟨hA, by omega⟩).1
  have hEx := OpenCover.openCoverExcision W U V pU pV r s hoU hoV hcov hpc hr hs
    ((pairConnectedThrough_iff_of_weak eI eU hu hI hU r).mp hX)
    ((pairConnectedThrough_iff_of_weak eI eV hv hI hV s).mp hC)
  have transfer (n : ℕ) :=
    @bijective_iff_of_commuting_square
      (relativePi j n) (relativePi k n) (relativePi u n)
      (relativePi (OpenCover.Specs.intoSpace pV) n)
      (mapRelativePi (coneBase A) i (ConeTriad.includeAttachedCone_base j) n)
      (OpenCover.Specs.inclusionPi pU pV n)
      (mapRelativePi eI eU hu n)
      (mapRelativePi eV (BasedMap.id W) (fun _ => rfl) n)
      (pointedPi_bijective _ (mapFiber_isWeakEquivalence eI eU hu hI hU) n)
      (pointedPi_bijective _ (mapFiber_isWeakEquivalence eV (BasedMap.id W) (fun _ => rfl)
        hV (homeomorphWeakEquivalence (Homeomorph.refl W))) n)
      (by
        funext z
        refine Quotient.inductionOn z (fun g => ?_)
        apply congrArg Quotient.mk'
        apply GenLoop.ext
        intro x
        apply Subtype.ext
        refine Prod.ext ?_ (ContinuousMap.ext fun _ => rfl)
        exact Subtype.ext (ConeTriad.includeAttachedCone_base j _))
  exact ⟨fun n hn => (transfer n).1.mp (hEx.1 n hn), fun n hn => (transfer n).2.mp (hEx.2 n hn)⟩

theorem relativeExcision : Specs.Expected.relativeExcision.{u} := by
  intro X A r s hr hs hX hA
  let : T2Space X.toBasedSpace := X.hausdorff
  let : T1Space (subspace A) := inferInstanceAs (T1Space ↥(A.subcomplex : Set X.toBasedSpace))
  let := X.cells
  obtain ⟨D, E, hD, hE, hComp⟩ := ConeTriad.mappingConeComparison A
  obtain ⟨hp, hN, hM, hOpen⟩ := hComp
  have hC : PairConnectedThrough (coneBase (subspace A)) s := by
    have he : s - 1 + 1 = s := by omega
    exact he ▸ cone_pairConnectedThrough (subspace A) hA
  have h := attachedCone_range (inclusion A) A.subcomplex.closed.isClosedEmbedding_subtypeVal
    hp hN hM hOpen (by omega) (by omega) hA.1 hX hC
  exact ⟨fun n hn => (quotientPi_range_of_mappingCone A n).1.mp (h.1 n hn),
    fun n hn => (quotientPi_range_of_mappingCone A n).2.mp (h.2 n hn)⟩


private def basedHomeomorphMap {X Y : BasedSpace.{u}} (e : X ≃ₜ Y) (he : e X.point = Y.point) :
    BasedMap X Y := ⟨(e : C(X, Y)), he⟩

private theorem suspendedQuotientPi_range {X : BasedCW.{u}} (A : BasedPair X) (k r s : ℕ)
    (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hX : PairConnectedThrough (iteratedSuspMap (inclusion A) k) r)
    (hA : ConnectedThrough (iteratedSuspension (subspace A) k) (s - 1)) :
    (∀ n : ℕ, n + 2 < r + s → Function.Bijective (suspendedQuotientPi A k n)) ∧
    (∀ n : ℕ, n + 2 = r + s → Function.Surjective (suspendedQuotientPi A k n)) := by
  obtain ⟨Y, B, eX, eA, eQ, pX, pA, pQ, cA, cQ⟩ := SuspensionPairs.suspendedPairModel A k
  have hJ := SuspensionPairs.pairConnectedThrough_of_homeomorph eA eX pA pX cA hX
  have hB := SuspensionPairs.connectedThrough_of_homeomorph eA pA hA
  have h := relativeExcision B r s hr hs hJ hB
  let a := basedHomeomorphMap eA pA
  let b := basedHomeomorphMap eX pX
  let d := basedHomeomorphMap eQ pQ
  have transfer (n : ℕ) :=
    @bijective_iff_of_commuting_square
      (relativePi (inclusion B) n)
      (HomotopyGroup.Pi (n + 2) (quotient B) (quotient B).point)
      (relativePi (iteratedSuspMap (inclusion A) k) n)
      (HomotopyGroup.Pi (n + 2) (iteratedSuspension (quotient A) k)
        (iteratedSuspension (quotient A) k).point)
      (quotientPi B n) (suspendedQuotientPi A k n)
      (mapRelativePi a b cA n) (piSuccMap (n + 1) (pointedMap d))
      (pointedPi_bijective _ (mapFiber_isWeakEquivalence a b cA
        (homeomorphWeakEquivalence eA) (homeomorphWeakEquivalence eX)) n)
      (pointedPi_bijective d (homeomorphWeakEquivalence eQ) (n + 1))
      (by
        funext z
        refine Quotient.inductionOn z (fun g => ?_)
        apply congrArg Quotient.mk'
        exact GenLoop.ext _ _ (fun x => (cQ ((g (Fin.init x)).val.2 (x (Fin.last (n + 1))))).symm))
  exact ⟨fun n hn => (transfer n).1.mpr (h.1 n hn), fun n hn => (transfer n).2.mpr (h.2 n hn)⟩

theorem suspendedRelativeExcision : Specs.Expected.suspendedRelativeExcision.{u} := by
  intro X A r s k hr hs hX hA
  obtain ⟨hpair, hsub⟩ := SuspensionPairs.suspendedPairConnectivity A r s k hr hs hX hA
  have he : s - 1 + k = s + k - 1 := by omega
  have h := suspendedQuotientPi_range A k (r + k) (s + k) (by omega) (by omega) hpair
    (he ▸ hsub)
  exact ⟨hpair, hsub, fun n hn => h.1 n (by omega), fun n hn => h.2 n (by omega)⟩

theorem highSuspensionRelativeExcision : Specs.Expected.highSuspensionRelativeExcision.{u} := by
  intro X A k hk
  obtain ⟨hpair, hsub⟩ := SuspensionPairs.highSuspensionConnectivity A k hk
  have h := suspendedQuotientPi_range A k (k - 1) k (by omega) (by omega) hpair hsub
  exact ⟨hpair, hsub, fun n hn => h.1 n (by omega), fun n hn => h.2 n (by omega)⟩


section DoubleCone

private def halfTime : C(I, I) :=
  ⟨fun t => (⟨1 / 2, by norm_num⟩ : I) * t, continuous_const.mul continuous_id⟩

private theorem coe_halfTime (t : I) : (halfTime t : ℝ) = (t : ℝ) / 2 := by
  change (1 / 2 : ℝ) * (t : ℝ) = _
  ring

private theorem halfTime_zero : halfTime 0 = 0 := mul_zero _

private theorem halfTime_le (t : I) : (halfTime t : ℝ) ≤ 1 / 2 := by
  rw [coe_halfTime]
  linarith [t.property.2]

private theorem symm_halfTime_one : unitInterval.symm (halfTime 1) = halfTime 1 := by
  apply Subtype.ext
  rw [unitInterval.coe_symm_eq, coe_halfTime]
  change 1 - (1 : ℝ) / 2 = (1 : ℝ) / 2
  norm_num

private def doubleTime : C(I, I) :=
  ⟨fun t => projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)),
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)⟩

private theorem doubleTime_eq_one (t : I) (h : (1 / 2 : ℝ) ≤ t) : doubleTime t = 1 :=
  projIcc_eq_one.mpr (by linarith)

private theorem doubleTime_zero : doubleTime 0 = 0 :=
  projIcc_eq_zero.mpr (by norm_num)

private theorem coe_doubleTime (t : I) (h : (t : ℝ) ≤ 1 / 2) :
    (doubleTime t : ℝ) = 2 * (t : ℝ) := by
  change (projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) : ℝ) = _
  rw [projIcc_of_mem _ ⟨by linarith [t.property.1], by linarith⟩]

private theorem doubleTime_halfTime (t : I) : doubleTime (halfTime t) = t := by
  apply Subtype.ext
  rw [coe_doubleTime _ (halfTime_le _), coe_halfTime]
  ring

private theorem halfTime_doubleTime (t : I) (h : (t : ℝ) ≤ 1 / 2) :
    halfTime (doubleTime t) = t := by
  apply Subtype.ext
  rw [coe_halfTime, coe_doubleTime _ h]
  ring

private def coneTimeMap (A : BasedSpace.{u}) (h : C(I, I)) (h₀ : h 0 = 0 ∨ h 0 = 1) :
    BasedMap (reducedCone A) (suspension A) where
  hom := ⟨Quotient.lift (fun p : I × A => suspMk A (h p.1) p.2) (by
    intro x y hxy
    rcases hxy with rfl | ⟨hx, hy⟩
    · rfl
    · have kill (p : I × A) (hp : p.1 = 0 ∨ p.2 = A.point) :
          suspMk A (h p.1) p.2 = (suspension A).point := by
        rcases hp with hp | hp
        · rw [hp]
          exact suspMk_eq_point (h₀.imp_right Or.inl)
        · exact suspMk_eq_point (Or.inr (Or.inr hp))
      exact (kill x hx).trans (kill y hy).symm),
    continuous_quot_lift _ ((continuous_suspMk A).comp
      ((h.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  point_eq := suspMk_eq_point (Or.inr (Or.inr rfl))

private abbrev doubleCone (A : BasedSpace.{u}) := mappingCone (coneBase A)
private abbrev firstCone (A : BasedSpace.{u}) := coneInclusion (coneBase A)
private abbrev secondCone (A : BasedSpace.{u}) := ConeTriad.Specs.includeAttachedCone (coneBase A)

private def unfoldDoubleCone (A : BasedSpace.{u}) : BasedMap (doubleCone A) (suspension A) :=
  ConeTriad.attachedConeDesc (coneBase A)
    (coneTimeMap A ((⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I)).comp halfTime)
      (Or.inr (by change unitInterval.symm (halfTime 0) = 1
                  rw [halfTime_zero, unitInterval.symm_zero])))
    (coneTimeMap A halfTime (Or.inl halfTime_zero))
    (fun a => congrArg (fun t => suspMk A t a) symm_halfTime_one)

@[simp] private theorem unfoldDoubleCone_first (A : BasedSpace.{u}) (t : I) (a : A) :
    unfoldDoubleCone A (firstCone A (coneMk A (t, a))) =
      suspMk A (unitInterval.symm (halfTime t)) a := rfl

@[simp] private theorem unfoldDoubleCone_second (A : BasedSpace.{u}) (t : I) (a : A) :
    unfoldDoubleCone A (secondCone A (coneMk A (t, a))) = suspMk A (halfTime t) a := by
  change suspMk A (halfTime (unitInterval.symm (unitInterval.symm t))) a = _
  rw [unitInterval.symm_symm]

private def foldCylinder (A : BasedSpace.{u}) : C(I × A, doubleCone A) :=
  ⟨fun p => if (p.1 : ℝ) ≤ 1 / 2 then secondCone A (coneMk A (doubleTime p.1, p.2))
    else firstCone A (coneMk A (doubleTime (unitInterval.symm p.1), p.2)), by
    have hc := continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : I × A → I))
    refine Continuous.if_le ?_ ?_ hc continuous_const ?_
    · exact (secondCone A).hom.continuous.comp ((coneMk A).continuous.comp
        ((doubleTime.continuous.comp continuous_fst).prodMk continuous_snd))
    · exact (firstCone A).hom.continuous.comp ((coneMk A).continuous.comp
        ((doubleTime.continuous.comp (unitInterval.continuous_symm.comp continuous_fst)).prodMk
          continuous_snd))
    · intro p (hp : (p.1 : ℝ) = 1 / 2)
      rw [doubleTime_eq_one p.1 hp.ge,
        doubleTime_eq_one (unitInterval.symm p.1) (by rw [unitInterval.coe_symm_eq]; linarith)]
      exact (ConeTriad.includeAttachedCone_base (coneBase A) p.2).symm⟩

private theorem foldCylinder_early (A : BasedSpace.{u}) (t : I) (a : A)
    (h : (t : ℝ) ≤ 1 / 2) :
    foldCylinder A (t, a) = secondCone A (coneMk A (doubleTime t, a)) :=
  ite_eq_left h

private theorem foldCylinder_late (A : BasedSpace.{u}) (t : I) (a : A)
    (h : (1 / 2 : ℝ) ≤ t) :
    foldCylinder A (t, a) = firstCone A (coneMk A (doubleTime (unitInterval.symm t), a)) := by
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [foldCylinder_early _ _ _ ht, doubleTime_eq_one _ h,
      doubleTime_eq_one (unitInterval.symm t) (by rw [unitInterval.coe_symm_eq]; linarith)]
    exact (ConeTriad.includeAttachedCone_base (coneBase A) a).symm
  · exact ite_eq_right ht

private def foldDoubleCone (A : BasedSpace.{u}) : BasedMap (suspension A) (doubleCone A) :=
  suspDesc (foldCylinder A) (by
    rintro ⟨t, a⟩ (ht | ht | ha)
    · change t = 0 at ht
      subst t
      rw [foldCylinder_early _ _ _ (by norm_num), doubleTime_zero, coneMk_eq_point (Or.inl rfl)]
      exact (secondCone A).point_eq
    · change t = 1 at ht
      subst t
      rw [foldCylinder_late _ _ _ (by norm_num), unitInterval.symm_one, doubleTime_zero,
        coneMk_eq_point (Or.inl rfl)]
      exact (firstCone A).point_eq
    · change a = A.point at ha
      subst a
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [foldCylinder_early _ _ _ ht, coneMk_eq_point (Or.inr rfl)]
        exact (secondCone A).point_eq
      · rw [foldCylinder_late _ _ _ (le_of_not_ge ht), coneMk_eq_point (Or.inr rfl)]
        exact (firstCone A).point_eq)

private theorem foldDoubleCone_mk (A : BasedSpace.{u}) (t : I) (a : A) :
    foldDoubleCone A (suspMk A t a) = foldCylinder A (t, a) := rfl

private def doubleConeHomeomorph (A : BasedSpace.{u}) : doubleCone A ≃ₜ suspension A where
  toFun := unfoldDoubleCone A
  invFun := foldDoubleCone A
  left_inv := by
    intro z
    have hz : z ∈ range (firstCone A) ∪ range (secondCone A) := by
      rw [ConeTriad.mappingCone_cover]
      exact mem_univ z
    rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine Quotient.inductionOn x ?_
      rintro ⟨t, a⟩
      change foldDoubleCone A (unfoldDoubleCone A (firstCone A (coneMk A (t, a)))) =
        firstCone A (coneMk A (t, a))
      rw [unfoldDoubleCone_first, foldDoubleCone_mk]
      rw [foldCylinder_late _ _ _ (by rw [unitInterval.coe_symm_eq]; linarith [halfTime_le t]),
        unitInterval.symm_symm, doubleTime_halfTime]
    · refine Quotient.inductionOn x ?_
      rintro ⟨t, a⟩
      change foldDoubleCone A (unfoldDoubleCone A (secondCone A (coneMk A (t, a)))) =
        secondCone A (coneMk A (t, a))
      rw [unfoldDoubleCone_second, foldDoubleCone_mk, foldCylinder_early _ _ _ (halfTime_le t),
        doubleTime_halfTime]
  right_inv := by
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨t, a⟩
    change unfoldDoubleCone A (foldDoubleCone A (suspMk A t a)) = suspMk A t a
    rw [foldDoubleCone_mk]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [foldCylinder_early _ _ _ h, unfoldDoubleCone_second, halfTime_doubleTime _ h]
    · rw [foldCylinder_late _ _ _ (le_of_not_ge h), unfoldDoubleCone_first,
        halfTime_doubleTime _ (by rw [unitInterval.coe_symm_eq]; linarith [lt_of_not_ge h]),
        unitInterval.symm_symm]
  continuous_toFun := (unfoldDoubleCone A).hom.continuous
  continuous_invFun := (foldDoubleCone A).hom.continuous

private def collapseEarlyTime : C(I, I) :=
  ⟨fun t => unitInterval.symm (doubleTime (unitInterval.symm t)),
    unitInterval.continuous_symm.comp (doubleTime.continuous.comp unitInterval.continuous_symm)⟩

private theorem collapseEarlyTime_zero : collapseEarlyTime 0 = 0 := by
  change unitInterval.symm (doubleTime (unitInterval.symm 0)) = 0
  rw [unitInterval.symm_zero, doubleTime_eq_one _ (by norm_num), unitInterval.symm_one]

private theorem collapseEarlyTime_one : collapseEarlyTime 1 = 1 := by
  change unitInterval.symm (doubleTime (unitInterval.symm 1)) = 1
  rw [unitInterval.symm_one, doubleTime_zero, unitInterval.symm_zero]

private def squeezeSuspension (A : BasedSpace.{u}) : BasedMap (suspension A) (suspension A) :=
  suspDesc ⟨fun p => suspMk A (collapseEarlyTime p.1) p.2,
    (continuous_suspMk A).comp ((collapseEarlyTime.continuous.comp continuous_fst).prodMk
      continuous_snd)⟩
    (by rintro ⟨t, a⟩ (h | h | h)
        · exact suspMk_eq_point (Or.inl ((congrArg collapseEarlyTime h).trans collapseEarlyTime_zero))
        · exact suspMk_eq_point (Or.inr (Or.inl ((congrArg collapseEarlyTime h).trans collapseEarlyTime_one)))
        · exact suspMk_eq_point (Or.inr (Or.inr h)))

private theorem squeezeSuspension_isWeakEquivalence (A : BasedSpace.{u}) :
    IsWeakEquivalence (squeezeSuspension A).hom := by
  let l : C(I × (I × A), suspension A) :=
    ⟨fun p => suspMk A (Set.Icc.convexComb p.2.1 (collapseEarlyTime p.2.1) p.1) p.2.2,
      (continuous_suspMk A).comp ((Set.Icc.continuous_convexComb_prod.comp
        ((continuous_fst.comp continuous_snd).prodMk
          ((collapseEarlyTime.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
            continuous_fst))).prodMk (continuous_snd.comp continuous_snd))⟩
  let H := liftInterval (r := collapseRel (fun p : I × A =>
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 = A.point)) l (by
    intro t x y hxy
    have eq (p : I × A) (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = A.point) :
        l (t, p) = (suspension A).point := by
      change suspMk A (Set.Icc.convexComb p.1 (collapseEarlyTime p.1) t) p.2 = _
      rcases h with h | h | h
      · rw [h, collapseEarlyTime_zero, Set.Icc.convexComb_eq]
        exact suspMk_eq_point (Or.inl rfl)
      · rw [h, collapseEarlyTime_one, Set.Icc.convexComb_eq]
        exact suspMk_eq_point (Or.inr (Or.inl rfl))
      · exact suspMk_eq_point (Or.inr (Or.inr h))
    exact (eq x hxy.1).trans (eq y hxy.2).symm)
  have h : (ContinuousMap.id (suspension A)).Homotopic (squeezeSuspension A).hom := by
    refine ⟨⟨H, ?_, ?_⟩⟩
    · intro z
      refine Quot.inductionOn z ?_
      rintro ⟨t, a⟩
      change suspMk A (Set.Icc.convexComb t (collapseEarlyTime t) 0) a = suspMk A t a
      rw [Set.Icc.convexComb_zero]
    · intro z
      refine Quot.inductionOn z ?_
      rintro ⟨t, a⟩
      change suspMk A (Set.Icc.convexComb t (collapseEarlyTime t) 1) a =
        suspMk A (collapseEarlyTime t) a
      rw [Set.Icc.convexComb_one]
  exact (whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_of_homotopic h
    (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl (suspension A))))

private def collapseSecondCone (A : BasedSpace.{u}) : BasedMap (doubleCone A) (suspension A) :=
  (squeezeSuspension A).comp (unfoldDoubleCone A)

private theorem collapseSecondCone_restrict_first (A : BasedSpace.{u}) (x : reducedCone A) :
    collapseSecondCone A (firstCone A x) = coneToSuspension A x := by
  refine Quotient.inductionOn x ?_
  rintro ⟨t, a⟩
  change (squeezeSuspension A) (unfoldDoubleCone A (firstCone A (coneMk A (t, a)))) = _
  rw [unfoldDoubleCone_first]
  change suspMk A (unitInterval.symm (doubleTime (unitInterval.symm
    (unitInterval.symm (halfTime t))))) a = suspMk A (unitInterval.symm t) a
  rw [unitInterval.symm_symm, doubleTime_halfTime]

private theorem collapseSecondCone_on_second (A : BasedSpace.{u}) (x : reducedCone A) :
    collapseSecondCone A (secondCone A x) = (suspension A).point := by
  refine Quotient.inductionOn x ?_
  rintro ⟨t, a⟩
  change (squeezeSuspension A) (unfoldDoubleCone A (secondCone A (coneMk A (t, a)))) = _
  rw [unfoldDoubleCone_second]
  change suspMk A (unitInterval.symm (doubleTime (unitInterval.symm (halfTime t)))) a = _
  rw [doubleTime_eq_one _ (by rw [unitInterval.coe_symm_eq]; linarith [halfTime_le t]),
    unitInterval.symm_one]
  exact suspMk_eq_point (Or.inl rfl)

private theorem collapseSecondCone_isWeakEquivalence (A : BasedSpace.{u}) :
    IsWeakEquivalence (collapseSecondCone A).hom :=
  (whiteheadCompatibility _).mpr
    (P202.Topology.weakHomotopyEquivalence_comp (unfoldDoubleCone A).hom (squeezeSuspension A).hom
      (P202.Topology.homeomorph_weakHomotopyEquivalence (doubleConeHomeomorph A))
      ((whiteheadCompatibility _).mp (squeezeSuspension_isWeakEquivalence A)))

end DoubleCone


private theorem suspensionCollapse_factorization (A : BasedSpace.{u}) (n : ℕ) :
    (collapsePi (secondCone A) (collapseSecondCone A) (collapseSecondCone_on_second A) n).comp
      (mapRelativePi (coneBase A) (firstCone A) (ConeTriad.includeAttachedCone_base (coneBase A)) n) =
    collapsePi (coneBase A) (coneToSuspension A) (coneToSuspension_on_base A) n := by
  rw [collapsePi_comp]
  ext z
  refine Quotient.inductionOn z (fun g => ?_)
  apply congrArg Quotient.mk'
  exact GenLoop.ext _ _ (fun x => collapseSecondCone_restrict_first A
    ((g (Fin.init x)).val.2 (x (Fin.last (n + 1)))))

theorem suspensionRange : Specs.Expected.suspensionRange.{u} := by
  intro X c hX
  let A := X.toBasedSpace
  let : T2Space A := X.hausdorff
  obtain ⟨D, hD, hComp⟩ := ConeTriad.doubleConeComparison X
  obtain ⟨hp, hN, hM, hOpen⟩ := hComp
  have hc := cone_pairConnectedThrough A hX
  have he := attachedCone_range (coneBase A)
    (SpaceCofibers.ConeGeometry.coneBase_closedEmbedding A)
    hp hN hM hOpen (r := c + 1) (s := c + 1) (by omega) (by omega) hX.1 hc hc
  let := SpaceCofibers.ConeGeometry.coneContractible A
  have hq (n : ℕ) := collapsePi_bijective_of_contractible (secondCone A)
    (collapseSecondCone A) (collapseSecondCone_on_second A)
    (collapseSecondCone_isWeakEquivalence A) n
  constructor
  · intro n hn
    have hcomp := (hq n).comp (he.1 n (by omega))
    exact (suspendPositive_range_via_cone A n).1.mp (suspensionCollapse_factorization A n ▸ hcomp)
  · intro n hn
    have hcomp := (hq n).surjective.comp (he.2 n (by omega))
    exact (suspendPositive_range_via_cone A n).2.mp (suspensionCollapse_factorization A n ▸ hcomp)

end JointGeometry.RelativeExcision
