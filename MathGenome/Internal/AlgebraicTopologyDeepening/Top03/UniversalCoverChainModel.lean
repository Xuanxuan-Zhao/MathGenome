import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.UniversalCoverChainModel
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.UniversalCoverDeckAction
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.LocalMonodromy
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.LocalSingularComplexes
import MathGenome.Internal.AlgebraCore.P103.Ch01.BalancedTensor
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace Top03.UniversalCoverChainModel

open CategoryTheory Opposite P202.Cellular P202Specs.Topology
open Top03.UniversalCoverDeckAction
open Top03Specs.LocalSingular
open Top03Specs.UniversalCoverChainModel
open P202Specs.SingularChains (Simplex boundary face degreeEmbedding)
open scoped Simplicial MonoidAlgebra
open Classical
open private rightSimplex_vertex from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.UniversalCoverDeckAction

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u v
variable {X : Type u} [TopologicalSpace X] {b : X} {hc : DeckContinuous b}
variable {L K : Top03Specs.LocalSystem.{u,v} (TopCat.of X)}

private abbrev basisChain {n : ℕ} (s : Simplex (CoverCat b) n) : CoverChains b n :=
  Finsupp.single s 1

private def coverProjection (hp : Covering (endpoint b)) : CoverCat b ⟶ TopCat.of X :=
  TopCat.ofHom ⟨endpoint b, P202.Topology.coveringContinuous _ _ _ hp⟩

private abbrev project (hp : Covering (endpoint b)) {n : ℕ}
    (s : Simplex (CoverCat b) n) : Simplex (TopCat.of X) n :=
  Top03Specs.LocalSingular.postcompose (coverProjection hp) s

private def pointPath (q : Cover b) : PathClass b (endpoint b q) :=
  (pathClassBijective b _).surjective ⟨q, rfl⟩ |>.choose

private theorem pointPath_spec (q : Cover b) : (pathPoint (pointPath q)).val = q :=
  congrArg Subtype.val ((pathClassBijective b _).surjective ⟨q, rfl⟩ |>.choose_spec)

variable (hp : Covering (endpoint b))

private abbrev simplexPath {n : ℕ} (s : Simplex (CoverCat b) n) :
    PathClass b (realize (project hp s) (initial (op ⦋n⦌))) :=
  pointPath (realize s (initial (op ⦋n⦌)))

private abbrev τ (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) {n : ℕ}
    (s : Simplex (CoverCat b) n) :=
  Top03Specs.LocalSystem.transport L (simplexPath hp s)

private theorem project_face {n : ℕ} (i : Fin (n+2)) (s : Simplex (CoverCat b) (n+1)) :
    project hp (face i s) = face i (project hp s) :=
  congrArg (fun f :
    Index (CoverCat b) (op ⦋n+1⦌) ⟶ Index (TopCat.of X) (op ⦋n⦌) => f s)
    ((TopCat.toSSet.map (coverProjection hp)).naturality (SimplexCategory.δ i).op)

/-- Projecting the lifted face path appends the corresponding base edge to the
class of the initial lifted vertex. -/
private theorem path_transport_face
    [LocallyPathConnectedSpace X] (hs : P202Specs.Topology.SemilocallySimplyConnected X)
    [SimplyConnectedSpace (Cover b)] {n : ℕ} (i : Fin (n+2))
    (s : Simplex (CoverCat b) (n+1)) :
    FundamentalGroupoid.fromPath (simplexPath hp (face i s)) =
      FundamentalGroupoid.fromPath (simplexPath hp s) ≫
        (FundamentalGroupoid.map (coverProjection hp).hom).map
          (simplexArrow (SimplexCategory.δ i).op s) := by
  let H : Subgroup (Pi1 X b) := ⊥
  let q := realize s (initial (op ⦋n+1⦌))
  let r := realize (face i s) (initial (op ⦋n⦌))
  obtain ⟨a, ha⟩ := Quotient.exists_rep (pointPath q)
  obtain ⟨c, hc'⟩ := Quotient.exists_rep (pointPath r)
  have makeLift (z : Cover b) (d : Path b (endpoint b z))
      (hd : Path.Homotopic.Quotient.mk d = pointPath z) :
      ∃ D : Path (SubgroupCover.basepoint H) z,
        D.map (coverProjection hp).hom.continuous = d := by
    let D : Path (SubgroupCover.basepoint H) z :=
      { toContinuousMap := ⟨SubgroupCover.prefixClasses H d,
          P202.Topology.SubgroupCoverConstruction.prefixClasses_continuous H hs d⟩
        source' := P202.Topology.SubgroupCoverConstruction.prefixClasses_zero H d
        target' := by
          rw [P202.Topology.SubgroupCoverConstruction.prefixClasses_one]
          exact (congrArg (fun a => (pathPoint a).val) hd).trans (pointPath_spec z) }
    exact ⟨D, by ext t; rfl⟩
  obtain ⟨A, hA⟩ := makeLift q a ha
  obtain ⟨C, hC⟩ := makeLift r c hc'
  have heq : (FundamentalGroupoid.fromPath (X := Cover b) ⟦C⟧) =
      FundamentalGroupoid.fromPath ⟦A⟧ ≫ simplexArrow (SimplexCategory.δ i).op s :=
    @Subsingleton.elim (PathClass (SubgroupCover.basepoint H) r) inferInstance _ _
  have heq' := congrArg (fun f => (FundamentalGroupoid.map (coverProjection hp).hom).map f) heq
  rw [Functor.map_comp] at heq'
  change FundamentalGroupoid.fromPath ⟦C.map (coverProjection hp).hom.continuous⟧ =
    FundamentalGroupoid.fromPath ⟦A.map (coverProjection hp).hom.continuous⟧ ≫ _ at heq'
  rw [hC, hA] at heq'
  change (⟦c⟧ : PathClass b (endpoint b r)) =
    Path.Homotopic.Quotient.trans ⟦a⟧ _ at heq'
  rw [hc', ha] at heq'
  exact heq'


private abbrev BS (n : ℕ) := Simplex (TopCat.of X) n

private def asLift {n : ℕ} (t : Simplex (CoverCat b) n) :
    Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) (project hp t) :=
  ⟨t, fun _ => rfl⟩

private def chooseLift [CWStructure X] [PreconnectedSpace X] (hc : DeckContinuous b) {n : ℕ}
    (s : BS (X := X) n) : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s :=
  (simplexTorsor b hc s).1.some

private def liftPath {n : ℕ} {s : BS (X := X) n}
    (t : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s) :
    PathClass b (vertex s 0) :=
  (pathClassBijective b _).surjective (Top03.SingularSimplexLifts.initialLift _ s t) |>.choose

private theorem liftPath_spec {n : ℕ} {s : BS (X := X) n}
    (t : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s) :
    (pathPoint (liftPath t)).val = vertex t.val 0 :=
  congrArg Subtype.val ((pathClassBijective b _).surjective
    (Top03.SingularSimplexLifts.initialLift _ s t) |>.choose_spec)

private theorem liftPath_asLift {n : ℕ} (t : Simplex (CoverCat b) n) :
    liftPath (asLift hp t) = simplexPath hp t := by
  apply (pathClassBijective b _).injective
  exact Subtype.ext ((liftPath_spec _).trans (pointPath_spec _).symm)

private theorem project_eq {n : ℕ} {s : BS (X := X) n}
    (t : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s) :
    project hp t.val = s := by
  apply (P202Specs.SingularChains.simplexEquiv _ n).injective
  ext x
  exact t.property x

private abbrev transportLift (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X))
    {n : ℕ} {s : BS (X := X) n}
    (t : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s) :=
  Top03Specs.LocalSystem.transport L (liftPath t)

private theorem liftPath_right {n : ℕ} {s : BS (X := X) n}
    (t t' : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s)
    (g : FundamentalGroup X b) (h : rightSimplex hc t.val g = t'.val) :
    liftPath t' = g.toPath.trans (liftPath t) := by
  apply (pathClassBijective b _).injective
  apply Subtype.ext
  rw [liftPath_spec, ← deckPathClass, liftPath_spec, ← h]
  exact rightSimplex_vertex hc n t.val g 0

private theorem transportLift_right {n : ℕ} {s : BS (X := X) n}
    (t t' : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s)
    (g : FundamentalGroup X b) (h : rightSimplex hc t.val g = t'.val) (a : V b L) :
    transportLift L t' a = transportLift L t
      ((MonoidAlgebra.of ℤ (FundamentalGroup X b) g) • a) := by
  rw [Top03.LocalMonodromy.evaluate_action]
  exact congrArg (fun f : Top03Specs.LocalSystem.fiber L b ≃ₗ[ℤ]
    Top03Specs.LocalSystem.fiber L (vertex s 0) => f a)
    ((congrArg (Top03Specs.LocalSystem.transport L) (liftPath_right t t' g h)).trans
      (Top03.LocalSystem.transport_trans L _ _))

private def sendSimplex (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X))
    {n : ℕ} (t : Simplex (CoverCat b) n) :
    Top03Specs.LocalSystem.fiber L b →ₗ[ℤ] ChainTerm L (op ⦋n⦌) :=
  (generator L (project hp t)).comp (τ hp L t).toLinearMap

private theorem sendSimplex_lift {n : ℕ} {s : BS (X := X) n}
    (t : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s) (a : V b L) :
    sendSimplex hp L t.val a = generator L s (transportLift L t a) := by
  generalize ht : t.val = z
  have h := project_eq hp t
  rw [ht] at h
  subst s
  have ht' : t = asLift hp z := Subtype.ext ht
  subst t
  change generator L (project hp z) (Top03Specs.LocalSystem.transport L (simplexPath hp z) a) =
    generator L (project hp z) (Top03Specs.LocalSystem.transport L (liftPath (asLift hp z)) a)
  rw [liftPath_asLift hp z]
  rfl

private def intLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [m : Module ℤ M] [n : Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toAddHom := f.toAddHom
  map_smul' k x := by
    change f (m.smul k x) = n.smul k (f x)
    simp only [int_smul_eq_zsmul, map_zsmul]

private def chainForward (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) (n : ℕ) :
    V b L →+ (CoverChains b n →ₗ[ℤ] ChainTerm L (op ⦋n⦌)) :=
  AddMonoidHom.mk' (fun a => Finsupp.linearCombination ℤ (fun t => sendSimplex hp L t a)) (by
    intro a a'
    apply Finsupp.lhom_ext
    intro t k
    simp [Finsupp.linearCombination_single, smul_add])

@[simp] private theorem chainForward_single {n : ℕ} (s : Simplex (CoverCat b) n)
    (k : ℤ) (a : V b L) :
    chainForward hp L n a (Finsupp.single s k) = k • sendSimplex hp L s a :=
  by
    rw [← int_smul_eq_zsmul (chainTermModule L (op ⦋n⦌))]
    exact Finsupp.linearCombination_single ℤ (v := fun t => sendSimplex hp L t a) k s


private theorem groupRing_ext {M : Type*} [AddCommGroup M]
    (f g : GroupRing b →+ M)
    (h : ∀ x, f (MonoidAlgebra.of ℤ (FundamentalGroup X b) x) =
      g (MonoidAlgebra.of ℤ (FundamentalGroup X b) x)) (r : GroupRing b) : f r = g r := by
  induction r using MonoidAlgebra.induction_on with
  | of x => exact h x
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul k x hx => simpa only [map_zsmul] using congrArg (fun y : M => k • y) hx

private theorem sendSimplex_right {n : ℕ} (t : Simplex (CoverCat b) n)
    (g : FundamentalGroup X b) (a : V b L) :
    sendSimplex hp L (rightSimplex hc t g) a =
      sendSimplex hp L t ((MonoidAlgebra.of ℤ (FundamentalGroup X b) g) • a) := by
  let l := asLift hp t
  let l' : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) (project hp t) :=
    ⟨rightSimplex hc t g, (simplexAction b hc n).2.2 _ l g⟩
  change sendSimplex hp L l'.val a = sendSimplex hp L l.val _
  rw [sendSimplex_lift, sendSimplex_lift, transportLift_right l l' g rfl]

/-- Extend the deck-transport identity from individual simplices and loops to
chains and the whole group ring. -/
private theorem chainForward_balance (A : ChainActions b hc) {n : ℕ}
    (r : GroupRing b) (c : CoverChains b n) (a : V b L) :
    chainForward hp L n a (A.right n (MulOpposite.op r) c) =
      chainForward hp L n (r • a) c := by
  let f : GroupRing b →+ ChainTerm L (op ⦋n⦌) :=
    AddMonoidHom.mk' (fun x => chainForward hp L n a (A.right n (MulOpposite.op x) c))
      (by intro x y; simp)
  let g : GroupRing b →+ ChainTerm L (op ⦋n⦌) :=
    AddMonoidHom.mk' (fun x => chainForward hp L n (x • a) c)
      (by intro x y; simp [add_smul])
  refine groupRing_ext f g (fun x => ?_) r
  change chainForward hp L n a (A.right n (MulOpposite.op (MonoidAlgebra.of _ _ x)) c) = _
  rw [A.right_generator]
  change ((chainForward hp L n a).comp (rightChain hc n x)) c =
    chainForward hp L n ((MonoidAlgebra.of ℤ (FundamentalGroup X b) x) • a) c
  congr 1
  apply Finsupp.lhom_ext
  intro t k
  rw [LinearMap.comp_apply, rightChainOnSimplex b hc n t x k, chainForward_single,
    chainForward_single, sendSimplex_right]

private def tensorForward (A : ChainActions b hc) (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X))
    (n : ℕ) : tensorTerm A L n →ₗ[ℤ] ChainTerm L (op ⦋n⦌) :=
  letI := A.rightModule n
  intLinear (P103.BalancedTensor.lift <| P103.BalancedTensor.Pairing.ofFun
    (fun c a => chainForward hp L n a c)
    (by intros; simp)
    (by intros; simp)
    (chainForward_balance hp A))

private theorem tensorForward_pure (A : ChainActions b hc) {n : ℕ}
    (c : CoverChains b n) (a : V b L) :
    tensorForward hp A L n (pure A L c a) = chainForward hp L n a c := rfl

private theorem tensorForward_lift (A : ChainActions b hc) {n : ℕ} {s : BS (X := X) n}
    (t : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s) (a : V b L) :
    tensorForward hp A L n (pure A L (basisChain t.val) a) =
      generator L s (transportLift L t a) := by
  rw [tensorForward_pure, chainForward_single, one_smul, sendSimplex_lift]

private def tensorBack [CWStructure X] [PreconnectedSpace X] (A : ChainActions b hc)
    (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) (n : ℕ) :
    ChainTerm L (op ⦋n⦌) →ₗ[ℤ] tensorTerm A L n :=
  letI := A.rightModule n
  DirectSum.toModule ℤ _ _ fun s =>
    intLinear (((P103.BalancedTensor.pairing (R := GroupRing b)).toBiadditive
      (basisChain (chooseLift hc s).val)).comp
      (transportLift L (chooseLift hc s)).symm.toLinearMap.toAddMonoidHom)

private theorem tensorBack_generator [CWStructure X] [PreconnectedSpace X]
    (A : ChainActions b hc) {n : ℕ} (s : BS (X := X) n) (a : Fiber L s) :
    tensorBack A L n (generator L s a) =
      pure A L (basisChain (chooseLift hc s).val) ((transportLift L (chooseLift hc s)).symm a) :=
  DirectSum.toModule_lof _ _ _

private theorem pure_right (A : ChainActions b hc) {n : ℕ}
    (t : Simplex (CoverCat b) n) (g : FundamentalGroup X b) (a : V b L) :
    pure A L (basisChain (rightSimplex hc t g)) a =
      pure A L (basisChain t) ((MonoidAlgebra.of ℤ (FundamentalGroup X b) g) • a) := by
  letI := A.rightModule n
  have h := P103.BalancedTensor.balance (MonoidAlgebra.of ℤ (FundamentalGroup X b) g)
    (basisChain t) a
  change pure A L (A.right n (MulOpposite.op (MonoidAlgebra.of _ _ g)) (basisChain t)) a = _ at h
  rwa [A.right_generator, rightChainOnSimplex] at h

private theorem tensorBack_lift [CWStructure X] [PreconnectedSpace X]
    (A : ChainActions b hc) {n : ℕ} {s : BS (X := X) n}
    (t : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s) (a : V b L) :
    tensorBack A L n (generator L s (transportLift L t a)) =
      pure A L (basisChain t.val) a := by
  obtain ⟨g, hg, _⟩ := (simplexTorsor b hc s).2 (chooseLift hc s) t
  rw [tensorBack_generator, transportLift_right (chooseLift hc s) t g hg,
    LinearEquiv.symm_apply_apply, ← pure_right, hg]

private theorem tensor_ext {M : Type*} [AddCommGroup M] [Module ℤ M]
    (A : ChainActions b hc) {n : ℕ} {f g : tensorTerm A L n →ₗ[ℤ] M}
    (h : ∀ (s : Simplex (CoverCat b) n) (a : V b L),
      f (pure A L (basisChain s) a) = g (pure A L (basisChain s) a)) : f = g := by
  letI := A.rightModule n
  apply LinearMap.toAddMonoidHom_injective
  apply P103.BalancedTensor.hom_ext
  intro c a
  let j : CoverChains b n →ₗ[ℤ] tensorTerm A L n :=
    ((P103.BalancedTensor.pairing (R := GroupRing b)).toBiadditive.flip a).toIntLinearMap
  change (f.comp j) c = (g.comp j) c
  suffices hh : f.comp j = g.comp j by rw [hh]
  apply Finsupp.lhom_ext
  intro s k
  have hk : Finsupp.single s k = k • basisChain s := by simp [Finsupp.smul_single]
  rw [hk, map_zsmul, map_zsmul]
  exact congrArg (fun z : M => k • z) (h s a)

private def tensorEquiv [CWStructure X] [PreconnectedSpace X] (A : ChainActions b hc)
    (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) (n : ℕ) :
    tensorTerm A L n ≃ₗ[ℤ] ChainTerm L (op ⦋n⦌) :=
  LinearEquiv.ofLinearMap (tensorForward hp A L n) (tensorBack A L n)
    (by
      apply DirectSum.linearMap_ext
      intro s
      ext a : 1
      change tensorForward hp A L n (tensorBack A L n (generator L s a)) = generator L s a
      rw [tensorBack_generator, tensorForward_lift, LinearEquiv.apply_symm_apply])
    (by
      apply tensor_ext A
      intro s a
      change tensorBack A L n (tensorForward hp A L n (pure A L (basisChain (asLift hp s).val) a)) = _
      rw [tensorForward_lift hp A (asLift hp s), tensorBack_lift]
      rfl)

/-- Evaluating an equivariant map produces one value in each first-vertex fiber. -/
private def descend [CWStructure X] [PreconnectedSpace X]
    (A : ChainActions b hc) (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) (n : ℕ) :
    homTerm A L n →ₗ[ℤ] CochainTerm L (op ⦋n⦌) :=
  intLinear <| AddMonoidHom.mk'
    (fun h s => transportLift L (chooseLift hc s) (h (basisChain (chooseLift hc s).val)))
    (by
      intro h j
      funext s
      change transportLift L (chooseLift hc s) (_ + _) = _
      exact map_add _ _ _)

private theorem deck_eval (A : ChainActions b hc) {n : ℕ}
    (h : homTerm A L n) (t : Simplex (CoverCat b) n) (g : FundamentalGroup X b) :
    h (basisChain (rightSimplex hc t g)) =
      (MonoidAlgebra.of ℤ (FundamentalGroup X b) g⁻¹) • h (basisChain t) := by
  letI := A.leftModule n
  have he := h.map_smul (MonoidAlgebra.of ℤ (FundamentalGroup X b) g⁻¹) (basisChain t)
  change h (A.left n (MonoidAlgebra.of _ _ g⁻¹) (basisChain t)) = _ at he
  rwa [A.left_generator, inv_inv, rightChainOnSimplex b hc n] at he

private theorem descend_lift [CWStructure X] [PreconnectedSpace X]
    (A : ChainActions b hc) {n : ℕ} {s : BS (X := X) n}
    (h : homTerm A L n)
    (t : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s) :
    descend A L n h s = transportLift L t (h (basisChain t.val)) := by
  let t₀ := chooseLift hc s
  obtain ⟨g, hg, _⟩ := (simplexTorsor b hc s).2 t₀ t
  change transportLift L t₀ (h (basisChain t₀.val)) = _
  rw [transportLift_right t₀ t g hg, ← hg, deck_eval A h, ← mul_smul, ← map_mul,
    mul_inv_cancel, map_one, one_smul]

private def ascendValue {n : ℕ} (a : CochainTerm L (op ⦋n⦌)) (t : Simplex (CoverCat b) n) :
    V b L :=
  (τ hp L t).symm (a (project hp t))

private theorem ascendValue_lift {n : ℕ} {s : BS (X := X) n}
    (a : CochainTerm L (op ⦋n⦌))
    (t : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) s) :
    ascendValue hp a t.val = (transportLift L t).symm (a s) := by
  generalize ht : t.val = z
  have h := project_eq hp t
  rw [ht] at h
  subst s
  have ht' : t = asLift hp z := Subtype.ext ht
  subst t
  change (Top03Specs.LocalSystem.transport L (simplexPath hp z)).symm (a (project hp z)) =
    (Top03Specs.LocalSystem.transport L (liftPath (asLift hp z))).symm (a (project hp z))
  rw [liftPath_asLift hp z]
  rfl

private theorem ascendValue_right {n : ℕ} (a : CochainTerm L (op ⦋n⦌))
    (t : Simplex (CoverCat b) n) (g : FundamentalGroup X b) :
    ascendValue hp a (rightSimplex hc t g) =
      (MonoidAlgebra.of ℤ (FundamentalGroup X b) g⁻¹) • ascendValue hp a t := by
  let l := asLift hp t
  let l' : Top03.SingularSimplexLifts.Lifts (E := CoverCat b) (endpoint b) (project hp t) :=
    ⟨rightSimplex hc t g, (simplexAction b hc n).2.2 _ l g⟩
  change ascendValue hp a l'.val = (MonoidAlgebra.of ℤ (FundamentalGroup X b) g⁻¹) •
    ascendValue hp a l.val
  rw [ascendValue_lift, ascendValue_lift]
  apply (transportLift L l').injective
  rw [LinearEquiv.apply_symm_apply, transportLift_right l l' g rfl, ← mul_smul, ← map_mul,
    mul_inv_cancel, map_one, one_smul, LinearEquiv.apply_symm_apply]

private def ascendIntegral {n : ℕ} (a : CochainTerm L (op ⦋n⦌)) :
    CoverChains b n →ₗ[ℤ] V b L :=
  Finsupp.linearCombination ℤ (ascendValue hp a)

private theorem ascend_smul (A : ChainActions b hc) {n : ℕ} (a : CochainTerm L (op ⦋n⦌))
    (r : GroupRing b) (c : CoverChains b n) :
    ascendIntegral hp a (A.left n r c) = r • ascendIntegral hp a c := by
  let f : GroupRing b →+ V b L :=
    AddMonoidHom.mk' (fun x => ascendIntegral hp a (A.left n x c)) (by intro x y; simp)
  let g : GroupRing b →+ V b L :=
    AddMonoidHom.mk' (fun x => x • ascendIntegral hp a c) (by intro x y; simp [add_smul])
  refine groupRing_ext f g (fun x => ?_) r
  change ascendIntegral hp a (A.left n (MonoidAlgebra.of _ _ x) c) = _
  rw [A.left_generator]
  let m : V b L →+ V b L :=
    AddMonoidHom.mk' ((MonoidAlgebra.of ℤ (FundamentalGroup X b) x) • ·)
      (fun _ _ => smul_add _ _ _)
  change ((ascendIntegral hp a).comp (rightChain hc n x⁻¹)) c =
    ((intLinear m).comp (ascendIntegral hp a)) c
  congr 1
  apply Finsupp.lhom_ext
  intro t k
  simp only [LinearMap.comp_apply]
  rw [rightChainOnSimplex b hc n]
  change (Finsupp.linearCombination ℤ (ascendValue hp a)) (Finsupp.single _ k) =
    intLinear m ((Finsupp.linearCombination ℤ (ascendValue hp a)) (Finsupp.single _ k))
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, LinearMap.map_smul,
    ascendValue_right (hc := hc), inv_inv]
  rfl

private def ascend (A : ChainActions b hc) {n : ℕ} (a : CochainTerm L (op ⦋n⦌)) :
    homTerm A L n :=
  letI := A.leftModule n
  { toAddHom := (ascendIntegral hp a).toAddHom
    map_smul' := ascend_smul hp A a }

private theorem ascend_basis (A : ChainActions b hc) {n : ℕ}
    (a : CochainTerm L (op ⦋n⦌)) (t : Simplex (CoverCat b) n) :
    ascend hp A a (basisChain t) = ascendValue hp a t := by
  change (Finsupp.linearCombination ℤ (ascendValue hp a)) (Finsupp.single t 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem hom_ext (A : ChainActions b hc) {n : ℕ} {h j : homTerm A L n}
    (w : ∀ t : Simplex (CoverCat b) n, h (basisChain t) = j (basisChain t)) : h = j := by
  letI := A.leftModule n
  apply LinearMap.toAddMonoidHom_injective
  apply AddMonoidHom.toIntLinearMap_injective
  apply Finsupp.lhom_ext
  intro t k
  have he : Finsupp.single t k = k • basisChain t := by simp [Finsupp.smul_single]
  change h (Finsupp.single t k) = j (Finsupp.single t k)
  rw [he, map_zsmul, map_zsmul, w]

private def homEquiv [CWStructure X] [PreconnectedSpace X] (A : ChainActions b hc)
    (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) (n : ℕ) :
    homTerm A L n ≃ₗ[ℤ] CochainTerm L (op ⦋n⦌) :=
  { descend A L n with
    invFun := ascend hp A
    left_inv := by
      intro h
      apply hom_ext A
      intro t
      change ascend hp A (descend A L n h) (basisChain (asLift hp t).val) = _
      rw [ascend_basis, ascendValue_lift hp _ (asLift hp t), descend_lift A, LinearEquiv.symm_apply_apply]
      rfl
    right_inv := by
      intro a
      funext s
      change descend A L n (ascend hp A a) s = a s
      rw [descend_lift A _ (chooseLift hc s), ascend_basis, ascendValue_lift,
        LinearEquiv.apply_symm_apply] }


open private generator_arrow_congr cochain_arrow_congr postcompose_arrow
  from MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSingularComplexes
open private alternating_sum_apply from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.LocalSingularComplexes

private abbrev projectedArrow {n : ℕ} (i : Fin (n+2)) (s : Simplex (CoverCat b) (n+1)) :=
  (FundamentalGroupoid.map (coverProjection hp).hom).map
    (simplexArrow (SimplexCategory.δ i).op s)

private theorem transport_face [LocallyPathConnectedSpace X]
    (hs : SemilocallySimplyConnected X) [SimplyConnectedSpace (Cover b)]
    {n : ℕ} (i : Fin (n+2)) (s : Simplex (CoverCat b) (n+1))
    (a : Top03Specs.LocalSystem.fiber L b) :
    τ hp L (face i s) a = L.map (projectedArrow hp i s) (τ hp L s a) := by
  change L.map (FundamentalGroupoid.fromPath (simplexPath hp (face i s))) a =
    L.map (projectedArrow hp i s) (L.map (FundamentalGroupoid.fromPath (simplexPath hp s)) a)
  calc
    _ = L.map (FundamentalGroupoid.fromPath (simplexPath hp s) ≫ projectedArrow hp i s) a :=
      congrArg (fun f => L.map f a) (path_transport_face hp hs i s)
    _ = _ := by rw [L.map_comp]; rfl

private theorem transport_face_inv [LocallyPathConnectedSpace X]
    (hs : SemilocallySimplyConnected X) [SimplyConnectedSpace (Cover b)]
    {n : ℕ} (i : Fin (n+2)) (s : Simplex (CoverCat b) (n+1))
    (a : Fiber L (project hp (face i s))) :
    τ hp L s ((τ hp L (face i s)).symm a) = L.map (inv (projectedArrow hp i s)) a := by
  let v := (τ hp L (face i s)).symm a
  change τ hp L s v = _
  have ha : τ hp L (face i s) v = a := LinearEquiv.apply_symm_apply _ _
  rw [← ha, transport_face hp hs, ← ModuleCat.comp_apply, ← L.map_comp]
  simp

private theorem chain_face [LocallyPathConnectedSpace X]
    (hs : SemilocallySimplyConnected X) [SimplyConnectedSpace (Cover b)]
    {n : ℕ} (i : Fin (n+2)) (s : Simplex (CoverCat b) (n+1)) (a : V b L) :
    sendSimplex hp L (face i s) a =
      chainOperator L (SimplexCategory.δ i).op (sendSimplex hp L s a) := by
  change generator L (project hp (face i s)) (τ hp L (face i s) a) =
    chainOperator L (SimplexCategory.δ i).op (generator L (project hp s) (τ hp L s a))
  rw [chainOperator_generator, transport_face hp hs]
  exact generator_arrow_congr L (project hp s) _ _ (project_face hp i s)
    (postcompose_arrow (coverProjection hp) (SimplexCategory.δ i).op s) _

private theorem cochain_face [LocallyPathConnectedSpace X]
    (hs : SemilocallySimplyConnected X) [SimplyConnectedSpace (Cover b)]
    {n : ℕ} (i : Fin (n+2)) (s : Simplex (CoverCat b) (n+1))
    (a : CochainTerm L (op ⦋n⦌)) :
    τ hp L s (ascendValue hp a (face i s)) =
      cochainOperator L (SimplexCategory.δ i).op a (project hp s) := by
  change τ hp L s ((τ hp L (face i s)).symm (a (project hp (face i s)))) = _
  rw [transport_face_inv hp hs, cochainOperator_apply]
  exact cochain_arrow_congr L (project hp s) _ _ (project_face hp i s)
    (postcompose_arrow (coverProjection hp) (SimplexCategory.δ i).op s) a

private def tensorBoundary (A : ChainActions b hc)
    (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) (n : ℕ) :
    tensorTerm A L (n+1) →ₗ[ℤ] tensorTerm A L n :=
  letI := A.rightModule (n+1)
  letI := A.rightModule n
  intLinear (P103.BalancedTensor.map (rightBoundary A n) (LinearMap.id (R := GroupRing b)))

@[simp] private theorem tensorBoundary_pure (A : ChainActions b hc) (n : ℕ)
    (c : CoverChains b (n+1)) (a : V b L) :
    tensorBoundary A L n (pure A L c a) = pure A L (boundary ℤ ℤ (CoverCat b) n c) a := rfl

private def homBoundary (A : ChainActions b hc)
    (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) (n : ℕ) :
    homTerm A L n →ₗ[ℤ] homTerm A L (n+1) :=
  letI := A.leftModule n
  letI := A.leftModule (n+1)
  intLinear (AddMonoidHom.mk' (fun h => h.comp (leftBoundary A n))
    (by intro h j; ext c; rfl))

@[simp] private theorem homBoundary_apply (A : ChainActions b hc) (n : ℕ)
    (h : homTerm A L n) (c : CoverChains b (n+1)) :
    homBoundary A L n h c = h (boundary ℤ ℤ (CoverCat b) n c) := rfl

private theorem boundary_sq (n : ℕ) (c : CoverChains b (n+2)) :
    boundary ℤ ℤ (CoverCat b) n (boundary ℤ ℤ (CoverCat b) (n+1) c) = 0 := by
  have h := (P202Specs.SingularChains.complex ℤ ℤ (CoverCat b)).d_comp_d (n+2) (n+1) n
  exact congrArg (fun f => f c) h

private def tensorComplexNat (A : ChainActions b hc)
    (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) :
    ChainComplex (ModuleCat.{max u v} ℤ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℤ (tensorTerm A L n))
    (fun n => ModuleCat.ofHom (tensorBoundary A L n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply tensor_ext A
      intro t a
      change tensorBoundary A L n (tensorBoundary A L (n+1) (pure A L (basisChain t) a)) = 0
      rw [tensorBoundary_pure, tensorBoundary_pure, boundary_sq]
      letI := A.rightModule n
      exact P103.BalancedTensor.zero_tmul a)

private def homComplexNat (A : ChainActions b hc)
    (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) :
    CochainComplex (ModuleCat.{max u v} ℤ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℤ (homTerm A L n))
    (fun n => ModuleCat.ofHom (homBoundary A L n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro h
      letI := A.leftModule (n+2)
      apply LinearMap.ext
      intro c
      change homBoundary A L (n+1) (homBoundary A L n h) c = 0
      rw [homBoundary_apply, homBoundary_apply, boundary_sq, map_zero])


private theorem tensorComplexNat_d (A : ChainActions b hc)
    (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) (n : ℕ) :
    (tensorComplexNat A L).d (n+1) n = ModuleCat.ofHom (tensorBoundary A L n) :=
  ChainComplex.of_d (fun i => ModuleCat.of ℤ (tensorTerm A L i))
    (fun i => ModuleCat.ofHom (tensorBoundary A L i)) n

private theorem homComplexNat_d (A : ChainActions b hc)
    (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) (n : ℕ) :
    (homComplexNat A L).d n (n+1) = ModuleCat.ofHom (homBoundary A L n) :=
  CochainComplex.of_d (fun i => ModuleCat.of ℤ (homTerm A L i))
    (fun i => ModuleCat.ofHom (homBoundary A L i)) n

private theorem tensorForward_basis (A : ChainActions b hc) {n : ℕ}
    (t : Simplex (CoverCat b) n) (a : V b L) :
    tensorForward hp A L n (pure A L (basisChain t) a) = sendSimplex hp L t a := by
  rw [tensorForward_pure, chainForward_single, one_smul]

private theorem chain_d_nat (n : ℕ) (a : ChainTerm L (op ⦋n+1⦌)) :
    (chainsNat L).d (n+1) n a =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • chainOperator L (SimplexCategory.δ i).op a := by
  rw [show (chainsNat L).d (n+1) n = _ from
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq (simplicialChains L) n]
  exact alternating_sum_apply _ _

private theorem cochain_d_nat (n : ℕ) (a : CochainTerm L (op ⦋n⦌)) (s : BS (X := X) (n+1)) :
    (cochainsNat L).d n (n+1) a s =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • cochainOperator L (SimplexCategory.δ i).op a s := by
  have hd : (cochainsNat L).d n (n+1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicialCochains L) n :=
    CochainComplex.of_d (fun i ↦ (cosimplicialCochains L).obj ⦋i⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicialCochains L)) n
  rw [hd]
  change ((∑ i : Fin (n+2), (-1 : ℤ) ^ i.val •
    ModuleCat.ofHom (cochainOperator L (SimplexCategory.δ i).op)) a) s = _
  rw [alternating_sum_apply]
  simp only [Finset.sum_apply, Pi.smul_apply]
  rfl

private theorem tensor_comm [LocallyPathConnectedSpace X]
    (hs : SemilocallySimplyConnected X) [SimplyConnectedSpace (Cover b)] (A : ChainActions b hc)
    (n : ℕ) :
    ((chainsNat L).d (n+1) n).hom.comp (tensorForward hp A L (n+1)) =
      (tensorForward hp A L n).comp (tensorBoundary A L n) := by
  apply tensor_ext A
  intro t a
  change (chainsNat L).d (n+1) n (tensorForward hp A L (n+1) (pure A L (basisChain t) a)) =
    tensorForward hp A L n (tensorBoundary A L n (pure A L (basisChain t) a))
  rw [tensorForward_basis, tensorBoundary_pure, tensorForward_pure]
  rw [chain_d_nat, P202.SingularChains.boundary_single]
  simp only [map_sum, map_zsmul, chainForward_single, one_smul, chain_face hp hs]

private theorem descend_project [CWStructure X] [PreconnectedSpace X]
    (A : ChainActions b hc) {n : ℕ} (h : homTerm A L n) (t : Simplex (CoverCat b) n) :
    descend A L n h (project hp t) = τ hp L t (h (basisChain t)) := by
  rw [descend_lift A h (asLift hp t)]
  change Top03Specs.LocalSystem.transport L (liftPath (asLift hp t)) (h (basisChain t)) = _
  rw [liftPath_asLift hp t]
  rfl

private theorem hom_comm (hp : Covering (endpoint b)) [CWStructure X] [PreconnectedSpace X] [LocallyPathConnectedSpace X]
    (hs : SemilocallySimplyConnected X) [SimplyConnectedSpace (Cover b)]
    (A : ChainActions b hc) (n : ℕ) :
    ((cochainsNat L).d n (n+1)).hom.comp (descend A L n) =
      (descend A L (n+1)).comp (homBoundary A L n) := by
  apply LinearMap.ext
  intro h
  funext s
  obtain ⟨t, rfl⟩ : ∃ t, project hp t = s :=
    ⟨(chooseLift hc s).val, project_eq hp (chooseLift hc s)⟩
  change (cochainsNat L).d n (n+1) (descend A L n h) (project hp t) =
    descend A L (n+1) (homBoundary A L n h) (project hp t)
  rw [cochain_d_nat, descend_project hp, homBoundary_apply, P202.SingularChains.boundary_single]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← cochain_face hp hs, ascendValue, descend_project hp, LinearEquiv.symm_apply_apply]

private def tensorIsoNat [CWStructure X] [PreconnectedSpace X] [LocallyPathConnectedSpace X]
    (hs : SemilocallySimplyConnected X) [SimplyConnectedSpace (Cover b)]
    (A : ChainActions b hc) (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) :
    tensorComplexNat A L ≅ chainsNat L :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (tensorEquiv hp A L n).toModuleIso) (by
    intro i j hij
    change j + 1 = i at hij
    subst i
    rw [tensorComplexNat_d A L j]
    exact ModuleCat.hom_ext (tensor_comm hp hs A j))

private def homIsoNat [CWStructure X] [PreconnectedSpace X] [LocallyPathConnectedSpace X]
    (hs : SemilocallySimplyConnected X) [SimplyConnectedSpace (Cover b)]
    (A : ChainActions b hc) (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) :
    homComplexNat A L ≅ cochainsNat L :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (homEquiv hp A L n).toModuleIso) (by
    intro i j hij
    change i + 1 = j at hij
    subst j
    rw [homComplexNat_d A L i]
    exact ModuleCat.hom_ext (hom_comm hp hs A i))


private abbrev baseCoeff (η : L ⟶ K) : V b L →ₗ[GroupRing b] V b K :=
  ((Top03Specs.LocalMonodromy.evaluate b).map η).hom

private def tensorCoeffTerm (A : ChainActions b hc) (η : L ⟶ K) (n : ℕ) :
    tensorTerm A L n →ₗ[ℤ] tensorTerm A K n :=
  letI := A.rightModule n
  intLinear (P103.BalancedTensor.map LinearMap.id (baseCoeff (b := b) η))

private theorem tensorCoeffTerm_pure (A : ChainActions b hc) (η : L ⟶ K) {n : ℕ}
    (c : CoverChains b n) (a : V b L) :
    tensorCoeffTerm A η n (pure A L c a) = pure A K c (baseCoeff η a) := rfl

private def homCoeffTerm (A : ChainActions b hc) (η : L ⟶ K) (n : ℕ) :
    homTerm A L n →ₗ[ℤ] homTerm A K n :=
  letI := A.leftModule n
  intLinear (AddMonoidHom.mk' (fun h => (baseCoeff (b := b) η).comp h)
    (by
      intro h j
      ext c
      exact (baseCoeff (b := b) η).map_add (h c) (j c)))

private theorem homCoeffTerm_apply (A : ChainActions b hc) (η : L ⟶ K) {n : ℕ}
    (h : homTerm A L n) (c : CoverChains b n) :
    homCoeffTerm A η n h c = baseCoeff η (h c) := rfl

private theorem tensorCoeff_comm (A : ChainActions b hc) (η : L ⟶ K) (n : ℕ) :
    (chainsCoeffTerm η (op ⦋n⦌)).comp (tensorForward hp A L n) =
      (tensorForward hp A K n).comp (tensorCoeffTerm A η n) := by
  apply tensor_ext A
  intro t a
  let l := asLift hp t
  change chainsCoeffTerm η (op ⦋n⦌) (tensorForward hp A L n (pure A L (basisChain l.val) a)) =
    tensorForward hp A K n (tensorCoeffTerm A η n (pure A L (basisChain l.val) a))
  rw [tensorCoeffTerm_pure, tensorForward_lift hp A l, tensorForward_lift hp A l,
    chainsCoeffTerm_generator]
  exact congrArg (fun y => generator K (project hp t) y)
    (Top03.LocalSystem.hom_naturality η (liftPath l) a)

private theorem homCoeff_comm [CWStructure X] [PreconnectedSpace X]
    (A : ChainActions b hc) (η : L ⟶ K) (n : ℕ) :
    (cochainsCoeffTerm η (op ⦋n⦌)).comp (descend A L n) =
      (descend A K n).comp (homCoeffTerm A η n) := by
  apply LinearMap.ext
  intro h
  funext s
  let l := chooseLift hc s
  change cochainsCoeffTerm η (op ⦋n⦌) (descend A L n h) s =
    descend A K n (homCoeffTerm A η n h) s
  rw [cochainsCoeffTerm_apply, descend_lift A h l, descend_lift A _ l, homCoeffTerm_apply]
  exact Top03.LocalSystem.hom_naturality η (liftPath l) (h (basisChain l.val))

private theorem conjugate_component {ι : Type*} {shape : ComplexShape ι}
    {C D E F : HomologicalComplex (ModuleCat ℤ) shape}
    (e₁ : C ≅ E) (e₂ : D ≅ F) (f : E ⟶ F) (n : ι) (g : C.X n ⟶ D.X n)
    (w : e₁.hom.f n ≫ f.f n = g ≫ e₂.hom.f n) :
    (e₁.hom ≫ f ≫ e₂.inv).f n = g := by
  have hi := congrArg (fun k : D ⟶ D => k.f n) e₂.hom_inv_id
  change e₂.hom.f n ≫ e₂.inv.f n = 𝟙 _ at hi
  change e₁.hom.f n ≫ f.f n ≫ e₂.inv.f n = g
  rw [← Category.assoc, w, Category.assoc, hi, Category.comp_id]

private def buildModels [CWStructure X] [PreconnectedSpace X] [LocallyPathConnectedSpace X]
    (hs : SemilocallySimplyConnected X) [SimplyConnectedSpace (Cover b)]
    (A : ChainActions b hc) (hp : Covering (endpoint b)) : Models.{u,v} b where
  continuousDeck := hc
  actions := A
  tensor := tensorComplexNat A
  hom := homComplexNat A
  tensorModel L :=
    { degree := fun _ => Iso.refl _
      differential := by
        intro n c a
        rw [tensorComplexNat_d A L n]
        exact tensorBoundary_pure A n c a }
  homModel L :=
    { degree := fun _ => Iso.refl _
      differential := by
        intro n h c
        rw [homComplexNat_d A L n]
        exact homBoundary_apply A n h c }
  tensorIso := tensorIsoNat.{u,v} hp hs A
  homIso := homIsoNat.{u,v} hp hs A
  tensorFormula L n s t path h a := by
    have hpath : liftPath t = path := (pathClassBijective b _).injective
      (Subtype.ext ((liftPath_spec t).trans h.symm))
    change tensorForward hp A L n (pure A L (basisChain t.val) a) =
      generator L s (Top03Specs.LocalSystem.transport L path a)
    exact (tensorForward_lift hp A t a).trans
      (congrArg (fun p => generator L s (Top03Specs.LocalSystem.transport L p a)) hpath)
  homFormula L n s t path h f := by
    have hpath : liftPath t = path := (pathClassBijective b _).injective
      (Subtype.ext ((liftPath_spec t).trans h.symm))
    change descend A L n f s = Top03Specs.LocalSystem.transport L path (f (basisChain t.val))
    exact (descend_lift A f t).trans
      (congrArg (fun p => Top03Specs.LocalSystem.transport L p (f (basisChain t.val))) hpath)
  tensorCoeff {L K} η :=
    (tensorIsoNat.{u,v} hp hs A L).hom ≫ chainCoeffNat η ≫ (tensorIsoNat.{u,v} hp hs A K).inv
  homCoeff {L K} η :=
    (homIsoNat.{u,v} hp hs A L).hom ≫ cochainCoeffNat η ≫ (homIsoNat.{u,v} hp hs A K).inv
  tensorCoeffFormula {L K} η n c a := by
    have w := conjugate_component (tensorIsoNat.{u,v} hp hs A L) (tensorIsoNat.{u,v} hp hs A K)
      (chainCoeffNat η) n (ModuleCat.ofHom (tensorCoeffTerm A η n))
      (ModuleCat.hom_ext (tensorCoeff_comm hp A η n))
    change ((tensorIsoNat.{u,v} hp hs A L).hom ≫ chainCoeffNat η ≫ (tensorIsoNat.{u,v} hp hs A K).inv).f n
      (pure A L c a) = _
    rw [w]
    exact tensorCoeffTerm_pure A η c a
  homCoeffFormula {L K} η n h c := by
    have w := conjugate_component (homIsoNat.{u,v} hp hs A L) (homIsoNat.{u,v} hp hs A K)
      (cochainCoeffNat η) n (ModuleCat.ofHom (homCoeffTerm A η n))
      (ModuleCat.hom_ext (homCoeff_comm A η n))
    change (show homTerm A K n from
      ((homIsoNat.{u,v} hp hs A L).hom ≫ cochainCoeffNat η ≫ (homIsoNat.{u,v} hp hs A K).inv).f n h) c = _
    rw [w]
    exact homCoeffTerm_apply A η h c
  tensorNatural η := by simp
  homNatural η := by simp

/-- For a based connected CW complex, the path-class universal cover computes
local-coefficient chains by balanced tensor and cochains by equivariant Hom. -/
theorem comparison : Top03Specs.UniversalCoverChainModel.Comparison.{u,v} := by
  intro X _ _ _ b
  obtain ⟨hloc, hsemi⟩ := CWCoveringHypotheses.localCoveringConditions X
  letI : LocallyPathConnectedSpace X := hloc
  let hcover := universalCover.{u,u} X b
  letI : SimplyConnectedSpace (Cover b) := hcover.2.1
  let hc := continuousDeck b
  exact ⟨buildModels hsemi (chainActions b hc).some hcover.1⟩

end Top03.UniversalCoverChainModel
