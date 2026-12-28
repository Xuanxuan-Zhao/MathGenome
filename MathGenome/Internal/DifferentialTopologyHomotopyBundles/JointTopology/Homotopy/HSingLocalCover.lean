import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSingLocalCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.UniversalCoverChainModel
import Batteries.Tactic.OpenPrivate
noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SingularChains (Simplex)
open Top03.UniversalCoverDeckAction Top03Specs.UniversalCoverChainModel
open Top03Specs.LocalSingular (vertex postcompose)
open Top03Specs.LocalSystem (transport)
open JointTopology.LocalSystems hiding transport
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JointTopology.Homotopy.HSingLocalCover
universe u v
open private chain_d_nat cochain_d_nat liftPath liftPath_spec from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.UniversalCoverChainModel
open scoped Simplicial

section
variable {X : Type u} [TopologicalSpace X] {b : X} (L : integral.{v,u} X)
  (p q : ∀ x : FundamentalGroupoid X, FundamentalGroupoid.mk b ≅ x)

def inCoordinates : integral.{v,u} X where
  obj _ := L.obj ⟨b⟩
  map {x y} f := L.map ((p x).hom ≫ f ≫ (p y).inv)
  map_id x := by simp
  map_comp f g := by simp

def fromCoordinates : inCoordinates L p ≅ L :=
  NatIso.ofComponents (fun x => L.mapIso (p x)) (by
    intro x y f
    simp [inCoordinates])

def changePaths : inCoordinates L p ≅ inCoordinates L q :=
  fromCoordinates L p ≪≫ (fromCoordinates L q).symm

end

theorem choices : choicesType.{u,v} := by
  refine ⟨Top03.LocalMonodromy.monodromy, ?_⟩
  intro X _ b L p
  refine ⟨inCoordinates L p, fromCoordinates L p, fun _ => Iso.refl _, ?_, ?_⟩
  · intro x
    rw [Iso.refl_hom, Category.id_comp]
    rfl
  · intro x y f
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl

theorem action : actionType.{u,v} := by
  intro P b M L g
  refine ⟨?_, ?_, ?_⟩
  · intro q
    obtain ⟨⟨x,p⟩,rfl⟩ := (HCover.identification b).2 q
    exact (deckPathClass p g.unop).trans (HCover.prependClass g p).symm
  · intro x p a
    exact congrArg (fun e => LinearEquiv.symm e a) (Top03.LocalSystem.transport_trans L (pathClass g) p)
  intro n c
  constructor
  · intro a
    let := M.actions.rightModule n
    rw [← M.actions.right_generator]
    exact congrArg (relations (P := P) M L n).mkQ
      ((P103.BalancedTensor.balance (MonoidAlgebra.of ℤ _ g.unop) c a).trans
        (congrArg (Top03Specs.UniversalCoverChainModel.pure M.actions L c)
          (Top03.LocalMonodromy.evaluate_action b L g.unop a)))
  · intro h
    let := M.actions.leftModule n
    have he := M.actions.left_generator n g.unop⁻¹
    rw [inv_inv] at he
    rw [← he, ← Top03.LocalSystem.transport_symm]
    exact (h.map_smul (MonoidAlgebra.of ℤ _ g.unop⁻¹) c).trans
      (Top03.LocalMonodromy.evaluate_action b L g.unop⁻¹ (h c))

theorem natural : naturalType.{u,v} := by
  intro P Q f b M N L K C D n s t p ht r hr
  constructor
  · intro η a
    rw [C.send n s t p ht, D.send n _ r _ hr]
    change project Q K n (push f.map η n _) = _
    rw [Compare.push_gen]
    exact congrArg (fun x => project Q K n (generator K (postcompose f.map s) x))
      (Top03.LocalSystem.hom_naturality η p a)
  · intro η z
    rw [C.eval n s t p ht, D.eval n _ r _ hr]
    apply (transport L p).injective
    rw [LinearEquiv.apply_symm_apply]
    have h := Top03.LocalSystem.hom_naturality η p ((transport K (p.map f.map.hom)).symm (z.val (postcompose f.map s)))
    change η.app ⟨vertex s 0⟩ (transport K (p.map f.map.hom) _) = _ at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h

variable {P : Pair.{u}} {b : P.space} (M : Models.{u,v} b) (L : integral.{v,u} P.space)


abbrev equivToChain {R : Type} [CommRing R] {X : TopCat.{u}} (A : System.{0,v} R X) (n : ℕ) (B : Type*) [AddCommGroup B] [Module R B] := B ≃ₗ[R] Chain A n
abbrev equivToCochain {R : Type} [CommRing R] {X : TopCat.{u}} (A : System.{0,v} R X) (n : ℕ) (B : Type*) [AddCommGroup B] [Module R B] := B ≃ₗ[R] Cochain A n
private def E (n : ℕ) : equivToChain L n (tensorTerm M.actions L n) :=
  (((M.tensorModel L).degree n).symm ≪≫ (HomologicalComplex.eval _ _ n).mapIso (M.tensorIso L)).toLinearEquiv

private def D (n : ℕ) : equivToCochain L n (homTerm M.actions L n) :=
  (((M.homModel L).degree n).symm ≪≫ (HomologicalComplex.eval _ _ n).mapIso (M.homIso L)).toLinearEquiv

attribute [local instance 2000] DirectSum.instModule Pi.module
private theorem tensorSupport [CWStructure P.space] [ConnectedSpace P.space] (n : ℕ) :
    (relations (P := P) M L n).map (E M L n).toLinearMap = supported P L n := by
  unfold relations supported
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨s, hs, t, a, rfl⟩, rfl⟩
    exact ⟨s, hs, _, (M.tensorFormula L n s t _ (liftPath_spec t) a).symm⟩
  · rintro ⟨s, hs, a, rfl⟩
    obtain ⟨t⟩ := (simplexTorsor b M.continuousDeck s).1
    let p := liftPath t
    refine ⟨_, ⟨s, hs, t, (transport L p).symm a, rfl⟩, ?_⟩
    exact (M.tensorFormula L n s t p (liftPath_spec t) _).trans
      (congrArg (generator L s) ((transport L p).apply_symm_apply a))

private theorem homSupport [CWStructure P.space] [ConnectedSpace P.space] (n : ℕ) :
    (annihilator (P := P) M L n).map (D M L n).toLinearMap = vanishing P L n := by
  ext z
  constructor
  · rintro ⟨h, hh, rfl⟩ s hs
    obtain ⟨t⟩ := (simplexTorsor b M.continuousDeck s).1
    exact (M.homFormula L n s t _ (liftPath_spec t) h).trans
      (by rw [show h (Finsupp.single t.val 1) = 0 from hh s hs t, map_zero])
  · intro hz
    refine ⟨(D M L n).symm z, ?_, (D M L n).apply_symm_apply z⟩
    intro s hs t
    apply (transport L (liftPath t)).injective
    rw [map_zero]
    exact (M.homFormula L n s t _ (liftPath_spec t) _).symm.trans
      ((congrFun ((D M L n).apply_symm_apply z) s).trans (hz s hs))

open Top03Specs.LocalSingular (chainsNat cochainsNat)
private theorem chainDiff (n : ℕ) (x : Chain L (n+1)) :
    boundary L n x = (chainsNat L).d (n+1) n x := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp only [map_zero]
  · intro s a
    change boundary L n (generator L s a) = _
    rw [Compare.boundary_gen, chain_d_nat (L := L)]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun y : Chain L n => (-1 : ℤ)^i.val • y)
      (Top03Specs.LocalSingular.chainOperator_generator L (SimplexCategory.δ i).op s a).symm
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]

private theorem cochainDiff (n : ℕ) (x : Cochain L n) :
    coboundary L n x = (cochainsNat L).d n (n+1) x := by
  funext s
  rw [Compare.coboundary_eval, cochain_d_nat (L := L)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Top03Specs.LocalSingular.cochainOperator_apply, ← Groupoid.inv_eq_inv]
  rfl

private theorem tensorDiff (n : ℕ) (c : CoverChains b (n+1)) (a : V b L) :
    boundary L n (E M L (n+1) (Top03Specs.UniversalCoverChainModel.pure M.actions L c a)) =
      E M L n (Top03Specs.UniversalCoverChainModel.pure M.actions L (P202Specs.SingularChains.boundary ℤ ℤ (CoverCat b) n c) a) := by
  rw [chainDiff, ← (M.tensorModel L).differential n c a]
  let y := ((M.tensorModel L).degree (n+1)).inv (Top03Specs.UniversalCoverChainModel.pure M.actions L c a)
  change (chainsNat L).d (n+1) n ((M.tensorIso L).hom.f (n+1) y) =
    (M.tensorIso L).hom.f n (((M.tensorModel L).degree n).inv
      (((M.tensorModel L).degree n).hom ((M.tensor L).d (n+1) n y)))
  rw [Iso.hom_inv_id_apply, ← ModuleCat.comp_apply, (M.tensorIso L).hom.comm]
  rfl

private theorem homDiff (n : ℕ) (z : Cochain L n) (c : CoverChains b (n+1)) :
    (D M L (n+1)).symm (coboundary L n z) c =
      (D M L n).symm z (P202Specs.SingularChains.boundary ℤ ℤ (CoverCat b) n c) := by
  rw [cochainDiff, ← (M.homModel L).differential n ((D M L n).symm z) c]
  change ((M.homModel L).degree (n+1)).hom
    ((M.homIso L).inv.f (n+1) ((cochainsNat L).d n (n+1) z)) c =
    ((M.homModel L).degree (n+1)).hom ((M.hom L).d n (n+1)
      (((M.homModel L).degree n).inv (((M.homModel L).degree n).hom
        ((M.homIso L).inv.f n z)))) c
  rw [Iso.hom_inv_id_apply, ← ModuleCat.comp_apply (f := (M.homIso L).inv.f n),
    (M.homIso L).inv.comm]
  rfl

private def quotientAdd {R A B : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (e : A ≃ₗ[R] B) {p : Submodule R A} {q : Submodule R B}
    (h : p.map e.toLinearMap = q) : (A ⧸ p) ≃+ (B ⧸ q) :=
  (Submodule.Quotient.equiv p q e h).toAddEquiv

private def restrictAdd {R A B : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (e : A ≃ₗ[R] B) {p : Submodule R A} {q : Submodule R B}
    (h : p.map e.toLinearMap = q) : ↥q ≃+ ↥p :=
  (e.ofSubmodules p q h).symm.toAddEquiv

theorem comparison : comparisonType.{u,v} := by
  intro P _ _ b
  refine ⟨Top03.UniversalCoverChainModel.comparison P.space b, ?_, ?_⟩
  · intro n s p
    have h := Top03.SingularSimplexLifts.initialLift_bijective (E := CoverCat b) (endpoint b)
      (universalCover.{u,u} P.space b).1 s
    obtain ⟨t, ht⟩ := h.surjective (pathPoint p)
    refine ⟨t, congrArg Subtype.val ht.symm, ?_⟩
    intro r hr
    exact h.injective ((Subtype.ext hr.symm).trans ht.symm)
  intro M L
  refine ⟨{
    chains := fun n => quotientAdd (E M L n) (tensorSupport M L n)
    cochains := fun n => restrictAdd (D M L n) (homSupport M L n)
    send := ?_
    eval := ?_
    differential := ?_
    codifferential := ?_
  }⟩
  · intro n s t p ht a
    exact congrArg (project P L n) (M.tensorFormula L n s t p ht a)
  · intro n s t p ht z
    apply (transport L p).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (M.homFormula L n s t p ht ((D M L n).symm z.val)).symm.trans
      (congrFun ((D M L n).apply_symm_apply z.val) s)
  · intro n c a
    exact congrArg (project P L n) (tensorDiff M L n c a)
  · intro n z c
    exact homDiff M L n z.val c

end JointTopology.Homotopy.HSingLocalCover
