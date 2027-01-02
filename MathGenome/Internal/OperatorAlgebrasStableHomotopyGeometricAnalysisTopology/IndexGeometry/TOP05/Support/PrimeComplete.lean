import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PrimeComplete
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.AdamsCompletion

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.PrimeComplete
open TheoriesSpec AdamsSpec TowerSpec AdamsCompletionSpec PrimeCompleteSpec AdamsCompletion
universe u
set_option maxHeartbeats 800000

variable {P : Presentation.{u}} {p : Nat.Primes} {X : Ho.{u}}

lemma stageEq (W : Moore P p X) (j : ℤ) (k : ℕ) (x y : group X j) :
    Submodule.Quotient.mk (p := (ideal p ^ k • ⊤ : Submodule ℤ (group X j))) x =
      Submodule.Quotient.mk y ↔
      (homotopy j).map (W.q k) x = (homotopy j).map (W.q k) y := by
  let _ := W.add
  rw [Submodule.Quotient.eq, ← sub_eq_zero, ← map_sub,
    Adams.triangleExact (mooreTriangle W k) j (x - y)]
  unfold ideal
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, ← Nat.cast_pow, natCast_zsmul,
    Set.mem_range, mapMultiple P]

theorem moore : PrimeCompleteSpec.moore.{u} := by
  intro P p X h W N j
  let H := homotopy.{u} j
  let q (k : ℕ) := H.map (W.q k)
  let r (k : ℕ) := H.map (res W N k)
  let d (k : ℕ) := H.map (W.down k)
  have dq (k : ℕ) (x : group X j) : d k (q (k+1) x) = q k x := by
    have step : W.q (k+1) ≫ W.down k = W.q k := by
      unfold Moore.q Moore.down Moore.obj
      rw [Category.assoc, ← Functor.map_comp, W.incl]
    unfold d q
    rw [← ConcreteCategory.comp_apply, ← H.map_comp, step]
  have dr (k : ℕ) (x : group N.target j) : d k (r (k+1) x) = r k x := by
    unfold d r
    rw [← ConcreteCategory.comp_apply, ← H.map_comp, resStep]
  have hb := bounds h
  choose a ha using mooreDense W N hb j
  have liftEq (x : group N.target j) (k : ℕ) : q k (a x k) = r k x := ha x k
  let c (x : group N.target j) : AdicCompletion.AdicCauchySequence (ideal p) (group X j) :=
    AdicCompletion.AdicCauchySequence.mk _ _ (a x) (by
      intro k
      apply (stageEq W j k _ _).mpr
      change q k (a x k) = q k (a x (k+1))
      rw [← dq k (a x (k+1)), liftEq, liftEq, dr])
  let f : group N.target j →+ AdicCompletion (ideal p) (group X j) :=
    { toFun := fun x => AdicCompletion.mk _ _ (c x)
      map_zero' := by
        apply AdicCompletion.ext
        intro k
        apply (stageEq W j k (a 0 k) 0).mpr
        change q k (a 0 k) = q k 0
        rw [liftEq, map_zero, map_zero]
      map_add' := by
        intro x y
        apply AdicCompletion.ext
        intro k
        apply (stageEq W j k (a (x+y) k) (a x k + a y k)).mpr
        change q k (a (x+y) k) = q k (a x k + a y k)
        rw [liftEq, map_add, map_add, liftEq, liftEq] }
  have inj : Function.Injective f := by
    intro x y eq
    apply (mooreClasses hb W N j (fun k => r k y) (fun k => dr k y)).unique _ (fun _ => rfl)
    intro k
    have e := (stageEq W j k (a x k) (a y k)).mp
      (congrArg (fun z : AdicCompletion (ideal p) (group X j) => z.val k) eq)
    change r k x = r k y
    rw [← liftEq, ← liftEq]
    exact e
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨b,rfl⟩ := AdicCompletion.mk_surjective (ideal p) (group X j) z
    have step (k : ℕ) : d k (q (k+1) (b (k+1))) = q k (b k) := by
      rw [dq]
      exact (stageEq W j k _ _).mp (b.property (Nat.le_succ k)).symm
    obtain ⟨x,hx,_⟩ := mooreClasses hb W N j (fun k => q k (b k)) step
    refine ⟨x, AdicCompletion.ext fun k => ?_⟩
    exact (stageEq W j k (a x k) (b k)).mpr ((ha x k).trans (hx k))
  refine ⟨AddEquiv.ofBijective f ⟨inj,surj⟩, fun x => AdicCompletion.ext fun k => ?_⟩
  apply (stageEq W j k (a (H.map N.compare x) k) x).mpr
  refine (ha _ _).trans ?_
  unfold res H
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, N.compatible]

theorem result : PrimeCompleteSpec.result.{u} := by
  intro P p X h
  obtain ⟨_,W,N,_,ha⟩ := AdamsCompletion.result P p X h
  have hm := moore P p X h W N
  refine ⟨W,N,hm,?_⟩
  intro E R he
  obtain ⟨F,i,D,T,L,a,v,c,_⟩ := ha E R he
  refine ⟨F,i,D,T,L,a,v,c,?_⟩
  intro j
  obtain ⟨e,heq⟩ := hm j
  refine ⟨((homotopy j).mapIso a.symm).addCommGroupIsoToAddEquiv.trans e,?_⟩
  intro x
  change e ((homotopy j).map a.inv ((homotopy j).map L.compare x)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← c,
    Category.assoc, a.hom_inv_id, Category.comp_id, heq]

end IndexGeometry.TOP05.PrimeComplete
