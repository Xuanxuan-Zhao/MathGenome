import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_5
import Mathlib.Algebra.Group.Equiv.TypeTags
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_3
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Module.TransferInstance

noncomputable section
open CategoryTheory HomologicalComplex P202Specs.CohomologyPairs P202Specs.SingularChains
open P202.Cellular P202Specs.Topology
universe u
namespace JointTopology.Homotopy.C5_6
open HLocalData.Spec HPi.Spec HCG.Spec C5_1.Spec
open private C F basis neg gen_d gen_f pairs_of_iso iso_of_pairs Pairs from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {R S : Type} [CommRing R] [CommRing S] {M : Type u} [AddCommGroup M]
  [Module R M] [Module S M] {X Y : TopCat.{u}} {i j : ℤ}
private abbrev Co (R : Type) [CommRing R] (X : TopCat.{u}) (M : Type u)
    [AddCommGroup M] [Module R M] (i : ℤ) := (C R X).X i →ₗ[R] M

/-- Preserve the values of a cochain on singular simplices when changing the chain ring. -/
private def shift (S : Type) [CommRing S] [Module S M] (a : Co R X M i) : Co S X M i :=
  match i with
  | .ofNat n => (basis S X n).constr S (fun s => a (basis R X n s))
  | .negSucc _ => 0

private lemma shift_gen {n : ℕ} (a : Co R X M (n : ℤ)) (s : Simplex X n) :
    shift S a (basis S X n s) = a (basis R X n s) :=
  Module.Basis.constr_basis _ _ _ _

private lemma test {a b : Co R X M i}
    (h : ∀ n : ℕ, ∀ e : i = ↑n, ∀ s : Simplex X n,
      a (e.symm ▸ basis R X n s) = b (e.symm ▸ basis R X n s)) : a = b := by
  cases i with
  | negSucc n =>
    let := neg R X (.negSucc n) (by omega)
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero,map_zero]
  | ofNat n => exact (basis R X n).ext (h n rfl)

private lemma shift_d (a : Co R X M i) (h : i+1=j) :
    shift S (a.comp ((C R X).d j i).hom) =
      (shift S a).comp ((C S X).d j i).hom := by
  have step := h
  clear h
  by_cases hi : i < 0
  · have hz : a = 0 := by
      let := neg R X i hi
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero]; rfl
    have hs : shift S a = 0 := by
      let := neg S X i hi
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero]; rfl
    rw [hs,hz]
    apply test
    intro n e s
    clear step
    subst j
    simp [shift_gen]
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  have hj : j = ↑(n+1) := by omega
  clear step
  subst j
  apply (basis S X (n+1)).ext
  intro s
  rw [shift_gen,LinearMap.comp_apply,LinearMap.comp_apply,gen_d,gen_d,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_zsmul,map_zsmul,shift_gen]

private lemma shift_f (a : Co R Y M i) (f : X ⟶ Y) :
    shift S (a.comp ((F R f).f i).hom) =
      (shift S a).comp ((F S f).f i).hom := by
  apply test
  intro n e s
  subst i
  rw [shift_gen,LinearMap.comp_apply,LinearMap.comp_apply,gen_f,gen_f,shift_gen]

private lemma shift_back (a : Co R X M i) : shift R (shift S a) = a := by
  apply test
  intro n e s
  subst i
  rw [shift_gen,shift_gen]

private lemma shift_sub (a b : Co R X M i) :
    shift S (a-b) = shift S a - shift S b := by
  apply test
  intro n e s
  subst i
  rw [shift_gen,LinearMap.sub_apply,LinearMap.sub_apply,shift_gen,shift_gen]

private lemma shift_zero : shift S (0 : Co R X M i) = 0 := by
  apply test
  intro n e s
  subst i
  rw [shift_gen]
  rfl

/-- Transfer the cocycle and primitive equations in the cone of pullback. -/
private lemma lift_pairs (f : X ⟶ Y) {k l : ℤ} (hi : i+1=j) (hj : j+1=k) (hk : k+1=l)
    (h : Pairs ((ordinaryCochainFunctor S M).map f.op) i j k l) :
    Pairs ((ordinaryCochainFunctor R M).map f.op) i j k l := by
  change ∀ (a : Co S Y M k) (b : Co S X M j),
    a.comp ((C S Y).d l k).hom = 0 →
    a.comp ((F S f).f k).hom = b.comp ((C S X).d k j).hom →
    ∃ (x : Co S Y M j) (y : Co S X M i),
      x.comp ((C S Y).d k j).hom = a ∧
      x.comp ((F S f).f j).hom - y.comp ((C S X).d j i).hom = b at h
  change ∀ (a : Co R Y M k) (b : Co R X M j),
    a.comp ((C R Y).d l k).hom = 0 →
    a.comp ((F R f).f k).hom = b.comp ((C R X).d k j).hom →
    ∃ (x : Co R Y M j) (y : Co R X M i),
      x.comp ((C R Y).d k j).hom = a ∧
      x.comp ((F R f).f j).hom - y.comp ((C R X).d j i).hom = b
  intro a b ha hb
  obtain ⟨x,y,hx,hy⟩ := h (shift S a) (shift S b)
    (by rw [← shift_d _ hk,ha,shift_zero])
    (by rw [← shift_f, ← shift_d _ hj,hb])
  exact ⟨shift R x,shift R y,by rw [← shift_d _ hj,hx,shift_back],
    by rw [← shift_f,← shift_d _ hi,← shift_sub,hy,shift_back]⟩
end

open HStageData.Spec
/-- The tower criterion uses integral singular chains with values in M. -/
private lemma integralComparison (R : Type) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] : comparison R M := by
  intro U V _ _ _ _ a b ha hb f hf n
  let g := TopCat.ofHom f.map
  apply iso_of_pairs ((ordinaryCochainFunctor ℤ M).map g.op) _ n
  intro i j k l hi hj hk
  apply lift_pairs (S := R) g hi hj hk
  exact pairs_of_iso _ (fun q => C5_3.modules R g hf M q) hi hj hk

private lemma tensorModule (R : Type) [CommRing R] (A : Type u) [AddCommGroup A] :
    Nonempty (Module R (scalarExtension R A)) :=
  ⟨(TensorProduct.comm ℤ A R).toAddEquiv.module R⟩

private theorem localizationProof (em : C5_4.localizationSpec.{u}) (tower : C5_5.Spec.change.{u,0})
    (locality : C5_5.Spec.locality.{u,0}) : Spec.localization.{u} := by
  intro P X t c sc x
  let R := localRing P
  have loc : @IsLocalization ℤ _ (denominators P) R _ (Ring.toIntAlgebra R) := by
    convert (Localization.isLocalization (M := denominators P)) using 1
    exact Subsingleton.elim _ _
  let A (r : ℕ) := additivePi (r+1) X x.val
  let D (r : ℕ) := scalarExtension R (A r)
  let φ (r : ℕ) := (tensorMap R (A r)).toAddMonoidHom
  have hs : stageHypotheses R x.val x.property D φ := by
    intro r
    constructor
    · intro U V _ _ _ _ K L f hf
      exact ((@em P R _ loc (A r)).2.2 r U V K L).2 f hf
    · obtain ⟨m⟩ := tensorModule R (A r)
      exact integralComparison R (D r)
  obtain ⟨Y,tY,cY,y,f,hy,scY,hf,lab,_⟩ := tower R x.val x.property D φ hs
  refine ⟨Y,tY,cY,⟨y,hy⟩,f,⟨scY,?_⟩,hf,?_,?_⟩
  · intro r
    obtain ⟨e,_⟩ := lab r
    obtain ⟨m⟩ := tensorModule R (A r)
    exact ⟨(MulEquiv.toAdditiveLeft e).module R⟩
  · intro r
    obtain ⟨e,he⟩ := lab r
    exact ⟨MulEquiv.toAdditiveLeft e,he⟩
  · intro Z tZ cZ z hz
    obtain ⟨scZ,hZ⟩ := hz
    have crit : localityCriterion R z.val z.property := by
      intro r
      obtain ⟨m⟩ := hZ r
      exact integralComparison R _
    obtain ⟨G,hG,eq⟩ := locality R z.val z.property crit x.property hy f hf
    have e : G = precompose f z.val := by
      funext a
      exact Quotient.inductionOn a eq
    exact e ▸ hG

section
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {y : Y} {z : Z}

private lemma factor (f : PointedMap X Y x y) (g : PointedMap X Z x z)
    (h : Function.Surjective (precompose f z)) :
    ∃ a : basedMap y z, ContinuousMap.HomotopicRel (a.val.comp f.map) g.map {x} := by
  obtain ⟨q,hq⟩ := h (Quotient.mk (basedSetoid x z) ⟨g.map,g.point⟩)
  obtain ⟨a,rfl⟩ := Quotient.exists_rep q
  exact ⟨a,Quotient.exact hq⟩

private lemma inverse (f : PointedMap X Y x y) (g : PointedMap X Z x z)
    (a : basedMap y z) (b : basedMap z y)
    (ha : ContinuousMap.HomotopicRel (a.val.comp f.map) g.map {x})
    (hb : ContinuousMap.HomotopicRel (b.val.comp g.map) f.map {x})
    (h : Function.Injective (precompose f y)) :
    ContinuousMap.HomotopicRel (b.val.comp a.val) (ContinuousMap.id Y) {y} := by
  let c : basedMap y y := ⟨b.val.comp a.val,(congrArg b.val a.property).trans b.property⟩
  let d : basedMap y y := ⟨ContinuousMap.id Y,rfl⟩
  have he : Quotient.mk (basedSetoid y y) c = Quotient.mk (basedSetoid y y) d := by
    apply h
    exact Quotient.sound ((ha.comp_continuousMap b.val).trans hb)
  exact Quotient.exact he
end

theorem localization : Spec.localization.{u} :=
  localizationProof C5_4.localization C5_5.change C5_5.locality

theorem uniqueness : Spec.uniqueness.{u} := by
  intro P X Y Z _ _ _ _ _ _ x y z f g hy hz hf hg
  obtain ⟨a,ha⟩ := factor f g (hf z hz).2
  obtain ⟨b,hb⟩ := factor g f (hg y hy).2
  exact ⟨a,b,ha,hb,inverse f g a b ha hb (hf y hy).1,
    inverse g f b a hb ha (hg z hz).1⟩

end JointTopology.Homotopy.C5_6
