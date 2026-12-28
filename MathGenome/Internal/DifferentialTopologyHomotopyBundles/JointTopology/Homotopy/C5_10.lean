import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLocalTest
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLocalData
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory HomologicalComplex P202Specs.CohomologyPairs P202Specs.SingularChains
open P202.Cellular P202Specs.Topology
universe u
namespace JointTopology.Homotopy.C5_10
open HCG.Spec
open private C F basis gen_d gen_f neg pairs_of_iso iso_of_pairs from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_3
set_option backward.isDefEq.respectTransparency false

section
variable (R S : Type) [CommRing R] [CommRing S] (X : TopCat.{u})
  {M : Type u} [AddCommGroup M] [Module R M] [Module S M]

private abbrev Co (n : ℤ) := (C R X).X n →ₗ[R] M

private def transfer : ∀ n : ℤ, Co R X (M := M) n → Co S X (M := M) n
  | .ofNat n, a => (basis S X n).constr S (fun s => a (basis R X n s))
  | .negSucc _, _ => 0

private lemma evalTransfer (n : ℕ) (a : Co R X (M := M) n) (s : Simplex X n) :
    transfer R S X n a (basis S X n s) = a (basis R X n s) := by
  change (basis S X n).constr S (fun t => a (basis R X n t)) (basis S X n s) = _
  rw [Module.Basis.constr_basis]


private lemma coExt (i : ℤ) (a b : Co R X (M := M) i)
    (h : ∀ (n : ℕ) (e : i = ↑n) (s : Simplex X n),
      a (e.symm ▸ basis R X n s) = b (e.symm ▸ basis R X n s)) : a = b := by
  by_cases hi : i < 0
  · let := neg R X i hi
    ext x
    rw [Subsingleton.elim x 0,map_zero,map_zero]
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  exact (basis R X n).ext (h n rfl)

private lemma back (i : ℤ) (a : Co R X (M := M) i) :
    transfer S R X i (transfer R S X i a) = a := by
  apply coExt
  intro n e s
  subst i
  dsimp only
  rw [evalTransfer, evalTransfer]

private lemma trZero (i : ℤ) :
    transfer R S X i (0 : Co R X (M := M) i) = 0 := by
  apply coExt
  intro n e s
  subst i
  dsimp only
  rw [evalTransfer]
  rfl

private lemma trSub (i : ℤ) (a b : Co R X (M := M) i) :
    transfer R S X i (a - b) = transfer R S X i a - transfer R S X i b := by
  apply coExt
  intro n e s
  subst i
  dsimp only
  simp only [evalTransfer, LinearMap.sub_apply]

private lemma trD (i j : ℤ) (h : i+1=j) (a : Co R X (M := M) i) :
    transfer R S X j (a.comp ((C R X).d j i).hom) =
      (transfer R S X i a).comp ((C S X).d j i).hom := by
  by_cases hi : i < 0
  · let := neg R X i hi
    let := neg S X i hi
    have za : a = 0 := by ext x; rw [Subsingleton.elim x 0,map_zero]; rfl
    rw [za,LinearMap.zero_comp,trZero,trZero,LinearMap.zero_comp]
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  have hj : j = ↑(n+1) := by omega
  clear h
  subst j
  apply (basis S X (n+1)).ext
  intro s
  rw [evalTransfer]
  change a ((C R X).d ↑(n+1) ↑n (basis R X (n+1) s)) =
    transfer R S X n a ((C S X).d ↑(n+1) ↑n (basis S X (n+1) s))
  rw [gen_d, gen_d, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_zsmul,map_zsmul,evalTransfer]

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
private lemma trF (i : ℤ) (a : Co R Y (M := M) i) :
    transfer R S X i (a.comp ((F R f).f i).hom) =
      (transfer R S Y i a).comp ((F S f).f i).hom := by
  apply coExt
  intro n e s
  subst i
  dsimp only
  rw [evalTransfer]
  change a ((F R f).f n (basis R X n s)) =
    transfer R S Y n a ((F S f).f n (basis S X n s))
  rw [gen_f, gen_f, evalTransfer]
end

/-- Integral singular cochains with values in a rational vector space
are determined on exactly the same generators as rational cochains. -/
theorem rationalComparison (M : Type u) [AddCommGroup M] [Module ℚ M] :
    HStageData.Spec.comparison.{u,0} ℚ M := by
  intro U V _ _ _ _ a b _ _ p hp n
  let X := TopCat.of U
  let Y := TopCat.of V
  let f : X ⟶ Y := TopCat.ofHom p.map
  apply iso_of_pairs ((ordinaryCochainFunctor ℤ M).map f.op) _ n
  intro i j k l hi hj hk
  have solve := pairs_of_iso ((ordinaryCochainFunctor ℚ M).map f.op)
    (fun q => C5_3.modules ℚ f hp M q) hi hj hk
  change ∀ (a : Co ℚ Y (M := M) k) (b : Co ℚ X (M := M) j),
    a.comp ((C ℚ Y).d l k).hom = 0 →
    a.comp ((F ℚ f).f k).hom = b.comp ((C ℚ X).d k j).hom →
    ∃ (x : Co ℚ Y (M := M) j) (y : Co ℚ X (M := M) i),
      x.comp ((C ℚ Y).d k j).hom = a ∧
      x.comp ((F ℚ f).f j).hom - y.comp ((C ℚ X).d j i).hom = b at solve
  change ∀ (a : Co ℤ Y (M := M) k) (b : Co ℤ X (M := M) j),
    a.comp ((C ℤ Y).d l k).hom = 0 →
    a.comp ((F ℤ f).f k).hom = b.comp ((C ℤ X).d k j).hom →
    ∃ (x : Co ℤ Y (M := M) j) (y : Co ℤ X (M := M) i),
      x.comp ((C ℤ Y).d k j).hom = a ∧
      x.comp ((F ℤ f).f j).hom - y.comp ((C ℤ X).d j i).hom = b
  intro c d hc hd
  obtain ⟨x,y,hx,hy⟩ := solve (transfer ℤ ℚ Y k c) (transfer ℤ ℚ X j d)
    (by rw [← trD _ _ _ _ _ hk, hc, trZero])
    (by rw [← trF, ← trD _ _ _ _ _ hj, hd])
  exact ⟨transfer ℚ ℤ Y j x, transfer ℚ ℤ X i y,
    by rw [← trD _ _ _ _ _ hj, hx, back],
    by rw [← trF, ← trD _ _ _ _ _ hi, ← trSub, hy, back]⟩

private theorem criterion {X : Type u} [TopologicalSpace X] [CWStructure X]
    [SimplyConnectedSpace X] (x : ↥(skeleton X 0)) (hx : C5_1.Spec.rLocal Set.univ x) :
    HStageData.Spec.localityCriterion ℚ x.val x.property := by
  intro r
  let A := HPi.Spec.additivePi (r+1) X x.val
  obtain ⟨act⟩ := hx.2 r
  let : IsLocalization (HLocalData.Spec.denominators Set.univ) ℚ := HLocalData.rational
  let e := IsLocalization.algEquiv (HLocalData.Spec.denominators Set.univ) ℚ
    (HLocalData.Spec.localRing Set.univ)
  let : Module ℚ A := Module.compHom A e.toRingEquiv.toRingHom
  intro U V _ _ _ _ a b ha hb f hf q
  exact rationalComparison A ha hb f hf q

theorem rationalWhitehead : Spec.rationalWhitehead.{u} := by
  intro X Y _ _ _ _ x y hx hy f hf
  let := hx.1
  let := hy.1
  obtain ⟨F,hF,eF⟩ := HLocalTest.locality ℚ x.val x.property (criterion x hx)
    x.property y.property f hf
  obtain ⟨G,hG,eG⟩ := HLocalTest.locality ℚ y.val y.property (criterion y hy)
    x.property y.property f hf
  obtain ⟨q,hq⟩ := hF.surjective
    (Quotient.mk (basedSetoid x.val x.val) ⟨ContinuousMap.id X,rfl⟩)
  obtain ⟨g,rfl⟩ := Quotient.exists_rep q
  rw [eF] at hq
  have left : (g.val.comp f.map).HomotopicRel (ContinuousMap.id X) {x.val} :=
    Quotient.exact hq
  refine ⟨⟨g.val,g.property⟩,left,?_⟩
  let fg : basedMap y.val y.val := ⟨f.map.comp g.val,(congrArg f.map g.property).trans f.point⟩
  suffices Quotient.mk (basedSetoid y.val y.val) fg =
      Quotient.mk (basedSetoid y.val y.val) ⟨ContinuousMap.id Y,rfl⟩ from Quotient.exact this
  apply hG.injective
  rw [eG,eG]
  apply Quotient.sound
  obtain ⟨H⟩ := left
  exact ⟨H.compContinuousMap f.map⟩

end JointTopology.Homotopy.C5_10
