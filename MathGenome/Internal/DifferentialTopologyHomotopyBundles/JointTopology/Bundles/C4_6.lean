import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMorseFinite
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.OrdinaryDuality
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiagonal
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory SmoothManifolds ModelData OrientationData
open P202Specs.SingularChains P202Specs.CompactOrientation P202Specs.EulerPoincare
namespace JointTopology.Bundles
open MorseInequalities FiltrationRanks TangentEulerSpec
open BDiagonalSpec BOrientationSpec BundleOrientationSpec LocalSystems OrientationSpec

lemma oddSum {d : ℕ} (hd : Odd d) (m : ℕ → ℕ)
    (hm : ∀ i ≤ d, m (d-i) = m i) : eulerSum m d = 0 := by
  suffices eulerSum m d = -eulerSum m d by omega
  unfold eulerSum
  conv_lhs => rw [← Finset.sum_range_reflect]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, hm i h]
  have e : (-1 : ℤ)^(d-i) = -(-1 : ℤ)^i := by
    calc
      _ = (-1 : ℤ)^(d-i) * ((-1 : ℤ)^i * (-1 : ℤ)^i) := by
        rw [← pow_add, (show Even (i+i) from ⟨i,rfl⟩).neg_one_pow, mul_one]
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h, hd.neg_one_pow, neg_one_mul]
  rw [e, neg_mul]

variable {d : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]

theorem oddCharacteristic (S : Manifold d .euclidean M)
    (q : P202Specs.LocalOrientation.Orientation ℚ (P202Specs.LocalOrientation.forgetSmooth S))
    (hd : Odd d) : ∃ fin : HomologyFiniteType ℚ M, topologicalEuler M fin = 0 := by
  obtain ⟨hf,fin,hfin,_⟩ := morseFinite S ⟨inferInstance,intrinsicBoundary_euclidean S⟩
  obtain ⟨μ,hμ,_⟩ := (Orientation.ordinary ℚ d M _ q isCompact_univ).2
  obtain ⟨D,_⟩ := OrdinaryDuality.duality ℚ d M _ q isCompact_univ μ hμ
  refine ⟨fin,hfin.trans (oddSum hd _ ?_)⟩
  intro i hi
  have h := (D i).finrank_eq
  rw [← Nat.cast_sub hi] at h
  exact h.symm.trans (hf i).2.2.1

open ThomSpec EulerSpec
attribute [-instance] AddCommGroup.toIntModule
omit [CompactSpace M] in
lemma eval_zero (n : ℕ) (a : coc ℤ M (n+1))
    (ha : (Submodule.Quotient.mk a : EulerSpec.ordinary ℤ M (n+1)) = 0)
    (z : Chains ℤ (TopCat.of M) (n+1))
    (hz : P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of M) n z = 0) :
    ev (R := ℤ) a.val.val z = 0 := by
  have h := (Submodule.Quotient.mk_eq_zero _).mp ha
  change a.val ∈ boundaries ℤ (base M) (constLine ℤ M) (n+1) at h
  obtain ⟨w,hw⟩ := h
  have he := ((Compare.constants (ModuleCat.of ℤ ℤ) n).1 (TopCat.of M)).2.2.2 w.val z
  rw [hz,map_zero] at he
  rw [← hw]
  exact he

open private changeCongr from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiagonal
omit [CompactSpace M] in
lemma oddClass (V : VBundle ℝ M) (O : BOrientationSpec.Orientation V)
    (t : constLine ℤ M ≅ O.system) (hp : 0 < V.rank) (hd : Odd V.rank) :
    (2 : ℤ) • orientedEuler V O ℤ hp t = 0 := by
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (integralEuler V O hp)
  obtain ⟨b,hb,hv⟩ := (Euler.images V O ℤ hp).2 t a ha
  rw [← hb]
  refine changeCongr (P := base M) t.inv ((2 : ℤ) • a) 0 ((2 : ℤ) • b) 0 ?_ ?_ ?_
  · change (2 : ℤ) • (Submodule.Quotient.mk a : integralGroup V O) = 0
    rw [ha]
    exact (EulerLaws.odd V O ℤ hp hd).1
  · intro s
    change (2 : ℤ) • (b.val.val s) = t.inv.app _ ((2 : ℤ) • a.val.val s)
    rw [hv,map_zsmul]
    rfl
  · intro s
    exact (map_zero _).symm

open private cycle_bd from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
open P202Specs.LocalOrientation (supportedPair SupportedGroup forgetSmooth)

omit [CompactSpace M] in
lemma fundamentalCycle {n : ℕ} (z : Chains ℤ (TopCat.of M) (n+1))
    (u : SupportedGroup ℤ M Set.univ (n+1))
    (hz : DiskSpec.Represents ℤ (supportedPair M Set.univ) z u) :
    P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of M) n z = 0 := by
  obtain ⟨h,_⟩ := hz
  obtain ⟨b,hb⟩ := cycle_bd ℤ (P := supportedPair M Set.univ) (a := z) h
  have bz : b = 0 := by
    ext σ
    exact ((Top03Specs.LocalSingular.vertex σ 0).property (Set.mem_univ _)).elim
  rw [bz,map_zero] at hb
  exact hb.symm

omit [CompactSpace M] in
lemma oddEvaluation (V : VBundle ℝ M) (O : BOrientationSpec.Orientation V)
    (t : constLine ℤ M ≅ O.system) (hp : 0 < V.rank) (hd : Odd V.rank)
    (hr : V.rank = d) (z : Chains ℤ (TopCat.of M) d)
    (u : SupportedGroup ℤ M Set.univ d)
    (hz : DiskSpec.Represents ℤ (supportedPair M Set.univ) z u) :
    ∃ a : coc ℤ M d, HEq (Submodule.Quotient.mk a : EulerSpec.ordinary ℤ M d)
      (orientedEuler V O ℤ hp t) ∧ ev (R := ℤ) a.val.val z = 0 := by
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (orientedEuler V O ℤ hp t)
  have he : (Submodule.Quotient.mk (a+a) : EulerSpec.ordinary ℤ M V.rank) = 0 := by
    change (Submodule.Quotient.mk a : EulerSpec.ordinary ℤ M V.rank) + Submodule.Quotient.mk a = 0
    rw [ha, ← two_zsmul]
    exact oddClass V O t hp hd
  subst d
  refine ⟨a,heq_of_eq ha,?_⟩
  suffices ∀ k (w : coc ℤ M k) (c : Chains ℤ (TopCat.of M) k)
      (v : SupportedGroup ℤ M Set.univ k), 0 < k →
      DiskSpec.Represents ℤ (supportedPair M Set.univ) c v →
      (Submodule.Quotient.mk (w+w) : EulerSpec.ordinary ℤ M k) = 0 →
      ev (R := ℤ) w.val.val c = 0 from this _ a z u hp hz he
  rintro (_|k) w c v hk hc hw
  · omega
  have e := eval_zero k (w+w) hw c (fundamentalCycle c v hc)
  change Compare.evaluate (TopCat.of M) (ModuleCat.of ℤ ℤ) _ (w.val.val+w.val.val) c = 0 at e
  rw [map_add,LinearMap.add_apply] at e
  exact (show ∀ x : ℤ, x+x = 0 → x = 0 by intros; omega) _ e

open private representative from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation

lemma integralCycle (S : Manifold d .euclidean M) (o : DetData.SmoothOrientation S)
    (s : SignedCharts S) (hs : RepresentsSignedCharts o.val s) :
    ∃ (q : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth S))
      (z : Chains ℤ (TopCat.of M) d) (u : SupportedGroup ℤ M Set.univ d),
      Matches ℤ s q.val ∧ DiskSpec.Represents ℤ (supportedPair M Set.univ) z u ∧
      HasLocalValues ℤ q.val Set.univ u := by
  obtain ⟨r,hr,q,hq⟩ := Orientation.conversion ℤ d M S o
  have h := ((DetOrientation.signed_charts S o.val).mp o.property).unique hr hs
  subst r
  obtain ⟨u,hu,_⟩ := Orientation.compact ℤ d M _ q Set.univ isCompact_univ
  obtain ⟨z,hz⟩ := representative (P := supportedPair M Set.univ) (n := d) u
  exact ⟨q,z,u,hq,hz,hu⟩

def TangentFormula (S : Manifold d .euclidean M) (o : DetData.SmoothOrientation S) : Prop :=
    ∃ (fin : HomologyFiniteType ℚ M) (s : SignedCharts S)
      (q : P202Specs.LocalOrientation.Orientation ℤ (P202Specs.LocalOrientation.forgetSmooth S))
      (V : VBundle ℝ M) (O : BOrientationSpec.Orientation V) (g : ∀ x, H V x)
      (t : constLine ℤ M ≅ O.system) (hp : 0 < V.rank),
      V.rank = d ∧ RepresentsSignedCharts o.val s ∧ Matches ℤ s q.val ∧
      tangent s V g ∧ LocalChoice V g ∧
      (∀ x, t.hom.app ⟨x⟩ (1 : ℤ) = O.fiber x (g x)) ∧
      ∃ (a : coc ℤ M d) (z : Chains ℤ (TopCat.of M) d)
        (u : P202Specs.LocalOrientation.SupportedGroup ℤ M Set.univ d),
        HEq (Submodule.Quotient.mk a : EulerSpec.ordinary ℤ M d)
          (EulerSpec.orientedEuler V O ℤ hp t) ∧
        DiskSpec.Represents ℤ (P202Specs.LocalOrientation.supportedPair M Set.univ) z u ∧
        HasLocalValues ℤ q.val Set.univ u ∧
        ev (R := ℤ) a.val.val z = topologicalEuler M fin

attribute [local instance] SmoothManifolds.AbstractTubularData.normalTopology

theorem oddTangentEuler (S : Manifold d .euclidean M) (o : DetData.SmoothOrientation S)
    (hd : 0 < d) (ho : Odd d) : TangentFormula S o := by
  obtain ⟨P,_,_,_,N,D,O,g,t,hp,s,q,hr,hs,_,⟨e,he,_,hb⟩,hg,ht,_⟩ :=
    BDiagonal.orientedSelf S o hd
  obtain ⟨fin,hfin⟩ := oddCharacteristic S q ho
  obtain ⟨r,z,u,hm,hz,hu⟩ := integralCycle S o s hs
  obtain ⟨a,ha,heval⟩ := oddEvaluation D.V O t hp (hr.symm ▸ ho) hr z u hz
  exact ⟨fin,s,r,D.V,O,g,t,hp,hr,hs,hm,⟨N.sourceTangent,N.sourceRealization,e,he,hb⟩,
    hg,ht,a,z,u,ha,hz,hu,heval.trans hfin.symm⟩

lemma eval_cast {X : TopCat.{0}} {n : ℕ} (a : Simplex X n → ℤ)
    (b : Simplex X n → ℚ) (h : ∀ σ, b σ = (Int.castRingHom ℚ) (a σ))
    (z : Chains ℤ X n) :
    ev b (DiskSpec.change ℤ (Int.castRingHom ℚ) z) = ((ev (R := ℤ) a z : ℤ) : ℚ) := by
  let f : (Simplex X n →₀ ℤ) →+ (Simplex X n →₀ ℚ) :=
    Finsupp.mapRange.addMonoidHom (Int.castRingHom ℚ).toAddMonoidHom
  change (Finsupp.llift ℚ ℚ ℚ _ b) (f z) = (((Finsupp.llift ℤ ℤ ℤ _ a) z : ℤ) : ℚ)
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,Int.cast_add]
  | single σ m =>
    have e : f (Finsupp.single σ m) = Finsupp.single σ (m : ℚ) := by
      change Finsupp.mapRange (Int.castRingHom ℚ) (map_zero _) (Finsupp.single σ m) = _
      simp
    rw [e]
    simp [Finsupp.lift_apply,h]

open scoped TensorProduct

/-- Recover a diagonal block's integral from its tests against complementary
products. The two Koszul signs are equal in even total dimension. -/
lemma diagonalBlock {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (e : V ≃ₗ[ℚ] Module.Dual ℚ W) (D : V ⊗[ℚ] W)
    (L : V ⊗[ℚ] W →ₗ[ℚ] ℚ)
    (T : W → V → V ⊗[ℚ] W →ₗ[ℚ] ℚ)
    (s : ℚ)
    (hL : ∀ v w, L (v ⊗ₜ[ℚ] w) = e v w)
    (hT : ∀ y x v w, T y x (v ⊗ₜ[ℚ] w) = e v y * e x w)
    (hD : ∀ y x, T y x D = s * e x y)
    [FiniteDimensional ℚ W] :
    L D = s * Module.finrank ℚ W := by
  classical
  let b := Module.finBasis ℚ W
  let a := fun i => e.symm (b.dualBasis i)
  have de (i) (w : W) : e (a i) w = b.repr w i := by
    rw [show e (a i) = _ from e.apply_symm_apply _, Module.Basis.dualBasis_apply]
  have expand (z : V ⊗[ℚ] W) : L z = ∑ i, T (b i) (a i) z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy,Finset.sum_add_distrib]
    | tmul v w =>
      rw [hL]
      calc
        _ = e v (∑ i, b.repr w i • b i) := congrArg (e v) (b.sum_repr w).symm
        _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,hT,de,mul_comm]
  rw [expand]
  simp [hD,de,Module.Basis.repr_self,mul_comm]

open Top03Specs.AbsoluteProductAlgebra
open P202Specs.AlexanderWhitney (Diagonal productSpace)
local notation "CohQ" => P202Specs.CupProduct.H ℚ

def rightDegree (d : ℕ) : Diagonal d ≃ Fin (d+1) where
  toFun i := ⟨i.val.2,by have := i.property; omega⟩
  invFun k := ⟨(d-k.val,k.val),Nat.sub_add_cancel (by omega)⟩
  left_inv i := by
    apply Subtype.ext
    exact Prod.ext (Nat.sub_eq_of_eq_add i.property.symm) rfl
  right_inv _ := rfl

def blockMap (X : TopCat.{0}) {d : ℕ} (i : Diagonal d) :
    Bidegree ℚ X X i.val →ₗ[ℚ] CohQ (productSpace X X) d :=
  crossGrade ℚ X X d ∘ₗ DirectSum.lof ℚ (Diagonal d) (fun j => Bidegree ℚ X X j.val) i

theorem diagonalTrace {X : TopCat.{0}} {d : ℕ}
    (hf : ∀ j, FiniteDimensional ℚ (CohQ X j))
    (D : CohQ (productSpace X X) d)
    (L : CohQ (productSpace X X) d →ₗ[ℚ] ℚ)
    (tests : ∀ i : Diagonal d,
      ∃ (e : CohQ X i.val.1 ≃ₗ[ℚ] Module.Dual ℚ (CohQ X i.val.2))
        (T : CohQ X i.val.2 → CohQ X i.val.1 → CohQ (productSpace X X) d →ₗ[ℚ] ℚ),
        (∀ v w, L (blockMap X i (v ⊗ₜ[ℚ] w)) = e v w) ∧
        (∀ y x v w, T y x (blockMap X i (v ⊗ₜ[ℚ] w)) = e v y * e x w) ∧
        (∀ y x (j : Diagonal d), j ≠ i → ∀ z, T y x (blockMap X j z) = 0) ∧
        (∀ y x, T y x D = (-1 : ℚ)^i.val.2 * e x y)) :
    L D = (eulerSum (fun j => Module.finrank ℚ (CohQ X j)) d : ℚ) := by
  classical
  let := Fintype.ofEquiv (Fin (d+1)) (rightDegree d).symm
  obtain ⟨z,hz⟩ := ((Products.fieldCohomology ℚ X X
    (Or.inl fun j => Or.inr (hf j))).1 d).surjective D
  have dec : ∑ i : Diagonal d, blockMap X i (z i) = D := by
    simp only [blockMap,LinearMap.comp_apply,DirectSum.lof_eq_of,← map_sum,
      DirectSum.sum_univ_of,hz]
  let f (j : ℕ) : ℚ := (-1 : ℚ)^j * Module.finrank ℚ (CohQ X j)
  calc
    L D = ∑ i : Diagonal d, L (blockMap X i (z i)) := by rw [← map_sum,dec]
    _ = ∑ i : Diagonal d, f ((rightDegree d) i) := by
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨e,T,hL,hT,hoff,hD⟩ := tests i
      let := hf i.val.2
      refine diagonalBlock e (z i) (L.comp (blockMap X i))
        (fun y x => (T y x).comp (blockMap X i)) ((-1 : ℚ)^i.val.2) hL hT ?_
      intro y x
      rw [← hD, ← dec, map_sum, Finset.sum_eq_single i]
      · rfl
      · exact fun j _ h => hoff y x j h _
      · simp
    _ = ∑ i : Fin (d+1), f i := (rightDegree d).sum_comp (fun i => f i)
    _ = _ := by rw [Fin.sum_univ_eq_sum_range]; simp [eulerSum,f]

section Product
variable {X : TopCat.{0}}
abbrev prodQ (X : TopCat.{0}) := ((cupRing ℚ).ring X).product

lemma eval_transport {i j : ℕ} (h : i = j) (J : ∀ n, CohQ X n →ₗ[ℚ] ℚ)
    (a : CohQ X i) (b : CohQ X j) (e : (h ▸ a : CohQ X j) = b) :
    J i a = J j b := by subst j; rw [← e]

lemma swapIntegral (I : ∀ n, CohQ X n →ₗ[ℚ] ℚ) (p q : ℕ)
    (x : CohQ X p) (y : CohQ X q) :
    I (q+p) (prodQ X q p y x) = (-1 : ℚ)^(q*p) * I (p+q) (prodQ X p q x y) := by
  have h := ((cupRing ℚ).ring X).graded_commutative q p y x
  have he := congrArg (fun z : GradedMonoid (CohQ X) => I z.fst z.snd) h
  change I (q+p) (prodQ X q p y x) = I (p+q) ((-1 : ℤ)^(q*p) • prodQ X p q x y) at he
  rw [he,map_zsmul,zsmul_eq_mul]
  simp

lemma productIntegral (J : ∀ n, CohQ (productSpace X X) n →ₗ[ℚ] ℚ)
    {r s : ℕ} (i : Diagonal r) (j : Diagonal s)
    (y : CohQ X i.val.1) (x : CohQ X i.val.2) (v : CohQ X j.val.1) (w : CohQ X j.val.2) :
    J (r+s) (prodQ (productSpace X X) r s
      (blockMap X i (y ⊗ₜ[ℚ] x)) (blockMap X j (v ⊗ₜ[ℚ] w))) =
    (-1 : ℚ)^(i.val.2*j.val.1) * J _ (cross ℚ X X _ _
      ((prodQ X _ _ y v) ⊗ₜ[ℚ] (prodQ X _ _ x w))) := by
  rcases i with ⟨⟨a,b⟩,rfl⟩
  rcases j with ⟨⟨c,e⟩,rfl⟩
  simp only [blockMap,LinearMap.comp_apply,crossGrade,DirectSum.toModule_lof,cast_eq]
  have h := eval_transport (X := productSpace X X)
    (show (a+b)+(c+e) = (a+c)+(b+e) by omega) J _ _
    (Top03.Products.absoluteCross_mul ℚ X X a b c e y x v w)
  rw [h,map_zsmul,zsmul_eq_mul]
  simp

abbrev flipDegree {d : ℕ} (i : Diagonal d) : Diagonal d :=
  ⟨(i.val.2,i.val.1),(Nat.add_comm _ _).trans i.property⟩

lemma productSign {p q : ℕ} (h : Even (p+q)) :
    (-1 : ℚ)^(p*p) * (-1 : ℚ)^(q*p) = 1 ∧ (-1 : ℚ)^(q*p) = (-1 : ℚ)^q := by
  constructor
  · rw [← pow_add,← add_mul,(h.mul_right p).neg_one_pow]
  · have e : Even (q*p + q) := by
      rw [Nat.even_iff]
      rw [Nat.add_mod,Nat.mul_mod]
      have hp := Nat.even_iff.mp h
      rw [Nat.add_mod] at hp
      have hq := Nat.mod_two_eq_zero_or_one q
      have hr := Nat.mod_two_eq_zero_or_one p
      rcases hq with hq|hq <;> rcases hr with hr|hr <;> simp [hq,hr] at *
    apply mul_right_cancel₀ (show (-1 : ℚ)^q ≠ 0 by simp)
    rw [← pow_add,e.neg_one_pow,← pow_add,(show Even (q+q) from ⟨q,rfl⟩).neg_one_pow]

theorem productTrace {d : ℕ} (hd : Even d)
    (hf : ∀ j, FiniteDimensional ℚ (CohQ X j))
    (hz : ∀ j, d < j → Subsingleton (CohQ X j))
    (I : ∀ n, CohQ X n →ₗ[ℚ] ℚ)
    (J : ∀ n, CohQ (productSpace X X) n →ₗ[ℚ] ℚ)
    (D : CohQ (productSpace X X) d) (L : CohQ (productSpace X X) d →ₗ[ℚ] ℚ)
    (dual : ∀ p q, p+q=d → ∃ e : CohQ X p ≃ₗ[ℚ] Module.Dual ℚ (CohQ X q),
      ∀ x y, e x y = I _ (prodQ X p q x y))
    (pair : ∀ i : Diagonal d, ∀ v w,
      L (blockMap X i (v ⊗ₜ[ℚ] w)) = I _ (prodQ X _ _ v w))
    (proj : ∀ i : Diagonal d, ∀ v w,
      J _ (prodQ (productSpace X X) d d (blockMap X i (v ⊗ₜ[ℚ] w)) D) =
        I _ (prodQ X _ _ v w))
    (crossEv : ∀ v w, J _ (cross ℚ X X d d (v ⊗ₜ[ℚ] w)) = I d v * I d w) :
    L D = (eulerSum (fun j => Module.finrank ℚ (CohQ X j)) d : ℚ) := by
  apply diagonalTrace hf
  intro i
  have hi := i.property
  obtain ⟨e,he⟩ := dual _ _ hi
  have hs := productSign (p := i.val.1) (q := i.val.2) (hi.symm ▸ hd)
  refine ⟨e,fun y x => (J _).comp (prodQ (productSpace X X) d d
    (blockMap X (flipDegree i) (y ⊗ₜ[ℚ] x))),fun v w => (pair i v w).trans (he v w).symm,?_,?_,?_⟩
  · intro y x v w
    rw [LinearMap.comp_apply,productIntegral]
    have hcross : ∀ p q, p=d → q=d → ∀ a b,
        J _ (cross ℚ X X p q (a ⊗ₜ[ℚ] b)) = I p a * I q b := by
      rintro _ _ rfl rfl
      exact crossEv
    simp only [flipDegree]
    rw [hcross _ _ ((Nat.add_comm _ _).trans hi) hi,swapIntegral I _ _ v y,he,he,
        ← mul_assoc,← mul_assoc,hs.1,one_mul]
  · intro y x j hji z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
    | tmul a b =>
      rw [LinearMap.comp_apply,productIntegral]
      have hj := j.property
      have hne : i.val.1 ≠ j.val.1 := fun h =>
        hji (Subtype.ext (Prod.ext h.symm (by omega)))
      rcases lt_or_gt_of_ne hne with h|h
      · have := hz (i.val.2+j.val.1) (by omega)
        rw [Subsingleton.elim (prodQ X _ _ y a) 0,TensorProduct.zero_tmul,map_zero,map_zero,mul_zero]
      · have := hz (i.val.1+j.val.2) (by omega)
        rw [Subsingleton.elim (prodQ X _ _ x b) 0,TensorProduct.tmul_zero,map_zero,map_zero,mul_zero]
  · intro y x
    rw [LinearMap.comp_apply,proj,he]
    exact (swapIntegral I _ _ x y).trans (by rw [hs.2])
end Product

open private absChain abs_boundary from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
open P202Specs.CohomologyPairs (ordinaryCochains)
open P202Specs.UniversalCoefficientsCohomology (evaluation)
open P202Specs.CupProduct (cocycleValue hPullback)
open P202Specs.SpheresDisks (classOf)
section Integrals
variable {X : TopCat.{0}} {n : ℕ}
abbrev Cy (X : TopCat.{0}) (n : ℕ) := (ordinaryCochains ℚ ℚ X).cycles (n : ℤ)
abbrev πQ (X : TopCat.{0}) (n : ℕ) := P202.CupProduct.classMap ℚ X n
abbrev valueQ (X : TopCat.{0}) (n : ℕ) := cocycleValue ℚ X n

def Integrates (z : Chains ℚ X n) (I : ∀ k, CohQ X k →ₗ[ℚ] ℚ) : Prop :=
  ∀ a : Cy X n, I n (πQ X n a) = valueQ X n a z

def integral (μ : homology ℚ ℚ X (n : ℤ)) (k : ℕ) : CohQ X k →ₗ[ℚ] ℚ :=
  if h : n = k then
    (evaluation ℚ ℚ (ordinaryComplex ℚ ℚ X) (k : ℤ)).flip (h ▸ μ)
  else 0

lemma integral_eq (μ : homology ℚ ℚ X (n : ℤ)) (a : CohQ X n) :
    integral (X := X) (n := n) μ n a =
      evaluation ℚ ℚ (ordinaryComplex ℚ ℚ X) (n : ℤ) a μ := by
  unfold integral
  rw [dite_eq_left rfl]
  rfl

lemma integral_rep (z : Chains ℚ X n)
    (h : (ordinaryComplex ℚ ℚ X).d (n : ℤ) ((n : ℤ)-1) (absChain ℚ z) = 0) :
    Integrates z (integral (X := X) (n := n) (classOf ℚ _ _ _ h)) := by
  intro a
  rw [integral_eq]
  let K := ordinaryComplex ℚ ℚ X
  let c := K.cyclesMk (absChain ℚ z) ((n : ℤ)-1)
    ((ComplexShape.down ℤ).next_eq' (by simp)) h
  refine (DCup.eval_rep ℚ K n a c).trans ?_
  have hc : K.iCycles n c = absChain ℚ z := K.i_cyclesMk _ _ _ _
  rw [hc]
  rfl

lemma integral_dual (S : Manifold d .euclidean M)
    (q : P202Specs.LocalOrientation.Orientation ℚ (forgetSmooth S))
    (μ : homology ℚ ℚ (TopCat.of M) (d : ℤ))
    (hμ : HasLocalValues ℚ q.val Set.univ (absoluteToSupported ℚ M d μ))
    (hf : ∀ j, FiniteDimensional ℚ (FiltrationRanks.H ℚ (TopCat.of M) j))
    (p k : ℕ) (h : p+k=d) :
    ∃ e : CohQ (TopCat.of M) p ≃ₗ[ℚ] Module.Dual ℚ (CohQ (TopCat.of M) k),
      ∀ x y, e x y = integral (X := TopCat.of M) (n := d) μ _
        (prodQ (TopCat.of M) p k x y) := by
  subst d
  obtain ⟨e,he⟩ := OrdinaryDuality.pairing p k M _ q isCompact_univ μ hμ (hf k)
    ((cupRing ℚ).ring (TopCat.of M))
  exact ⟨e,fun x y => (he x y).trans (integral_eq _ _).symm⟩
end Integrals

section Products
open P202Specs.AlexanderWhitney (firstProjection secondProjection)
open P202Specs.CupProduct (cup)
open P202Specs.CohomologyPairs (ordinaryCochainFunctor)
open scoped TensorProduct
variable {X Y : TopCat.{0}} {p k : ℕ}
def cyPull (f : X ⟶ Y) (a : Cy Y p) : Cy X p :=
  HomologicalComplex.cyclesMap ((ordinaryCochainFunctor ℚ ℚ).map f.op) (p : ℤ) a

lemma cyPull_value (f : X ⟶ Y) (a : Cy Y p) :
    valueQ X p (cyPull f a) = P202Specs.CupProduct.pullback ℚ f p (valueQ Y p a) :=
  P202.CupProduct.cocycleValue_pullback ℚ f p a

lemma prod_rep (a : Cy X p) (b : Cy X k) :
    ∃ c : Cy X (p+k), valueQ X _ c = cup ℚ X _ _ (valueQ X _ a) (valueQ X _ b) ∧
      prodQ X p k (πQ X p a) (πQ X k b) = πQ X _ c :=
  ((cupRing ℚ).ring X).represents p k a b

lemma cross_rep (a : Cy X p) (b : Cy X k) :
    ∃ c : Cy (productSpace X X) (p+k),
      valueQ _ _ c = cup ℚ _ p k
        (P202Specs.CupProduct.pullback ℚ (firstProjection X X) p (valueQ X p a))
        (P202Specs.CupProduct.pullback ℚ (secondProjection X X) k (valueQ X k b)) ∧
      cross ℚ X X p k (πQ X p a ⊗ₜ[ℚ] πQ X k b) = πQ _ _ c := by
  obtain ⟨c,hc,he⟩ := prod_rep (cyPull (firstProjection X X) a) (cyPull (secondProjection X X) b)
  rw [cyPull_value,cyPull_value] at hc
  refine ⟨c,hc,(Products.crossCup ℚ X X p k _ _).trans ?_⟩
  rw [show hPullback ℚ (firstProjection X X) _ (πQ X p a) = πQ _ _ (cyPull _ a) from
    P202.CupProduct.hPullback_homologyπ ℚ (firstProjection X X) p a,
    show hPullback ℚ (secondProjection X X) _ (πQ X k b) = πQ _ _ (cyPull _ b) from
    P202.CupProduct.hPullback_homologyπ ℚ (secondProjection X X) k b]
  exact he

lemma pull_retract (f : X ⟶ Y) (g : Y ⟶ X) (e : f ≫ g = 𝟙 X)
    (a : P202Specs.CupProduct.Cochain ℚ X p) :
    P202Specs.CupProduct.pullback ℚ f p (P202Specs.CupProduct.pullback ℚ g p a) = a := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ X p)).ext
  intro σ
  simp only [Finsupp.coe_basisSingleOne,P202Specs.CupProduct.pullback,LinearMap.lcomp_apply]
  erw [P202.SingularChains.chainMap_single,P202.SingularChains.chainMap_single]
  have h := congrArg (fun u => (TopCat.toSSet.map u).app (Opposite.op (SimplexCategory.mk p)) σ) e
  rw [TopCat.toSSet.map_comp,TopCat.toSSet.map_id] at h
  exact congrArg (fun t => a (Finsupp.single t 1)) h

lemma pull_block (i : Diagonal d) (v : CohQ X i.val.1) (w : CohQ X i.val.2)
    (I : ∀ n, CohQ X n →ₗ[ℚ] ℚ) :
    I d (hPullback ℚ (P202Specs.CupProduct.diagonalMap X) d (blockMap X i (v ⊗ₜ[ℚ] w))) =
    I _ (prodQ X _ _ v w) := by
  rcases i with ⟨⟨p,k⟩,rfl⟩
  obtain ⟨a,rfl⟩ := P202.CupProduct.classMap_surjective ℚ X p v
  obtain ⟨b,rfl⟩ := P202.CupProduct.classMap_surjective ℚ X k w
  obtain ⟨c,hc,ec⟩ := cross_rep a b
  obtain ⟨u,hu,eu⟩ := prod_rep a b
  let f := P202Specs.CupProduct.diagonalMap X
  have ce : cyPull f c = u := by
    apply P202.CupProduct.cocycleValue_injective ℚ X _
    change valueQ X _ _ = valueQ X _ _
    rw [cyPull_value,hc,P202.CupProduct.cup_natural,pull_retract f _ rfl,pull_retract f _ rfl,hu]
  simp only [blockMap,LinearMap.comp_apply,crossGrade,DirectSum.toModule_lof,cast_eq]
  rw [ec,eu,← ce]
  exact congrArg (I _) (P202.CupProduct.hPullback_homologyπ ℚ f _ c)
end Products

section Shuffle
open BDiagonalCross
open P202Specs.AlexanderWhitney (firstProjection secondProjection)
open P202Specs.CupProduct (cup delta)
variable {X : TopCat.{0}} {n : ℕ}

lemma shuffle_pair (a b : Cy X (n+1)) (z : Chains ℚ X (n+1))
    (hz : P202Specs.SingularChains.boundary ℚ ℚ X n z = 0) :
    integrate (valueQ X _ a) (valueQ _ _ (cyPull (secondProjection X X) b))
      (z ⊗ₜ[ℚ] z) = valueQ X _ a z * valueQ X _ b z := by
  let A := valueQ X _ a
  let B := valueQ _ _ (cyPull (secondProjection X X) b)
  obtain ⟨h,k⟩ := invariance A (P202.CupProduct.cocycleValue_delta ℚ X _ a)
    B (P202.CupProduct.cocycleValue_delta ℚ _ _ _) z hz
  refine h.symm.trans ?_
  let U := Chains ℚ X (n+1)
  let F := integrate (A.comp (normMap X _)) B
  have gen (σ τ : Simplex X (n+1)) :
      F (Finsupp.single σ 1 ⊗ₜ[ℚ] Finsupp.single τ 1) =
      A.comp (normMap X _) (Finsupp.single σ 1) * valueQ X _ b (Finsupp.single τ 1) := by
    unfold F B
    rw [on_basis,cyPull_value,pull_retract _ _ rfl]
    rfl
  have eq (u v : U) : F (u ⊗ₜ[ℚ] v) = A.comp (normMap X _) u * valueQ X _ b v := by
    let T := TensorProduct.mk ℚ U U
    have H : F.comp (T.flip v) = valueQ X _ b v • A.comp (normMap X _) := by
      apply (Finsupp.basisSingleOne : Module.Basis _ ℚ U).ext
      intro σ
      let s : U := Finsupp.single σ 1
      have E : F.comp (T s) = A.comp (normMap X _) s • valueQ X _ b := by
        apply (Finsupp.basisSingleOne : Module.Basis _ ℚ U).ext
        exact gen σ
      change F.comp (T s) v = valueQ X _ b v * A.comp (normMap X _) s
      rw [E,LinearMap.smul_apply,smul_eq_mul,mul_comm]
    change F.comp (T.flip v) u = _
    rw [H,LinearMap.smul_apply,smul_eq_mul,mul_comm]
  exact (eq z z).trans (congrArg (· * valueQ X _ b z) k)

lemma crossIntegral (z : Chains ℚ X (n+1))
    (hz : P202Specs.SingularChains.boundary ℚ ℚ X n z = 0)
    {I : ∀ k, CohQ X k →ₗ[ℚ] ℚ} {J : ∀ k, CohQ (productSpace X X) k →ₗ[ℚ] ℚ}
    (hi : Integrates z I) (hj : Integrates (DiskSpec.cross ℚ (p := n+1) (q := n+1) z z) J)
    (v w : CohQ X (n+1)) :
    J _ (cross ℚ X X _ _ (v ⊗ₜ[ℚ] w)) = I _ v * I _ w := by
  obtain ⟨a,rfl⟩ := P202.CupProduct.classMap_surjective ℚ X _ v
  obtain ⟨b,rfl⟩ := P202.CupProduct.classMap_surjective ℚ X _ w
  obtain ⟨c,hc,ec⟩ := cross_rep a b
  rw [ec,hj,hc,hi,hi]
  have he := shuffle_pair a b z hz
  rw [cyPull_value] at he
  exact he
end Shuffle

section Comparison
open BDiagonalCross EmbeddingSpec GysinLeftAction ThomSpec
variable {X Y : TopCat.{0}} {n : ℕ}
abbrev QZ (X : TopCat.{0}) := Z (X := X) (constLine ℚ X)

lemma scalarRepresentative (a : Cy X n) :
    ∃ b : QZ X n, dual (X := X) b.val.val = valueQ X n a := by
  let E := fun k => Compare.evaluate X (ModuleCat.of ℚ ℚ) k
  let c := (E n).symm (valueQ X n a)
  have hc : E n c = valueQ X n a := (E n).apply_symm_apply _
  have h : coboundary (constLine ℚ X) n c = 0 := by
    apply (E (n+1)).injective
    rw [map_zero]
    apply LinearMap.ext
    intro z
    refine (((Compare.constants (ModuleCat.of ℚ ℚ) n).1 X).2.2.2 c z).trans ?_
    change E n c _ = _
    rw [hc]
    exact LinearMap.congr_fun (P202.CupProduct.cocycleValue_delta ℚ X n a) z
  exact ⟨⟨⟨c,fun _ h => (h (Top03Specs.LocalSingular.initial _)).elim⟩,
    LinearMap.mem_ker.mpr (Subtype.ext h)⟩,hc⟩

lemma scalarPullDual (f : X ⟶ Y) (a : QZ Y n) :
    dual (X := X) (scalarPull f a).val.val =
      P202Specs.CupProduct.pullback ℚ f n (dual (X := Y) a.val.val) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ X n)).ext
  intro σ
  simp only [Finsupp.coe_basisSingleOne,dual_single,pull_single]
  rfl

lemma scalarMulDual (a b : QZ X n) :
    dual (X := X) (act (P := absPair X) rfl a b).val.val =
      P202Specs.CupProduct.cup ℚ X n n (dual a.val.val) (dual b.val.val) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ X (n+n))).ext
  intro σ
  simp only [Finsupp.coe_basisSingleOne,P202.CupProduct.cup_single,one_mul,dual_single]
  rfl
end Comparison

section Projection
open BDiagonalCross EmbeddingSpec GysinLeftAction ThomSpec
open P202Specs.AlexanderWhitney (firstProjection)
open P202Specs.CupProduct (diagonalMap)
open private projectionZero mul mulSub evalEq shuffleClosed absClosed from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiagonalProjection
variable {X : TopCat.{0}} {n : ℕ}
local notation "Y" => productSpace X X
local notation "Δ" => diagonalMap X
local notation "F" => firstProjection X X

def KillsKernel (X : TopCat.{0}) {d : ℕ} (b : QZ (productSpace X X) d) : Prop :=
  ∀ a : QZ (productSpace X X) d, scalarPull (diagonalMap X) a = 0 →
    (Submodule.Quotient.mk (act (P := absPair (productSpace X X)) rfl a b) :
      Coh (X := productSpace X X) (constLine ℚ (productSpace X X)) (d+d)) = 0

omit [CompactSpace M] in
lemma kernel_of_push {S : Manifold d .euclidean M}
    {P : Manifold (d+d) .euclidean (M × M)}
    {N : SmoothManifolds.BundleOperationsData.NormalBundle S P (diag M)}
    {D : Comparison.Presentation (SmoothManifolds.AbstractTubularData.normalBundle N)}
    {O : BOrientationSpec.Orientation D.V} {g : ∀ x, BOrientationSpec.H D.V x}
    {t : constLine ℤ M ≅ O.system} {hp : 0 < D.V.rank}
    {b : coc ℚ (M × M) d} (hr : D.V.rank = d) (hb : pushEuler N D O g t hp ℚ b) :
    KillsKernel (TopCat.of M) b := by
  obtain ⟨⟨G,⟨_,_,_,_,_,_,hf,_⟩,u,_,hu⟩,_⟩ := hb
  intro a ha
  refine projectionZero (diagonalMap (TopCat.of M)) _ _ G hf u ((Nat.zero_add _).trans hr)
    b hu a ?_
  rw [ha]
  rfl

lemma projectionEval (b : QZ Y (n+1)) (hk : KillsKernel X b)
    (z : Chains ℚ X (n+1)) (hz : P202Specs.SingularChains.boundary ℚ ℚ X n z = 0)
    (hv : ∀ x : X, P202Specs.CupProduct.pullback ℚ (vert (X := X) x) _
      (dual (X := Y) b.val.val) z = 1)
    (a : QZ Y (n+1)) :
    P202Specs.CupProduct.cup ℚ Y _ _ (dual a.val.val) (dual b.val.val)
      (DiskSpec.cross ℚ (p := n+1) (q := n+1) z z) =
      P202Specs.CupProduct.pullback ℚ Δ _ (dual a.val.val) z := by
  let u := scalarPull Δ a
  let c := scalarPull F u
  have h : scalarPull Δ (a - (1 : ℚ) • c) = 0 := by
    rw [one_smul]
    refine Subtype.ext (Subtype.ext ?_)
    funext σ
    change (a.val.val (Top03Specs.LocalSingular.postcompose Δ σ) : ℚ) - a.val.val (Top03Specs.LocalSingular.postcompose Δ σ) = 0
    exact sub_self _
  have h0 := hk _ h
  change (Submodule.Quotient.mk (mul rfl (a - (1 : ℚ) • c) b) :
    Coh (X := Y) (constLine ℚ Y) _) = 0 at h0
  have he := mulSub a c b 1
  rw [he,one_smul] at h0
  have heq := sub_eq_zero.mp (show
    (Submodule.Quotient.mk (act (P := absPair Y) rfl a b) : Coh (X := Y) (constLine ℚ Y) _) -
    Submodule.Quotient.mk (act (P := absPair Y) rfl c b) = 0 from h0)
  have hval := evalEq (X := Y) _ _ heq (DiskSpec.cross ℚ (p := n+1) (q := n+1) z z)
    (shuffleClosed z hz)
  rw [← scalarMulDual]
  refine hval.trans ?_
  have e := shuffle_eval _ (closed u) _ (closed b) z hz hv
  unfold integrate at e
  rw [← left_dual] at e
  refine e.trans ?_
  exact DFunLike.congr_fun (scalarPullDual Δ a) z
end Projection

section Trace
open private absClosed shuffleClosed from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiagonalProjection
open BDiagonalCross
open P202Specs.CupProduct (diagonalMap)
variable {X : TopCat.{0}} {n : ℕ}

theorem traceCalc (hd : Even (n+1))
    (hf : ∀ j, FiniteDimensional ℚ (CohQ X j))
    (hz' : ∀ j, n+1 < j → Subsingleton (CohQ X j))
    (z : Chains ℚ X (n+1)) (hz : P202Specs.SingularChains.boundary ℚ ℚ X n z = 0)
    (I : ∀ k, CohQ X k →ₗ[ℚ] ℚ) (hi : Integrates z I)
    (pd : ∀ p q, p+q=n+1 → ∃ e : CohQ X p ≃ₗ[ℚ] Module.Dual ℚ (CohQ X q),
      ∀ x y, e x y = I _ (prodQ X p q x y))
    (b : QZ (productSpace X X) (n+1)) (hk : KillsKernel X b)
    (hv : ∀ x : X, P202Specs.CupProduct.pullback ℚ (vert (X := X) x) _
      (dual (X := productSpace X X) b.val.val) z = 1) :
    P202Specs.CupProduct.pullback ℚ (diagonalMap X) _ (dual b.val.val) z =
    (eulerSum (fun j => Module.finrank ℚ (CohQ X j)) (n+1) : ℚ) := by
  let Y := productSpace X X
  let m := n+1
  let f := diagonalMap X
  let zz := DiskSpec.cross ℚ (p := m) (q := m) z z
  have hzz := absClosed zz (shuffleClosed z hz)
  let J := integral (X := Y) (n := m+m) (classOf ℚ _ _ _ hzz)
  have hj : Integrates zz J := integral_rep zz hzz
  let B := P202.CupProduct.cycleOfCochain ℚ Y m _ (closed b)
  have hb : valueQ Y m B = dual (X := Y) b.val.val :=
    P202.CupProduct.cocycleValue_cycleOfCochain ℚ Y m _ _
  let D := πQ Y m B
  let L := (I m).comp (hPullback ℚ f m)
  have pull (a : Cy Y m) : L (πQ Y m a) =
      P202Specs.CupProduct.pullback ℚ f m (valueQ Y m a) z := by
    change I m (hPullback ℚ f m (πQ Y m a)) = _
    rw [show hPullback ℚ f m (πQ Y m a) = πQ X m (cyPull f a) from
      P202.CupProduct.hPullback_homologyπ ℚ f m a,hi,cyPull_value]
  have proj (u : CohQ Y m) : J _ (prodQ Y m m u D) = L u := by
    obtain ⟨a,rfl⟩ := P202.CupProduct.classMap_surjective ℚ Y m u
    obtain ⟨c,hc,ec⟩ := prod_rep a B
    obtain ⟨w,hw⟩ := scalarRepresentative a
    unfold D
    rw [ec,hj,hc,hb,pull,← hw]
    exact projectionEval b hk z hz hv w
  have h := pull B
  rw [hb] at h
  exact h.symm.trans (productTrace hd hf hz' I J D L pd
    (fun i v w => pull_block i v w I)
    (fun i v w => (proj _).trans (pull_block i v w I)) (crossIntegral z hz hi hj))
end Trace

section Vertical
open BDiagonalVertical EmbeddingSpec ThomClassSpec ThomSpec
open SmoothManifolds.BundleOperationsData SmoothManifolds.AbstractTubularData
open P202Specs.LocalOrientation (localPair chartInclusion)
open P202Specs.CohomologyPairs (relativeCohomology)
open private tubeGerm deform patchLift compareValue normalValue mapped from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiagonalVertical

set_option maxHeartbeats 4000000 in
/-- Vertical evaluation on the whole fundamental cycle. Only the local
restriction at x is needed, even when the manifold has several components. -/
lemma sliceIntegral {S : Manifold d .euclidean M} {s : SignedCharts S}
    {q : P202Specs.LocalOrientation.Orientation ℚ (forgetSmooth S)}
    (hq : Matches ℚ s q.val) {P : Manifold (d+d) .euclidean (M × M)}
    (hP : Diagonal.Product S S P) (hi : IsSmoothEmbedding S P (diag M))
    (N : NormalBundle S P (diag M)) (D : Comparison.Presentation (normalBundle N))
    (g : ∀ x, BOrientationSpec.H D.V x) (hr : D.V.rank = d)
    (hid : identified N D g s)
    (e : Lift D.V) (t : P202Specs.ThomClass.Orientation ℚ N D.V.rank)
    (he : ∀ x, LiftCompatible D.V x (e x))
    (ht : ∀ x, ∃ j : ThomSpec.fiberPair D.V x ⟶ P202Specs.ThomClass.fiberPair N x,
      (∀ z, (j.map z).val = ⟨x,(D.e x).symm z.down⟩) ∧
      NormalOrderSpec.dual (diag M) N ℚ D x j (e x (g x)) (t.generator x))
    (C : relativeCohomology ℚ ℚ (supportPair (diag M)) D.V.rank)
    (y : cycles ℚ (supportPair (diag M)) (constLine ℚ (M × M)) D.V.rank)
    (hC : embedded ℚ N t C)
    (hy : NormalOrderSpec.represents ℚ (supportPair (diag M)) D.V.rank y.val.val C)
    (b : coc ℚ (M × M) d) (hb : HEq b.val.val y.val.val)
    (z : Chains ℚ (TopCat.of M) d) (u : SupportedGroup ℚ M Set.univ d)
    (hz : DiskSpec.Represents ℚ (supportedPair M Set.univ) z u)
    (hu : HasLocalValues ℚ q.val Set.univ u) (x : M) :
    P202Specs.CupProduct.pullback ℚ (BDiagonalCross.vert (X := TopCat.of M) x) d
      (BDiagonalCross.dual (X := TopCat.of (M × M)) b.val.val) z = 1 := by
  have hz' : DiskSpec.Represents ℚ (localPair M x) z (q.val x) := by
    rw [← hu x (Set.mem_univ _)]
    exact BDiagonalCross.at_point z u hz x
  let f := fun σ => (b.val.val (Top03Specs.LocalSingular.postcompose (verticalMap x).map σ) : ℚ)
  rw [BDiagonalCross.vertical_dual (X := TopCat.of M) x f _ (fun _ => rfl)]
  change ev (R := ℚ) f z = 1
  unfold f
  rw [evPush]
  obtain ⟨K,hK⟩ := (ThomLocal.normalized ℚ hi N (fun _ => by omega) t).1
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  let p : c.source := ⟨x,hx⟩
  obtain ⟨L,_,hcoord,hframe⟩ := hid
  obtain ⟨A,hA,_,hquot⟩ := hcoord x
  obtain ⟨B,hB,γ,hγ,hg⟩ := hframe c hc p
  obtain ⟨j,hj,hj'⟩ := ht x
  let U := (OrientationSpec.frame d).symm.trans B
  let J := LinearSignSpec.induced U ≫ upPair D.V x ≫ j
  let R := U.toLinearEquiv.trans (D.e x).symm
  have eq (v : TangentSpace P (x,x)) :
      R (N.sourceTangent.fiberCoordinates.equiv c hc x hx ((A v).2 - (A v).1)) =
        BDiagonalSpec.quot N x v := by
    let W := N.sourceTangent.fiberCoordinates.equiv c hc x hx
    apply (D.e x).injective
    refine ((D.e x).apply_symm_apply _).trans ?_
    rw [hquot]
    change B ((OrientationSpec.frame d).symm (W _)) = _
    rw [hB,ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg _ (W.symm_apply_apply _)
  obtain ⟨F,h0,hF,hder⟩ := tubeGerm N hP K hK c hc p J R
    (fun v => hj (ULift.up (U v))) A hA eq
  obtain ⟨V,i,k,hi',hk,⟨H⟩⟩ := deform N K c p J F h0 hF hder
  obtain ⟨a,ha,ha'⟩ := hq c hc p
  obtain ⟨w,hw,hw'⟩ := patchLift c p V i hi' a
  refine compareValue hr (verticalMap x) k (V.cut.inclusion ≫ J)
    (P202Specs.ThomClass.sliceToAmbient N K x) (P202Specs.ThomClass.sliceToFiber N K x)
    (q.val x) w ?_ hk (t.generator x) C ((ThomLocal.disk ℚ N t C).mpr hC K hK x)
    ?_ y.val.val hy b.val.val hb z hz'
  · refine Eq.trans ?_ (congrArg (fun l => l w) (P202.PrismHomotopy.relativeHomology ℚ ℚ H d).1)
    change _ = (homQ d).map (i ≫ chartInclusion c p ≫ verticalMap x) w
    rw [mapped,hw,mapped,ha]
  · intro T hT
    rw [mapped,hw']
    exact normalValue D.V x j (g x) (e x) (t.generator x) (he x) hj' hr B
      (unitSign (s.sign c hc p)) γ hγ hg _ ha' T hT
end Vertical

open private absClosed from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiagonalProjection

lemma rationalEuler {n : ℕ} (S : Manifold (n+1) .euclidean M) (hd : Even (n+1))
    (q : P202Specs.LocalOrientation.Orientation ℚ (forgetSmooth S))
    (b : coc ℚ (M × M) (n+1)) (hk : KillsKernel (TopCat.of M) b)
    (z : Chains ℚ (TopCat.of M) (n+1)) (u : SupportedGroup ℚ M Set.univ (n+1))
    (hz : DiskSpec.Represents ℚ (supportedPair M Set.univ) z u)
    (hu : HasLocalValues ℚ q.val Set.univ u)
    (hv : ∀ x : M, P202Specs.CupProduct.pullback ℚ (BDiagonalCross.vert (X := TopCat.of M) x) _
      (BDiagonalCross.dual (X := TopCat.of (M × M)) b.val.val) z = 1) :
    ∃ fin : HomologyFiniteType ℚ M,
      ev (R := ℚ) (fun σ => b.val.val (Top03Specs.LocalSingular.postcompose
        (TopCat.ofHom (diag M)) σ)) z = (topologicalEuler M fin : ℚ) := by
  obtain ⟨hf,fin,_,hs⟩ := morseFinite S ⟨inferInstance,intrinsicBoundary_euclidean S⟩
  refine ⟨fin,?_⟩
  rw [hs]
  have hc := BDiagonalCross.cycle z u hz
  let X := TopCat.of M
  let μ : homology ℚ ℚ X ((n+1 : ℕ) : ℤ) := classOf ℚ _ _ _ (absClosed z hc)
  have hμ : HasLocalValues ℚ q.val Set.univ (absoluteToSupported ℚ M (n+1) μ) := by
    obtain ⟨h,rfl⟩ := hz
    have e := P202.MayerVietoris.classOf_map.{0,0}
      (P202Specs.RelativeSingularChains.projection (ordinaryFunctor ℚ ℚ)
        (supportedPair M Set.univ)) _ _ (absClosed z hc) h
    exact e.symm ▸ hu
  have val := traceCalc hd (X := X) (fun j => (hf j).2.1)
    (fun j h => ((hf j).2.2.2 h).2) z hc _ (integral_rep z (absClosed z hc))
    (integral_dual S q μ hμ (fun j => (hf j).1)) b hk hv
  rw [← val]
  exact DFunLike.congr_fun (scalarPullDual (TopCat.ofHom (diag M)) b) z

set_option maxHeartbeats 3000000 in
theorem evenTangentEuler (S : Manifold d .euclidean M) (o : DetData.SmoothOrientation S)
    (hd : 0 < d) (hev : Even d) : TangentFormula S o := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨P,hP,hi,_,N,D,O,g,t,hp,s,q,hr,hs,hq,hid,hg,ht,unit⟩ :=
    BDiagonal.orientedSelf S o hd
  obtain ⟨a,b,ha,hb,hcast,_,e,T,C,y,he,hT,hC,hy,hby⟩ :=
    BDiagonal.coefficientUnit N D O g t hp hi hr hg unit
  obtain ⟨r,z,u,hm,hz,hu⟩ := integralCycle S o s hs
  obtain ⟨w,hw,_⟩ := Orientation.compact ℚ (n+1) M _ q Set.univ isCompact_univ
  have hz' := Orientation.coefficients ℤ ℚ (Int.castRingHom ℚ) (n+1) M S s r q hm hq
    Set.univ isCompact_univ u w hu hw z hz
  obtain ⟨fin,hfin⟩ := rationalEuler S hev q b (kernel_of_push hr hb) _ w hz' hw
    (sliceIntegral (q := q) hq hP hi N D g hr hid e T he hT C y hC hy b hby _ w hz' hw)
  obtain ⟨L,hL,_,hframe⟩ := hid
  obtain ⟨a',ha',hclass⟩ := ha.2
  refine ⟨fin,s,r,D.V,O,g,t,hp,hr,hs,hm,⟨N.sourceTangent,N.sourceRealization,L,hL,hframe⟩,
    hg,ht,a',z,u,hclass,hz,hu,?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [ha']
  exact (eval_cast (X := TopCat.of M) (n := n+1)
    (fun σ => a.val.val (Top03Specs.LocalSingular.postcompose (TopCat.ofHom (diag M)) σ))
    (fun σ => b.val.val (Top03Specs.LocalSingular.postcompose (TopCat.ofHom (diag M)) σ))
    (fun _ => hcast _) z).symm.trans hfin

theorem tangentEuler : tangentEulerType := by
  intro d M _ _ S o hd
  rcases Nat.even_or_odd d with he | ho
  · exact evenTangentEuler S o hd he
  · exact oddTangentEuler S o hd ho

end JointTopology.Bundles
