import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitWeights
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ConeDual
import MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Invariants.TorusWeights
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Multiplicative.CharacterDescent
import Batteries.Tactic.OpenPrivate

open LinearAlgebraicGroups MvPolynomial
open LinearAlgebraicGroups.Specs.DiagonalizableGroups
open scoped TensorProduct
noncomputable section
universe u
namespace GeoVolumeTwo.GitWeights
open Toric
variable {k M I A : Type u} [Field k] [AddCommGroup M] [CommRing A] [Algebra k A]

theorem weightBasis : diagonalize.{u} := by
  classical
  intro k M V _ _ _ _ _ ρ
  have h := RepTheorySurvey.Invariants.TorusWeights.weightDecomposition ρ
  let b := fun m => Module.finBasis k (WeightDecomposition.weightSpace ρ m)
  let c := h.collectedBasis b
  exact ⟨_, @Fintype.ofFinite _ (Module.Finite.finite_basis c),
    c, fun i => i.1.toAdd, fun i =>
      WeightDecomposition.mem_weightSpace.mp (h.collectedBasis_mem b i)⟩

section
open CategoryTheory LinearAlgebraicGroups.Specs LinearAlgebraicGroups.Descent
open private specGroupMap_comp from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Affine.ClosedSubgroups
open private splitGroupHomEquiv from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Multiplicative.CharacterDescent

private def exponentEquiv (M : Type u) [AddCommGroup M] :
    Multiplicative (Toric.Character M) ≃* (Multiplicative M →* IntegerCharacters.{u}) where
  toFun n := {
    toFun := fun m => ⟨.ofAdd (n.toAdd m.toAdd)⟩
    map_one' := by simp; rfl
    map_mul' := by intro a b; simp; rfl }
  invFun f := .ofAdd (AddMonoidHom.toIntLinearMap {
    toFun := fun m => (f (.ofAdd m)).down.toAdd
    map_zero' := by simp
    map_add' := by intro a b; simp })
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def generatorEquiv (M : Type u) [CommGroup M] :
    M ≃* (IntegerCharacters.{u} →* M) where
  toFun m := (zpowersHom _ m).comp MulEquiv.ulift.toMonoidHom
  invFun f := f integerGenerator
  left_inv m := show m ^ (1 : ℤ) = m by simp
  right_inv f := by
    ext a
    change f integerGenerator ^ a.down.toAdd = f a
    rw [← map_zpow]
    congr 1
    apply ULift.ext
    change Multiplicative.ofAdd (a.down.toAdd • (1 : ℤ)) = a.down
    simp
  map_mul' a b := by ext x; exact mul_zpow a b x.down.toAdd

theorem characterPairing : lattices.{u} := by
  intro k M _ _ hl
  obtain ⟨hf,hr⟩ := hl
  refine ⟨Module.bijective_dual_eval ℤ M,
    (generatorEquiv _).trans (splitGroupHomEquiv (k := k) _ _),
    (exponentEquiv M).trans (splitGroupHomEquiv (k := k) _ _), fun _ => rfl, ?_⟩
  intro m n
  let f := exponentEquiv M n
  change specGroupMap (groupAlgebraMap k f) ≫ specGroupMap (groupAlgebraMap k
    (generatorEquiv _ m)) = _
  rw [← specGroupMap_comp]
  congr 1
  apply CommHopfAlgCat.hom_ext
  change (MonoidAlgebra.mapDomainBialgHom k f).comp
      (MonoidAlgebra.mapDomainBialgHom k (generatorEquiv _ m)) = _
  rw [← MonoidAlgebra.mapDomainBialgHom_comp]
  congr 1
  exact MonoidHom.ext fun a => map_zpow f m a.down.toAdd
end

private lemma translateMono (w : I → M) (q : MvPolynomial I k →ₐ[k] A)
    (d : I →₀ ℕ) (c : k) :
    translate w q (monomial d c) =
      MonoidAlgebra.single (.ofAdd (-Finsupp.weight w d)) (q (monomial d c)) := by
  rw [translate, aeval_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod,
    map_prod]
  change MonoidAlgebra.single 1 (algebraMap k A c) * _ = _
  simp only [MonoidAlgebra.single_pow, MonoidAlgebra.prod_single,
    MonoidAlgebra.single_mul_single, one_mul, map_pow, MvPolynomial.C_eq_algebraMap,
    AlgHom.commutes]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [Finsupp.weight_apply, Finsupp.sum]

private lemma translateSum (w : I → M) (q : MvPolynomial I k →ₐ[k] A)
    (p : MvPolynomial I k) :
    translate w q p = ∑ d ∈ p.support, MonoidAlgebra.single
      (.ofAdd (-Finsupp.weight w d)) (q (monomial d (p.coeff d))) := by
  conv => lhs; rw [p.as_sum, translate, map_sum]
  exact Finset.sum_congr rfl fun d _ => translateMono w q d _

open Classical in
private def projection (w : I → M) (p : MvPolynomial I k) :=
  ∑ d ∈ p.support with Finsupp.weight w d = 0, monomial d (p.coeff d)

private lemma project_fixed (w : I → M) (q : MvPolynomial I k →ₐ[k] A)
    (p : MvPolynomial I k) (hp : fixed w q p) : q (projection w p) = q p := by
  classical
  rw [fixed, translateSum] at hp
  have h := congrArg (fun z : MonoidAlgebra A (Multiplicative M) => z.coeff 1) hp
  simp [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply,
    ← Multiplicative.toAdd.injective.eq_iff] at h
  rw [projection, map_sum, Finset.sum_filter]
  exact h

private lemma supportProjection (w : I → M) (p : MvPolynomial I k) (d : I →₀ ℕ)
    (hd : d ∈ (projection w p).support) : d ∈ p.support ∧ Finsupp.weight w d = 0 := by
  classical
  unfold projection at hd
  obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp (support_sum hd)
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset h)
  exact Finset.mem_filter.mp he

private lemma fixed_of_support (w : I → M) (q : MvPolynomial I k →ₐ[k] A)
    (p : MvPolynomial I k) (hp : ∀ d ∈ p.support, Finsupp.weight w d = 0) :
    fixed w q p := by
  rw [fixed, translateSum]
  change _ = (MonoidAlgebra.singleAddHom 1) (q p)
  conv => rhs; rw [p.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hp d hd, neg_zero]
  rfl

theorem invariantForms : forms.{u} := by
  intro k M I _ _ w p
  refine ⟨fun h d hd => ?_, fixed_of_support w _ p⟩
  have he : projection w p = p := project_fixed w (AlgHom.id k _) p h
  exact (supportProjection w p d (by rwa [he])).2

theorem liftInvariant : lifting.{u} := by
  intro k M I A _ _ _ _ w q n p hp h
  refine ⟨projection w p, ?_, fixed_of_support _ _ _ (fun d hd =>
    (supportProjection w p d hd).2), project_fixed w q p h⟩
  intro d hd
  exact hp (mem_support_iff.mp (supportProjection w p d (mem_support_iff.mpr hd)).1)

private lemma hull_of_mono (w : I → M) (x : I → k) (d : I →₀ ℕ)
    (hd : 0 < d.degree) (hz : Finsupp.weight w d = 0)
    (c : k) (hv : eval x (monomial d c) ≠ 0) :
    (0 : RealSpace M) ∈ convexHull ℝ (active w x) := by
  classical
  rw [eval_monomial, Finsupp.prod] at hv
  have ha (i) (hi : i ∈ d.support) : toReal M (w i) ∈ active w x := by
    refine ⟨i, ?_, rfl⟩
    intro h
    apply hv
    rw [Finset.prod_eq_zero hi (by rw [h, zero_pow (Finsupp.mem_support_iff.mp hi)]),mul_zero]
  have hs : 0 < ∑ i ∈ d.support, (d i : ℝ) := by
    rw [Finsupp.degree_apply] at hd
    exact_mod_cast hd
  have he := congrArg (toReal M) hz
  simp only [Finsupp.weight_apply,Finsupp.sum,map_sum,map_nsmul,map_zero] at he
  have hm := d.support.centerMass_mem_convexHull (w := fun i => (d i : ℝ))
    (z := fun i => toReal M (w i)) (fun i _ => Nat.cast_nonneg _) hs ha
  simpa only [Finset.centerMass,Nat.cast_smul_eq_nsmul,he,smul_zero] using hm

private lemma clearRelation {J : Type} [Fintype J] (hl : IsLattice M)
    (v : J → M) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (hs : ∑ j, a j = 1)
    (hz : ∑ j, a j • toReal M (v j) = 0) :
    ∃ b : J → ℕ, 0 < ∑ j, b j ∧ ∑ j, b j • v j = 0 := by
  classical
  obtain ⟨hf,hr⟩ := hl
  obtain ⟨f,h1,hfpos⟩ := ConeDual.positiveProjection (Set.finite_range a)
  let q := fun j => f (a j)
  have hq (j) : 0 ≤ q j := by
    rcases (ha j).eq_or_lt with he|ht
    · simp [q, ← he]
    exact (hfpos _ ⟨j,rfl⟩ ht).le
  let D := ∏ j, (q j).den
  have hD : 0 < D := Finset.prod_pos fun j _ => (q j).den_pos
  let b := fun j => (∏ i ∈ Finset.univ.erase j, (q i).den) * (q j).num.toNat
  have hb (j) : (b j : ℚ) = D * q j := by
    dsimp [D,b]
    rw [← Finset.prod_erase_mul _ (fun i => (q i).den) (Finset.mem_univ j),
      Nat.cast_mul,Nat.cast_mul,mul_assoc,Rat.den_mul_eq_num]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq j))
  refine ⟨b, ?_, ?_⟩
  · rw [← Nat.cast_pos (α := ℚ), Nat.cast_sum]
    simp_rw [hb]
    rw [← Finset.mul_sum]
    apply mul_pos (by exact_mod_cast hD)
    simpa [q, ← map_sum, hs] using h1
  apply (Module.bijective_dual_eval ℤ M).injective
  ext n
  have ht : ∑ j, a j * (n (v j) : ℝ) = 0 := by
    have h := congrArg (extendCharacter M n) hz
    have ev (m : M) : extendCharacter M n (toReal M m) = (n m : ℝ) := pairing_lattice n m
    simpa only [map_sum,map_smul,smul_eq_mul,ev,map_zero] using h
  have hqz : ∑ j, q j * (n (v j) : ℚ) = 0 := by
    have he (x : ℝ) (z : ℤ) : f (x * z) = f x * z := by
      simpa [zsmul_eq_mul,mul_comm] using map_zsmul f z x
    simpa only [q,map_sum,he,map_zero] using congrArg f ht
  change n (∑ j, b j • v j) = n 0
  simp only [map_sum,map_nsmul,map_zero,nsmul_eq_mul]
  rw [← Int.cast_inj (α := ℚ), Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_natCast, hb, mul_assoc, ← Finset.mul_sum,hqz,
    mul_zero,Int.cast_zero]

private lemma mono_of_hull (hl : IsLattice M) (w : I → M) (x : I → k)
    (h : (0 : RealSpace M) ∈ convexHull ℝ (active w x)) :
    ∃ d : I →₀ ℕ, 0 < d.degree ∧ Finsupp.weight w d = 0 ∧
      eval x (monomial d (1 : k)) ≠ 0 := by
  classical
  obtain ⟨J,inst,a,z,ha,hs,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp h
  unfold active at hz
  choose i hi hi' using hz
  obtain ⟨b,hb,hv⟩ := clearRelation hl (fun j => w (i j)) a ha hs (by simpa only [hi'] using he)
  let d := ∑ j, Finsupp.single (i j) (b j)
  refine ⟨d,by simpa [d,Finsupp.degree_single] using hb,
    by simpa only [d,map_sum,Finsupp.weight_single] using hv,?_⟩
  rw [eval_monomial, one_mul, Finsupp.prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  apply pow_ne_zero
  intro hx
  apply Finsupp.mem_support_iff.mp hl
  unfold d
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro j _
  exact Finsupp.single_eq_of_ne (show l ≠ i j from fun h => hi j (h ▸ hx))

theorem weightTest : test.{u} := by
  classical
  intro k M I A _ _ _ _ _ hl w q x hx
  constructor
  · rintro ⟨n,hn,p,hp,hf,he⟩
    obtain ⟨r,hr,hrf,hq⟩ := liftInvariant w q n p hp hf
    have hv : eval x r ≠ 0 := by
      have h := hx (r-p) (by rw [map_sub,hq,sub_self])
      rw [map_sub,sub_eq_zero] at h
      rwa [h]
    rw [r.as_sum,map_sum] at hv
    obtain ⟨d,hd,hdv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    have hdeg : d.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hr (mem_support_iff.mp hd)
    exact hull_of_mono w x d (hdeg.symm ▸ hn) ((invariantForms w r).mp hrf d hd) _ hdv
  · intro h
    obtain ⟨d,hd,hz,he⟩ := mono_of_hull hl w x h
    refine ⟨d.degree,hd,monomial d 1,isHomogeneous_monomial _ rfl,?_,he⟩
    rw [fixed,translateMono,hz,neg_zero]
    rfl

open ConeDual in
theorem integralSeparation : separation.{u} := by
  classical
  intro M I _ _ hl w h
  let v := toReal M ∘ w
  have hp : RationalPolyhedral (Comb v) := by
    apply finiteComb (e := toReal M) (Set.finite_range w) (combCone v)
    · rintro _ ⟨i,rfl⟩
      exact combMem v i
    · intro D hd hi
      exact combSubset hd fun i => hi _ ⟨i,rfl⟩
  obtain ⟨n,hn,hs⟩ := positiveModLines hl hp
  refine ⟨n, fun i => ?_⟩
  have hi := combMem v i
  have hn' : 0 ≤ (n (w i) : ℝ) := by
    rw [← pairing_lattice]
    exact hn _ hi
  suffices 0 < (n (w i) : ℝ) by exact_mod_cast this
  apply lt_of_le_of_ne hn'
  intro he
  obtain ⟨a,ha,ha'⟩ := hs _ hi (by exact (pairing_lattice n (w i)).trans he.symm)
  let b := fun j => a j + if j = i then (1 : ℝ) else 0
  have hb (j) : 0 ≤ b j := add_nonneg (ha j) (by split <;> simp)
  have hb' : 0 < ∑ j, b j := Finset.sum_pos' (fun j _ => hb j)
    ⟨i,Finset.mem_univ _,by simpa [b] using add_pos_of_nonneg_of_pos (ha i) zero_lt_one⟩
  have hz : ∑ j, b j • v j = 0 := by
    simp [b, add_smul, Finset.sum_add_distrib, ite_smul, ← ha']
  have hm := Finset.univ.centerMass_mem_convexHull (w := b) (z := v)
    (s := Set.range v) (fun j _ => hb j) hb' (fun j _ => ⟨j,rfl⟩)
  apply h
  simpa only [Finset.centerMass,hz,smul_zero] using hm

/-- In the weight basis the coordinates of a representative v are b.repr v.
For a homogeneous coordinate quotient q, the kernel condition says that v
lies on the affine cone. The identity quotient gives projective space. -/
theorem representationTest {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (hl : IsLattice M)
    (ρ : RightComodule k (MonoidAlgebra k (Multiplicative M)) V) :
    ∃ (J : Type u) (_ : Fintype J) (b : Module.Basis J k V) (w : J → M),
      (∀ i, ρ.coaction (b i) = b i ⊗ₜ[k] MonoidAlgebra.of k _ (Multiplicative.ofAdd (w i))) ∧
      ∀ (v : V), v ≠ 0 → ∀ (B : Type u) [CommRing B] [Algebra k B]
        (q : MvPolynomial J k →ₐ[k] B),
        (∀ p, q p = 0 → eval (b.repr v) p = 0) →
        (semistable w q (b.repr v) ↔
          (0 : RealSpace M) ∈ convexHull ℝ (active w (b.repr v))) := by
  obtain ⟨J,inst,b,w,hw⟩ := weightBasis ρ
  exact ⟨J,inst,b,w,hw,fun v _ _ _ _ q => weightTest hl w q (b.repr v)⟩

end GeoVolumeTwo.GitWeights
