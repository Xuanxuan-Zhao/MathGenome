import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFlagLineCoordinates
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BUniversalLinePowers
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFlagLineCoordinates
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BUniversalLinePowers
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFlagPermutations
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTorusLines
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

/-! TOP06 3.1. The comparison with the product of projective spaces gives
ordered generators on the flag. The flag pullback is injective, and the
projective coefficients map to the elementary symmetric polynomials. -/

noncomputable section
namespace JointTopology.Bundles.UniversalRings
open TorusLines (Base B E)
open scoped Frames
open P202Specs.CupProduct JointTopology.Characteristic ProjectiveProducts
open BLerayLocal (pullComp pullId)
open CategoryTheory MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K R : Type} [RCLike K] [CommRing R] {r d : ℕ}

/-- The ordered monomials span, so commutation of the generators implies
commutation in the entire algebra. Evaluation then identifies the two bases. -/
private lemma polynomialBasis {A : Type} [Ring A] [Algebra R A]
    (x : Fin r → A) (h : ∀ i j, Commute (x i) (x j))
    (b : Module.Basis (Fin r →₀ ℕ) R A)
    (hb : ∀ a, b a = (List.ofFn fun i => x i ^ a i).prod) :
    ∃ e : MvPolynomial (Fin r) R ≃ₐ[R] A, ∀ i, e (X i) = x i := by
  have comm (u v : A) : Commute u v := by
    rw [← b.linearCombination_repr u, ← b.linearCombination_repr v,
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    apply Commute.sum_left
    intro a _
    apply Commute.sum_right
    intro c _
    apply Commute.smul_left
    apply Commute.smul_right
    rw [hb,hb]
    apply Commute.list_prod_left
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    apply Commute.list_prod_right
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact ((h i j).pow_left _).pow_right _
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := fun a c => (comm a c).eq }
  let m := basisMonomials (Fin r) R
  let l := m.equiv b (Equiv.refl _)
  have eq : (aeval (R := R) x).toLinearMap = l.toLinearMap := by
    apply m.ext
    intro a
    change aeval x (m a) = l (m a)
    rw [show l (m a) = b a from m.equiv_apply a b (Equiv.refl _), hb, Fin.prod_ofFn]
    change aeval x (monomial a (1 : R)) = _
    rw [aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have bij : Function.Bijective (aeval (R := R) x) := by
    change Function.Bijective (aeval (R := R) x).toLinearMap
    rw [eq]
    exact l.bijective
  exact ⟨AlgEquiv.ofBijective _ bij,fun i => aeval_X _ _⟩

private def exponentEquiv (r d : ℕ) :
    (Fin r →₀ ℕ) ≃ Σ k, Exponents r d k (fun _ => True) :=
  Finsupp.equivFunOnFinite.trans {
    toFun := fun a => ⟨∑ i, d * a i,a,fun _ => True.intro,rfl⟩
    invFun := fun a => a.2.val
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨k,a,h,rfl⟩; rfl }

/-- Assemble the bases in each degree into a polynomial presentation
of the direct sum of the cohomology groups. -/
lemma productPolynomial {Y : TopCat.{0}} (μ : NaturalCohomologyRing.{0,0} R)
    (w : H R Y d) (h : Presentation μ w r (fun _ => True)) :
    letI := (μ.ring (power Y r)).gradedRing
    letI := (μ.ring (power Y r)).algebra
    ∃ e : MvPolynomial (Fin r) R ≃ₐ[R] HStar R (power Y r),
      ∀ i, e (X i) = DirectSum.of _ d (hPullback R (ProjectiveProducts.proj Y i) d w) := by
  let _ := (μ.ring (power Y r)).gradedRing
  let _ := (μ.ring (power Y r)).algebra
  obtain ⟨comm,_,basis⟩ := h
  choose b hb using basis
  apply polynomialBasis _ comm ((DFinsupp.basis b).reindex (exponentEquiv r d).symm)
  intro a
  refine ((DFinsupp.basis b).reindex_apply (exponentEquiv r d).symm a).trans ?_
  let k := ∑ i, d * a i
  let j : Exponents r d k (fun _ => True) := ⟨a,fun _ => True.intro,rfl⟩
  change DFinsupp.basis b ⟨k,j⟩ = _
  exact (ProjectiveProducts.basisSingle b k j).trans (hb k j)

/-- Restrict the codomain to the symmetric polynomials. The composite
with evaluation on the proposed generators is the fundamental isomorphism
for elementary symmetric polynomials over the given coefficient ring. -/
lemma invariantPresentation {A : Type} [Ring A] [Algebra R A]
    (f : A →ₐ[R] MvPolynomial (Fin r) R) (inj : Function.Injective f)
    (sym : ∀ a, IsSymmetric (f a))
    (c : Fin r → A) (hc : ∀ i, f (c i) = esymm (Fin r) R (i.val+1)) :
    ∃ e : MvPolynomial (Fin r) R ≃ₐ[R] A, ∀ i, e (X i) = c i := by
  let _ : CommRing A := { (inferInstance : Ring A) with
    mul_comm := fun a b => inj (by rw [map_mul,map_mul,mul_comm]) }
  let g := f.codRestrict (symmetricSubalgebra _ _) fun a =>
    (mem_symmetricSubalgebra _).mpr (sym a)
  let t := esymmAlgEquiv (Fin r) R (Fintype.card_fin r)
  have eq : g.comp (aeval c) = t.toAlgHom := by
    ext i : 2
    rw [AlgHom.comp_apply,aeval_X]
    exact (hc i).trans (by simp [t,esymmAlgHom])
  have bij : Function.Bijective (aeval (R := R) c) := by
    constructor
    · intro x y h
      apply t.injective
      change t.toAlgHom x = t.toAlgHom y
      rw [← eq,AlgHom.comp_apply,AlgHom.comp_apply,h]
    · intro a
      obtain ⟨p,hp⟩ := t.surjective (g a)
      change t.toAlgHom p = _ at hp
      rw [← eq] at hp
      exact ⟨p,inj (congrArg Subtype.val hp)⟩
  exact ⟨AlgEquiv.ofBijective _ bij,fun i => aeval_X _ _⟩

/-- The zero plane is the only plane of rank zero. Identify this point
with the empty product of projective spaces. -/
lemma zeroPolynomial (μ : NaturalCohomologyRing.{0,0} R)
    (w : H R (infinite K) d) (h : Products μ w) :
    letI := (μ.ring (TopCat.of (B K 0))).gradedRing
    letI := (μ.ring (TopCat.of (B K 0))).algebra
    Nonempty (MvPolynomial (Fin 0) R ≃ₐ[R] HStar R (TopCat.of (B K 0))) := by
  let _ := (μ.ring (TopCat.of (B K 0))).gradedRing
  let _ := (μ.ring (TopCat.of (B K 0))).algebra
  let _ := (μ.ring (power (infinite K) 0)).gradedRing
  let _ := (μ.ring (power (infinite K) 0)).algebra
  let p : E K 0 := ⟨0,Function.injective_of_subsingleton _,0,le_top,fun _ _ _ => rfl,
    fun _ _ => by simp [Frames.pairing]⟩
  have uniq (a : B K 0) : Grass.spanMap p = a := by
    obtain ⟨s,⟨q,rfl⟩⟩ := a
    have e : p.eval = q.eval := by
      apply LinearMap.ext; intro v
      rw [Subsingleton.elim v 0,map_zero,map_zero]
    simp [Grass.spanMap,e]
  let f : TopCat.of (B K 0) ⟶ power (infinite K) 0 :=
    TopCat.ofHom (ContinuousMap.const _ (fun i => Fin.elim0 i))
  let g : power (infinite K) 0 ⟶ TopCat.of (B K 0) :=
    TopCat.ofHom (ContinuousMap.const _ (Grass.spanMap p))
  have gf : g ≫ f = 𝟙 _ := by ext x : 1; exact Subsingleton.elim _ _
  have fg : f ≫ g = 𝟙 _ := by ext x; exact uniq x
  have bij : Function.Bijective (μ.pullback f) :=
    Function.bijective_iff_has_inverse.mpr ⟨μ.pullback g,
      fun a => by rw [pullComp,gf,pullId], fun a => by rw [pullComp,fg,pullId]⟩
  obtain ⟨e,_⟩ := productPolynomial μ w (h 0).1
  exact ⟨e.trans (AlgEquiv.ofBijective _ bij)⟩

open private relation_coefficient from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14

/-- Read the coefficient at exponent `i` after mapping the line classes
to independent variables. The coefficient has class index `r - i`. -/
lemma splitCoefficient {A : Type} [Ring A] (a l : Fin r → A)
    (h : ProjectiveFormula.relation r a =
      ((List.finRange r).map fun j => Polynomial.X + Polynomial.C (l j)).prod)
    (f : A →+* MvPolynomial (Fin r) R) (hl : ∀ j, f (l j) = X j)
    (i : Fin r) : f (a i) = esymm (Fin r) R (r-i.val) := by
  rw [← relation_coefficient a i,h,← Polynomial.coeff_map,Polynomial.map_list_prod]
  simp only [List.finRange,List.map_ofFn,Function.comp_def,Polynomial.map_add,
    Polynomial.map_X,Polynomial.map_C,hl,Fin.prod_ofFn]
  simpa using prod_X_add_C_coeff R (Fin r) i.val (by simp)

section Restrict
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (μ : NaturalCohomologyRing.{0,0} R)
    (p : C(Y,Z))
local notation "A" => HStar R (TopCat.of Y)
local notation "D" => HStar R (TopCat.of Z)

/-- Pullbacks from the base are fixed by the maps over it that permute
the polynomial generators. -/
lemma invariantRestriction :
    letI := (μ.ring (TopCat.of Y)).gradedRing
    letI := (μ.ring (TopCat.of Y)).algebra
    ∀ (e : MvPolynomial (Fin r) R ≃ₐ[R] A)
      (_h : ∀ σ : Equiv.Perm (Fin r), ∃ a : C(Y,Y), p.comp a = p ∧
        ∀ i, μ.pullback (TopCat.ofHom a) (e (X i)) = e (X (σ i)))
      (z : D), IsSymmetric (e.symm (μ.pullback (TopCat.ofHom p) z)) := by
  let _ := (μ.ring (TopCat.of Y)).gradedRing
  let _ := (μ.ring (TopCat.of Y)).algebra
  intro e h z σ
  obtain ⟨a,ha,hx⟩ := h σ
  have he : e.toAlgHom.comp (rename σ) =
      (μ.pullback (TopCat.ofHom a)).comp e.toAlgHom := by
    ext i
    simp only [AlgHom.comp_apply,rename_X,AlgEquiv.coe_toAlgHom,hx]
  apply e.injective
  change (e.toAlgHom.comp (rename σ)) _ = _
  rw [he,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,e.apply_symm_apply,pullComp]
  rw [show TopCat.ofHom a ≫ TopCat.ofHom p = TopCat.ofHom p from
    congrArg TopCat.ofHom ha]

open ProjectiveFormula (liftCoeff)

/-- Naturality and the split relation identify each restricted class
with the elementary symmetric polynomial of its class index. -/
lemma restrictedClasses (std : DiskSpec.E d → K) (V : VBundle K Z)
    (hv : Laws μ std V) (hp : Laws μ std (V.pullback p))
    (L : Fin V.rank → VBundle K Y)
    (split : SplitFormula (V.pullback p) L μ std) :
    letI := (μ.ring (TopCat.of Y)).gradedRing
    letI := (μ.ring (TopCat.of Y)).algebra
    ∀ (f : A →ₐ[R] MvPolynomial (Fin V.rank) R)
      (_hl : ∀ i, f (DirectSum.of _ (d*1) (classes μ std (L i) 1)) = X i)
      (i : Fin V.rank),
      f (μ.pullback (TopCat.ofHom p)
        (DirectSum.of _ _ (classes μ std V (i.val+1)))) =
          esymm (Fin V.rank) R (i.val+1) := by
  let _ := (μ.ring (TopCat.of Y)).gradedRing
  let _ := (μ.ring (TopCat.of Y)).algebra
  intro f hl i
  let j : Fin V.rank := ⟨V.rank-(i.val+1),by omega⟩
  have hj : V.rank - j.val = i.val+1 := by dsimp [j]; omega
  have e := splitCoefficient (r := V.rank) _ (fun k =>
    DirectSum.of _ _ (classes μ std (L k) 1)) split f.toRingHom hl j
  rw [hj] at e
  rw [μ.pullback_homogeneous,← hv.2.2.2.2.2 p]
  have eq (n : ℕ) (hn : V.rank-j.val = n) :
      DirectSum.of (H R (TopCat.of Y)) _ (classes μ std (V.pullback p) n) =
        liftCoeff (V.pullback p) (coeff μ std (V.pullback p)) j := by
    subst n
    exact congrArg (DirectSum.of _ _) (hp.2.2.1 j)
  rw [eq _ hj]
  exact e
end Restrict

/-- Descent of a polynomial presentation through an injective pullback.
The comparison map records the ordered lines on the splitting space. -/
lemma descent {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {k : ℕ}
    (μ : NaturalCohomologyRing.{0,0} R) (std : DiskSpec.E d → K)
    (V : VBundle K Z) (p : C(Y,Z)) (inj : Function.Injective (μ.pullback (TopCat.ofHom p)))
    (w : H R (infinite K) k) (hw : Products μ w)
    (f : C(Y,Base K r)) (bij : Function.Bijective (μ.pullback (TopCat.ofHom f)))
    (perm : ∀ σ : Equiv.Perm (Fin r), ∃ a : C(Y,Y), p.comp a = p ∧
      ∀ y i, f (a y) i = f y (σ i))
    (hv : Laws μ std V) (hp : Laws μ std (V.pullback p))
    (L : Fin V.rank → VBundle K Y) (split : SplitFormula (V.pullback p) L μ std)
    (hr : V.rank = r)
    (hl : ∀ i : Fin V.rank, DirectSum.of _ (d*1) (classes μ std (L i) 1) =
      μ.pullback (TopCat.ofHom f) (DirectSum.of _ k
        (hPullback R (ProjectiveProducts.proj (infinite K) (Fin.cast hr i)) k w))) :
    letI := (μ.ring (TopCat.of Z)).gradedRing
    letI := (μ.ring (TopCat.of Z)).algebra
    ∃ e : MvPolynomial (Fin r) R ≃ₐ[R] HStar R (TopCat.of Z),
      ∀ i : Fin r, e (X i) = DirectSum.of _ _ (classes μ std V (i.val+1)) := by
  subst r
  let _ := (μ.ring (TopCat.of Z)).gradedRing
  let _ := (μ.ring (TopCat.of Z)).algebra
  let _ := (μ.ring (TopCat.of Y)).gradedRing
  let _ := (μ.ring (TopCat.of Y)).algebra
  let _ := (μ.ring (power (infinite K) V.rank)).gradedRing
  let _ := (μ.ring (power (infinite K) V.rank)).algebra
  obtain ⟨u,hu⟩ := productPolynomial μ w (hw V.rank).1
  let e := u.trans (AlgEquiv.ofBijective _ bij)
  have hx (i) : e (X i) = μ.pullback (TopCat.ofHom f)
      (μ.pullback (ProjectiveProducts.proj (infinite K) i) (DirectSum.of _ k w)) := by
    rw [μ.pullback_homogeneous,← hu]
    rfl
  have act (σ : Equiv.Perm (Fin V.rank)) : ∃ a : C(Y,Y), p.comp a = p ∧
      ∀ i, μ.pullback (TopCat.ofHom a) (e (X i)) = e (X (σ i)) := by
    obtain ⟨a,pa,fa⟩ := perm σ
    refine ⟨a,pa,fun i => ?_⟩
    rw [hx,hx,pullComp,pullComp,pullComp]
    have he : (TopCat.ofHom a ≫ TopCat.ofHom f) ≫ ProjectiveProducts.proj (infinite K) i =
        TopCat.ofHom f ≫ ProjectiveProducts.proj (infinite K) (σ i) := by
      ext y : 1
      exact fa y i
    rw [he]
  apply invariantPresentation (e.symm.toAlgHom.comp (μ.pullback (TopCat.ofHom p)))
    (e.symm.injective.comp inj) (invariantRestriction μ p e act)
  apply restrictedClasses μ p std V hv hp L split e.symm.toAlgHom
  intro i
  change e.symm _ = _
  apply e.injective
  rw [e.apply_symm_apply,hl,hx,μ.pullback_homogeneous (ProjectiveProducts.proj (infinite K) i)]
  rfl

private def coordinate {Y : Type} [TopologicalSpace Y] (f : C(Y,Base K r)) (i : Fin r) :
    C(Y, LineSpaces.Infinite K) :=
  ⟨fun y => f y i, (continuous_apply i).comp f.continuous⟩

/-- Naturality along the classifying map of the individual summand.
This uses the first class of the very line giving the product basis. -/
private lemma linePullback {Y : Type} [TopologicalSpace Y]
    (μ : NaturalCohomologyRing.{0,0} R) (std : DiskSpec.E d → K)
    (W : VBundle K (LineSpaces.Infinite K)) (hW : Laws μ std W)
    (f : C(Y,Base K r)) (i : Fin r) :
    DirectSum.of _ (d*1) (classes μ std (W.pullback (coordinate f i)) 1) =
      μ.pullback (TopCat.ofHom f) (DirectSum.of _ (d*1)
        (hPullback R (ProjectiveProducts.proj (infinite K) i) (d*1) (classes μ std W 1))) := by
  rw [← μ.pullback_homogeneous (ProjectiveProducts.proj (infinite K) i), pullComp,
    μ.pullback_homogeneous]
  exact congrArg (DirectSum.of _ _) (hW.2.2.2.2.2 (coordinate f i) 1)

/-- Use the same ordered flag and column map both for the permutation action
and for the splitting of the universal bundle into classified lines. -/
private lemma ringsOfLines (std : DiskSpec.E d → K)
    (coordinates : TorusLines.lineCoordinatesType)
    (single : FlagSplitting.Single.{0,0} K R)
    (cl : ∀ (μ : NaturalCohomologyRing.{0,0} R) {Y : Type} [TopologicalSpace Y]
      (V : VBundle K Y), Laws μ std V)
    (split : ∀ (μ : NaturalCohomologyRing.{0,0} R) {Y : Type} [TopologicalSpace Y]
      (V : VBundle K Y) (M : Fin V.rank → VBundle K Y),
      LineSplitting V M → SplitFormula V M μ std)
    (powers : ∀ μ : NaturalCohomologyRing.{0,0} R,
      ∃ W : VBundle K (LineSpaces.Infinite K), LineClass.Taut W ∧ W.rank = 1 ∧
        Products μ (classes μ std W 1)) : Rings K R d std := by
  intro μ r
  obtain ⟨W,hW,h₁,hw⟩ := powers μ
  by_cases h₀ : r = 0
  · subst r
    obtain ⟨e⟩ := zeroPolynomial μ (classes μ std W 1) hw
    exact ⟨e,fun h => by omega⟩
  have hr : 1 ≤ r := by omega
  obtain ⟨P,Q,U,V,m,L,D,f,a,hP,hQ,hU,hG,hD,hF,hc,_,bij⟩ := TorusLines.flag K r hr
  obtain ⟨p,hp,inj,_⟩ := single _ V m
  have perm := TorusLines.permutations K r hr P Q U V m L D f a hP hQ hU hG hD hF hc p hp
  obtain ⟨lines⟩ := coordinates K r hr P Q U V m L D f a hP hQ hU hG hD hF hc p hp W hW h₁
  let M := fun i : Fin V.rank => W.pullback (coordinate f (Fin.cast L.rank i))
  have hs := split μ (V.pullback p) M lines
  obtain ⟨e,he⟩ := descent μ std V p (Characteristic.pull_injective μ p inj)
    (classes μ std W 1) hw f (bij R μ) perm (cl μ V) (cl μ _) M hs L.rank
    (fun i => linePullback μ std W (cl μ W) f (Fin.cast L.rank i))
  exact ⟨e,fun _ => ⟨U,V,m,hU,⟨L⟩,he⟩⟩

/-- The real presentation sends the variable with index `i` to `w_{i+1}`. -/
theorem real_conditional (coordinates : TorusLines.lineCoordinatesType)
    (powers : UniversalLinePowers.realType) : UniversalRings.realType :=
  ringsOfLines (K := ℝ) (R := ZMod 2) (d := 1) (fun z => z 0)
    coordinates FlagSplitting.real.1
    Characteristic.real Characteristic.splitReal powers

/-- The integral complex presentation uses `c_{i+1}` in degree `2(i+1)`. -/
theorem complex_conditional (coordinates : TorusLines.lineCoordinatesType)
    (powers : UniversalLinePowers.complexType) : UniversalRings.complexType :=
  ringsOfLines (K := ℂ) (R := ℤ) (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1)
    coordinates (FlagSplitting.complex ℤ).1
    Characteristic.complex Characteristic.splitComplex powers

end JointTopology.Bundles.UniversalRings

theorem _root_.«JointTopology».«Bundles».«UniversalRings».«real» : _root_.«JointTopology».«Bundles».«UniversalRings».«realType» :=
  @_root_.«JointTopology».«Bundles».«UniversalRings».«real_conditional» (@_root_.«JointTopology».«Bundles».«TorusLines».«lineCoordinates») (@_root_.«JointTopology».«Bundles».«UniversalLinePowers».«real»)

theorem _root_.«JointTopology».«Bundles».«UniversalRings».«complex» : _root_.«JointTopology».«Bundles».«UniversalRings».«complexType» :=
  @_root_.«JointTopology».«Bundles».«UniversalRings».«complex_conditional» (@_root_.«JointTopology».«Bundles».«TorusLines».«lineCoordinates») (@_root_.«JointTopology».«Bundles».«UniversalLinePowers».«complex»)
