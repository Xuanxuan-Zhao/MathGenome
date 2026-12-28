import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernBlockConnection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernFlagLines
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernLine
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFiniteSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFiniteSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_11
import Mathlib.Algebra.Module.Projective
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamCoverExactSequence
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernForm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernPoly
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDeRham

noncomputable section
namespace JointTopology.Bundles.ChernForm
open SmoothManifolds SmoothManifolds.TangentData Frames FrameEquivalence SmoothFrames InvariantData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge
open P202Specs.CupProduct P202Specs.CohomologyPairs
open Geo0702.Cohomology.Spec
open scoped Matrix
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {r : ℕ} {C : Model r} {v : PrincipalLieAlgebra C.L}

private def RD (v : PrincipalLieAlgebra C.L) (f : U r → ℝ) (a : ℝ) : Prop :=
  ∃ h : TangentData.SmoothGerm C.L 1, h.val = Filter.Germ.ofFun f ∧ v.val h = a

private lemma RD.unique {f : U r → ℝ} {a b} (h : RD v f a) (k : RD v f b) : a = b := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact congrArg v.val (Subtype.ext (hp.trans hq.symm))

private lemma RD.const (v : PrincipalLieAlgebra C.L) (c : ℝ) : RD v (fun _ => c) 0 := by
  have e := v.property 1 1
  simp at e
  refine ⟨c • (1 : TangentData.SmoothGerm C.L 1), ?_, by rw [map_smul, e, smul_zero]⟩
  change Filter.Germ.ofFun (fun _ : U r => c • (1 : ℝ)) = _
  simp

private lemma RD.add {f g : U r → ℝ} {a b} (h : RD v f a) (k : RD v g b) :
    RD v (fun x => f x + g x) (a+b) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨p+q, by change p.val + q.val = _; rw [hp,hq]; rfl, map_add _ _ _⟩

private lemma RD.neg {f : U r → ℝ} {a} (h : RD v f a) :
    RD v (fun x => -f x) (-a) := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨-p, by change -p.val = _; rw [hp]; rfl, map_neg _ _⟩

private lemma RD.mul {f g : U r → ℝ} {a b} (h : RD v f a) (k : RD v g b) :
    RD v (fun x => f x * g x) (f 1*b+g 1*a) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  refine ⟨p*q, by change p.val * q.val = _; rw [hp,hq]; rfl, ?_⟩
  rw [v.property p q]
  change p.val.value * _ + q.val.value * _ = _
  rw [hp,hq]
  rfl

private def CD (v : PrincipalLieAlgebra C.L) (f : U r → ℂ) (a : ℂ) : Prop :=
  RD v (fun x => (f x).re) a.re ∧ RD v (fun x => (f x).im) a.im

private lemma CD.unique {f : U r → ℂ} {a b} (h : CD v f a) (k : CD v f b) :
    a = b := Complex.ext (h.1.unique k.1) (h.2.unique k.2)

private lemma CD.const (v : PrincipalLieAlgebra C.L) (c : ℂ) : CD v (fun _ => c) 0 :=
  ⟨RD.const v _,RD.const v _⟩

private lemma CD.add {f g : U r → ℂ} {a b} (h : CD v f a) (k : CD v g b) :
    CD v (fun x => f x + g x) (a+b) := ⟨h.1.add k.1,h.2.add k.2⟩

private lemma CD.star {f : U r → ℂ} {a} (h : CD v f a) :
    CD v (fun x => star (f x)) (star a) := ⟨h.1,h.2.neg⟩

private lemma CD.mul {f g : U r → ℂ} {a b} (h : CD v f a) (k : CD v g b) :
    CD v (fun x => f x * g x) (a*g 1+f 1*b) := by
  constructor
  · simp only [Complex.mul_re,Complex.add_re,sub_eq_add_neg]
    convert (h.1.mul k.1).add (h.2.mul k.2).neg using 1
    ring
  · simp only [Complex.mul_im,Complex.add_im]
    convert (h.1.mul k.2).add (h.2.mul k.1) using 1
    ring

private lemma CD.sum {ι : Type} [Fintype ι] {f : ι → U r → ℂ} {a : ι → ℂ}
    (h : ∀ i, CD v (f i) (a i)) : CD v (fun x => ∑ i, f i x) (∑ i, a i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using CD.const v 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

private lemma germEntry (C : Model r) (i j : Fin r) (l : ℂ →L[ℝ] ℝ) :
    ∃ a : TangentData.SmoothGerm C.L 1, a.val = Filter.Germ.ofFun (fun g => l (entry i j g)) := by
  have hs := ((C.test C.L id).mp
    (manifoldContDiff_id _ _ C.L.smoothStructure.property.1) (Pi.single j 1) 1 (Set.mem_univ _))
  let t : Std ℂ r →L[ℝ] ℝ := l.comp (ContinuousLinearMap.proj i)
  refine ⟨⟨_, Algebra.subset_adjoin (s := {g | ∃ f : U r → ℝ,
    PartitionData.ScalarContDiffAt (⊤ : ℕ∞) C.L.smoothStructure.val f 1 ∧
    g = Filter.Germ.ofFun f}) ⟨fun g => l (entry i j g),?_,rfl⟩⟩,rfl⟩
  refine ⟨continuousAt_pi.mpr (fun _ => t.continuous.continuousAt.comp hs.1),?_⟩
  intro e he hx
  obtain ⟨W,hw,hx',F,hF,h⟩ := hs.2 e he hx
  refine ⟨W,hw,hx',fun y _ => t (F y),contDiffOn_pi.mpr (fun _ =>
    t.contDiff.comp_contDiffOn hF),?_⟩
  filter_upwards [h] with y hy
  funext _
  exact congrArg t hy

private def assemble {E : Type} [AddCommMonoid E] [Module ℝ E]
    (a b : Fin r → Fin r → E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] Chern.Mat r where
  toFun x i j := (a i j x : ℂ) + Complex.I * (b i j x : ℂ)
  map_add' x y := by
    ext i j : 2
    simp only [Matrix.add_apply,map_add,Complex.ofReal_add,mul_add]
    ring
  map_smul' c x := by
    ext i j : 2
    simp only [Matrix.smul_apply,map_smul,smul_eq_mul,Complex.real_smul,
      Complex.ofReal_mul,RingHom.id_apply]
    ring

private def evGerm (C : Model r) (a : TangentData.SmoothGerm C.L 1) :
    PrincipalLieAlgebra C.L →ₗ[ℝ] ℝ where
  toFun x := x.val a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem standard_exists (C : Model r) : ∃ ρ, Standard C ρ := by
  choose a ha using fun i j => germEntry C i j Complex.reCLM
  choose b hb using fun i j => germEntry C i j Complex.imCLM
  let ρ := assemble (E := PrincipalLieAlgebra C.L) (r := r) (fun i j => evGerm C (a i j)) (fun i j => evGerm C (b i j))
  exact ⟨ρ,fun i j => ⟨a i j,b i j,ha i j,hb i j,fun _ => rfl⟩⟩

variable {ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat r}

private lemma Standard.deriv (h : Standard C ρ) (v : PrincipalLieAlgebra C.L) (i j : Fin r) :
    CD v (entry i j) (ρ v i j) := by
  obtain ⟨a,b,ha,hb,e⟩ := h i j
  rw [e]
  exact ⟨⟨a,ha,by simp⟩,⟨b,hb,by simp⟩⟩

theorem Standard.unique {σ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat r}
    (h : Standard C ρ) (g : Standard C σ) : ρ = σ := by
  apply LinearMap.ext
  intro x
  exact Matrix.ext fun i j => (h.deriv x i j).unique (g.deriv x i j)

private def matRep (r : ℕ) : U r →* Chern.Mat r where
  toFun g := LinearMap.toMatrix' g.val.toLinearMap
  map_one' := LinearMap.toMatrix'_one
  map_mul' _ _ := LinearMap.toMatrix'_comp _ _

private lemma matRep_entry (g : U r) (i j : Fin r) :
    matRep r g i j = entry i j g := rfl

theorem Standard.skew (h : Standard C ρ) (v : PrincipalLieAlgebra C.L) :
    (ρ v)ᴴ = -ρ v := by
  apply eq_neg_of_add_eq_zero_left
  have e : (ρ v)ᴴ * matRep r 1 + (matRep r 1)ᴴ * ρ v = 0 := by
    ext i j : 2
    have d := CD.sum fun l => ((h.deriv v l i).star.mul (h.deriv v l j))
    have u : (fun x => ∑ l, star (entry l i x) * entry l j x) =
        fun _ => pairing (Pi.single i (1 : ℂ)) (Pi.single j 1) :=
      funext fun x => x.property (Pi.single i 1) (Pi.single j 1)
    rw [u] at d
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      matRep_entry,← Finset.sum_add_distrib]
    exact d.unique (CD.const v _)
  simpa using e

private lemma RD.ad (g : U r) {f : U r → ℝ} {a b}
    (h : RD (Ad C.L C.H g v) f a) (k : RD v (fun x => f (g*x*g⁻¹)) b) : a = b := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  let t := fun x : U r => g*x*g⁻¹
  have aux (y : U r) (e : y = 1) (L : PrincipalLieAlgebra C.L →ₗ[ℝ] TangentData.TangentSpace C.L y)
      (hl : ∀ (z : TangentData.SmoothGerm C.L y), z.val = Filter.Germ.ofFun f → (L v).val z = v.val q) :
      ((Eq.rec (motive := fun y _ => PrincipalLieAlgebra C.L →ₗ[ℝ] TangentData.TangentSpace C.L y)
        L e) v).val p = v.val q := by
    subst y
    exact hl p hp
  unfold Ad
  apply aux
  intro z hz
  exact (differential_exists C.L C.L t (conjugation_smooth C.L C.H g) 1).exists.choose_spec
    v z q f hz.symm hq.symm

private lemma CD.ad (g : U r) {f : U r → ℂ} {a b}
    (h : CD (Ad C.L C.H g v) f a) (k : CD v (fun x => f (g*x*g⁻¹)) b) : a = b :=
  Complex.ext (RD.ad g h.1 k.1) (RD.ad g h.2 k.2)

private lemma matrixProd {A B : U r → Chern.Mat r} {a b : Chern.Mat r}
    (h : ∀ i j, CD v (fun x => A x i j) (a i j))
    (k : ∀ i j, CD v (fun x => B x i j) (b i j)) (i j : Fin r) :
    CD v (fun x => (A x * B x) i j) ((a * B 1 + A 1 * b) i j) := by
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact CD.sum fun l => (h i l).mul (k l j)

theorem Standard.conjugate (h : Standard C ρ) (g : U r) (v : PrincipalLieAlgebra C.L) :
    ∃ T : (Chern.Mat r)ˣ, ρ (Ad C.L C.H g v) = T.val * ρ v * T.inv := by
  refine ⟨⟨matRep r g,matRep r g⁻¹,by rw [← map_mul]; simp,by rw [← map_mul]; simp⟩,?_⟩
  ext i j : 2
  apply CD.ad g (h.deriv _ i j)
  have c (z : U r) (i j : Fin r) :
      CD v (fun _ => matRep r z i j) ((0 : Chern.Mat r) i j) := CD.const v _
  have e := matrixProd (A := fun x => matRep r g * matRep r x)
    (B := fun _ => matRep r g⁻¹)
    (matrixProd (A := fun _ => matRep r g) (B := matRep r) (c g) (h.deriv v))
    (c g⁻¹) i j
  change CD v (fun x => matRep r (g*x*g⁻¹) i j) ((matRep r g * ρ v * matRep r g⁻¹) i j)
  simpa only [map_mul,zero_mul,mul_zero,zero_add,add_zero] using e

/-- The determinant on a diagonal curvature matrix, valid also in a
commutative algebra of formal even generators and for the empty family. -/
theorem total_diagonal {R : Type} [CommRing R] [Algebra ℂ R] (a : Fin r → R) :
    Chern.total (Matrix.diagonal a) =
      ∏ i, (1 + Polynomial.X * Polynomial.C (Chern.factor • a i)) := by
  unfold Chern.total
  rw [← Matrix.det_diagonal]
  congr 1
  ext i j : 2
  by_cases h : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

theorem normalized_exists (C : Model r) (k : ℕ) : ∃ Q, Normalized C k Q := by
  obtain ⟨ρ,h⟩ := standard_exists C
  obtain ⟨Q,hQ,_⟩ := Chern.invariant C.H ρ h.skew h.conjugate k
  exact ⟨Q,ρ,h,hQ⟩

variable {k n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold n .euclidean X} {V : VBundle ℂ X}
    {B : Principal C S P}

theorem Normalized.unique {Q R : homogeneous C.H k} (h : Normalized C k Q)
    (g : Normalized C k R) : Q = R := by
  obtain ⟨ρ,hρ,hQ⟩ := h
  obtain ⟨σ,hσ,hR⟩ := g
  cases hρ.unique hσ
  exact Subtype.ext (funext fun v => Complex.ofReal_injective ((hQ v).trans (hR v).symm))


/-- The formal identity follows for every normalized polynomial by uniqueness.
It survives substitution in any commutative complex algebra. -/
theorem Normalized.substitution {Q : homogeneous C.H k} (h : Normalized C k Q)
    (hs : Standard C ρ) {R : Type} [CommRing R] [Algebra ℂ R]
    (φ : MvPolynomial (Fin C.dim) ℂ →ₐ[ℂ] R) :
    φ (MvPolynomial.map Complex.ofRealHom (Chern.coordinates Q)) =
      (Chern.total ((Chern.genericMatrix ρ).map φ)).coeff k := by
  obtain ⟨P,hP,e⟩ := Chern.invariant C.H ρ hs.skew hs.conjugate k
  rw [h.unique (R := P) ⟨ρ,hs,hP⟩,e]
  simp only [Chern.total,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  change φ.toRingHom _ = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext a b
  change φ (Chern.factor • Chern.genericMatrix ρ a.val b.val) =
    Chern.factor • φ (Chern.genericMatrix ρ a.val b.val)
  exact map_smul φ _ _

theorem Normalized.diagonal {Q : homogeneous C.H k} (h : Normalized C k Q)
    (hs : Standard C ρ) {R : Type} [CommRing R] [Algebra ℂ R]
    (φ : MvPolynomial (Fin C.dim) ℂ →ₐ[ℂ] R) (a : Fin r → R)
    (ha : (Chern.genericMatrix ρ).map φ = Matrix.diagonal a) :
    φ (MvPolynomial.map Complex.ofRealHom (Chern.coordinates Q)) =
      (∏ i, (1 + Polynomial.X * Polynomial.C (Chern.factor • a i))).coeff k := by
  rw [h.substitution hs φ,ha,total_diagonal]

theorem Normalized.above {Q : homogeneous C.H k} (h : Normalized C k Q)
    (hk : r < k) : Q = 0 := by
  obtain ⟨ρ,_,hQ⟩ := h
  apply Subtype.ext
  funext v
  apply Complex.ofReal_injective
  change (Q.val v : ℂ) = ((0 : ℝ) : ℂ)
  rw [hQ,Complex.ofReal_zero]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (Chern.laws (ρ v) (ρ v)).1 (by simpa)

theorem Normalized.zero {Q : homogeneous C.H 0} (h : Normalized C 0 Q) :
    Q = constant C.H 1 := by
  obtain ⟨ρ,_,hQ⟩ := h
  apply Subtype.ext
  funext v
  apply Complex.ofReal_injective
  change (Q.val v : ℂ) = ((1 : ℝ) : ℂ)
  rw [hQ,Complex.ofReal_one]
  exact (Chern.laws (ρ v) (ρ v)).2.2.1

theorem Normalized.line {C : Model 1} {Q : homogeneous C.H 1}
    (h : Normalized C 1 Q) : ChernLine.Normalized C Q := by
  obtain ⟨ρ,hρ,hQ⟩ := h
  obtain ⟨a,b,_,hb,he⟩ := hρ 0 0
  refine ⟨b,?_,?_⟩
  · have e : (Pi.single (0 : Fin 1) 1 : Std ℂ 1) = fun _ => 1 := by
      funext i
      rw [Subsingleton.elim i 0, Pi.single_eq_same]
    rw [hb]
    apply congrArg Filter.Germ.ofFun
    funext g
    unfold entry ChernLine.coord
    rw [e]
  intro v
  have eq := hQ v
  simp only [Chern.total,Matrix.det_fin_one,Matrix.add_apply,Matrix.one_apply_eq,
    Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Polynomial.coeff_add,
    Polynomial.coeff_one,Polynomial.coeff_X_mul,Polynomial.coeff_C_zero] at eq
  have z := congrArg Complex.re eq
  simp [he,Chern.factor,div_eq_mul_inv] at z
  simp only [div_eq_mul_inv]
  exact z.trans (by ring)

abbrev Change := CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom

def Represents (V : VBundle ℂ X) (D : ChernWeil.Assignment B)
    (ω : PrincipalConnection B) (Q : homogeneous C.H k)
    (μ : NaturalCohomologyRing.{0,0} ℤ) (F : Change) : Prop :=
  comparisonValue S (2*k) (deRhamClassValue S (2*k) (D.form k Q ω)) =
    absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X)
      ((2*k : ℕ) : ℤ) (Characteristic.chern μ V k)


open private BDeRham.realRep from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDeRham
open P202Specs.SingularChains
open P202.CupProduct (classMap_surjective cocycleValue_injective)

theorem change_unique (F G : Change) (Z : TopCat.{0}) (q : ℕ) (x : H ℤ Z q) :
    absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F Z q x =
    absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom G Z q x := by
  obtain ⟨a,rfl⟩ := classMap_surjective ℤ Z q x
  obtain ⟨b,hb,eb⟩ := BDeRham.realRep (Int.castRingHom ℝ) F Z q a
  obtain ⟨c,hc,ec⟩ := BDeRham.realRep (Int.castRingHom ℝ) G Z q a
  have e : b = c := by
    apply cocycleValue_injective ℝ Z q
    apply (Finsupp.basisSingleOne : Module.Basis _ ℝ (Chains ℝ Z q)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne,eb,ec]
  exact hb.trans (e.symm ▸ hc.symm)

open CategoryTheory in
theorem change_natural (F : Change) {Y Z : TopCat.{0}} (f : Y ⟶ Z) (q : ℕ)
    (x : H ℤ Z q) :
    hPullback ℝ f q (absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F Z q x) =
    absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F Y q (hPullback ℤ f q x) := by
  let g := (Int.castRingHom ℝ).toAddMonoidHom
  let G : Change := Geo0702.Cohomology.coefficientMaps g
  rw [change_unique F G Z q,change_unique F G Y q]
  exact Geo0702.Cohomology.changeCoefficients_pullback g f q x

/-- Descend a computation with a possibly different connection on the
pullback. The two transport equations are stated before changing coefficients. -/
theorem descend {Y R : Type} [TopologicalSpace Y] [TopologicalSpace R]
    {d : ℕ} {T : Manifold d .euclidean Y} {E : Principal C T R}
    (p : C(Y,X)) (hp : IsSmooth T S p)
    (inj : Function.Injective (hPullback ℝ (TopCat.ofHom p) (2*k)))
    (D : ChernWeil.Assignment B) (D' : ChernWeil.Assignment E)
    (ω : PrincipalConnection B) (η : PrincipalConnection E)
    (Q : homogeneous C.H k) (μ : NaturalCohomologyRing.{0,0} ℤ) (F : Change)
    (hd : deRhamPullbackValue p hp ((2*k : ℕ) : ℤ) (D.hom k Q) = D'.hom k Q)
    (ht : Characteristic.chern μ (V.pullback p) k =
      hPullback ℤ (TopCat.ofHom p) (2*k) (Characteristic.chern μ V k))
    (h : Represents (V.pullback p) D' η Q μ F) : Represents V D ω Q μ F := by
  unfold Represents at h ⊢
  rw [← D.represents]
  rw [← D'.represents,ht] at h
  apply inj
  rw [change_natural]
  have e := BDeRham.comparisonLaws.2.1 p hp (2*k) (D.hom k Q)
  rw [hd] at e
  exact e.symm.trans h
theorem above_rank {m : V.Metric} (J : Link (U r).subtype B.toPrincipalBundle V (some m))
    {Q : homogeneous C.H k} (h : Normalized C k Q) (hk : r < k)
    (ω : PrincipalConnection B) (D : ChernWeil.Assignment B)
    (μ : NaturalCohomologyRing.{0,0} ℤ) (F : Change) : Represents V D ω Q μ F := by
  have hv : V.rank < k := J.rank.trans_lt hk
  have eq : Characteristic.chern μ V k = 0 := by
    simp [Characteristic.chern,Characteristic.classes,Nat.ne_of_gt (Nat.zero_le r |>.trans_lt hk),
      Nat.not_le_of_lt hv]
  unfold Represents
  rw [← D.represents,h.above hk,map_zero,map_zero,eq,map_zero]

theorem degree_zero {Q : homogeneous C.H 0} (h : Normalized C 0 Q)
    (ω : PrincipalConnection B) (D : ChernWeil.Assignment B)
    (μ : NaturalCohomologyRing.{0,0} ℤ) (F : Change) : Represents V D ω Q μ F := by
  let A := P202.DeRhamRing.intrinsicFormsAlgebra S (calculus S)
  obtain ⟨a,ha,ea⟩ := (deRhamAlgebraValue S).property.unit_class
  obtain ⟨b,hb,eb⟩ := A.laws.2.2.2.2.2.1
  have e : a = b := Subtype.ext (Subtype.ext (ha.trans hb.symm))
  have u := P202.DeRhamRing.comparison_unit S (calculus S) A.product A.laws
    (singularRing (TopCat.of X)) (comparisonValue S) (BDeRham.comparisonLaws.1 S)
  unfold Represents
  rw [← D.represents,h.zero,D.unit,ea,e,← eb]
  exact u.trans (BDeRham.realCoefficients.2 (Int.castRingHom ℝ) F (TopCat.of X)
    (μ.ring (TopCat.of X))).1.symm

/-- The only remaining cases after the line and degree calculations. -/
def Higher : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (C : Model r) (k : ℕ), 0 < k → k ≤ r →
  ∀ (Q : homogeneous C.H k), Normalized C k Q →
  ∀ {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold n .euclidean X} {V : VBundle ℂ X}
    (A : Lift S V) (m : V.Metric) (B : Principal C S P)
    (J : Link (U r).subtype B.toPrincipalBundle V (some m)), Evaluates (B := B) A J →
  ∀ (ω : PrincipalConnection B) (D : ChernWeil.Assignment B)
    (μ : NaturalCohomologyRing.{0,0} ℤ) (F : Change), Represents V D ω Q μ F

theorem reduce_to_higher (line : ChernLine.resultType) (higher : Higher) : resultType := by
  intro r C k
  refine ⟨normalized_exists C k,?_⟩
  intro Q h n X P _ _ S V A m B J he ω D μ F
  by_cases h0 : k = 0
  · subst k
    exact degree_zero h ω D μ F
  by_cases hk : r < k
  · exact above_rank J h hk ω D μ F
  by_cases hr : r = 1
  · subst r
    have e : k = 1 := by omega
    subst k
    exact (line C).2 Q h.line A m B J he ω D μ F
  exact higher r (by omega) C k (by omega) (by omega) Q h A m B J he ω D μ F

end JointTopology.Bundles.ChernForm

noncomputable section
namespace JointTopology.Bundles.ChernForm
open SmoothManifolds Frames FrameEquivalence SmoothFrames InvariantData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge
open P202Specs.CupProduct P202Specs.CohomologyPairs
open Geo0702.Cohomology.Spec
open scoped Matrix
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

/-- Ordered elementary sums. This definition also works in the whole
graded cohomology ring, without requiring its odd part to commute. -/
def elementary {A : Type*} [Ring A] {I : Type*} (a : I → A) : List I → ℕ → A
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | i::l, k+1 => elementary a l (k+1) + a i * elementary a l k

section Algebra
variable {A B : Type*} [Ring A] [Ring B] {I : Type*} (a : I → A)

@[simp] theorem elementary_zero (l : List I) : elementary a l 0 = 1 := by
  cases l <;> rfl

theorem elementary_above (l : List I) (k : ℕ) (h : l.length < k) :
    elementary a l k = 0 := by
  induction l generalizing k with
  | nil => cases k <;> simp_all [elementary]
  | cons i l ih =>
    simp only [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k => rw [elementary,ih _ (by omega),ih _ (by omega),mul_zero,add_zero]

theorem elementary_map (f : A →+* B) (l : List I) (k : ℕ) :
    f (elementary a l k) = elementary (fun i => f (a i)) l k := by
  induction l generalizing k with
  | nil => cases k <;> simp [elementary]
  | cons i l ih => cases k <;> simp [elementary,ih]

open Polynomial

theorem elementary_coeff (l : List I) (k : ℕ) :
    ((l.map fun i => 1 + X * C (a i)).prod).coeff k = elementary a l k := by
  induction l generalizing k with
  | nil => cases k <;> simp [elementary,coeff_one]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,add_mul,one_mul,mul_assoc,coeff_add]
    cases k with
    | zero => rw [coeff_X_mul_zero,add_zero,ih,elementary_zero,elementary_zero]
    | succ k => rw [coeff_X_mul,coeff_C_mul,ih,ih,elementary]

private theorem monicProduct_above (l : List I) (k : ℕ) (h : l.length < k) :
    ((l.map fun i => X + C (a i)).prod).coeff k = 0 := by
  induction l generalizing k with
  | nil => cases k <;> simp_all [coeff_one]
  | cons i l ih =>
    simp only [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k =>
      rw [List.map_cons,List.prod_cons,add_mul,coeff_add,coeff_X_mul,coeff_C_mul,
        ih _ (by omega),ih _ (by omega),mul_zero,add_zero]

theorem elementary_reverse (l : List I) (j k : ℕ) (h : j+k = l.length) :
    ((l.map fun i => X + C (a i)).prod).coeff j = elementary a l k := by
  induction l generalizing j k with
  | nil =>
    simp only [List.length_nil] at h
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp
  | cons i l ih =>
    simp only [List.length_cons] at h
    rw [List.map_cons,List.prod_cons,add_mul,coeff_add,coeff_C_mul]
    cases j with
    | zero =>
      cases k with
      | zero => omega
      | succ k =>
        rw [coeff_X_mul_zero,zero_add,ih 0 k (by omega),elementary,
          elementary_above _ l (k+1) (by omega),zero_add]
    | succ j =>
      rw [coeff_X_mul,ih j k (by omega)]
      cases k with
      | zero => rw [monicProduct_above _ _ _ (by omega),mul_zero,add_zero,
          elementary_zero,elementary_zero]
      | succ k => rw [ih (j+1) k (by omega),elementary]

end Algebra

section Topological
open ProjectiveFormula
variable {Y : Type} [TopologicalSpace Y] (W : VBundle ℂ Y)
  (L : Fin W.rank → VBundle ℂ Y) (μ : NaturalCohomologyRing.{0,0} ℤ)

abbrev SplitEquation := Characteristic.SplitFormula W L μ (d := 2)
  (fun z => (z 0 : ℂ) + Complex.I * z 1)

private lemma coeff_at {A : Type*} [Ring A] {r : ℕ} (a : Fin r → A)
    (j : Fin r) : (relation r a).coeff j.val = a j := by
  simp only [relation, Polynomial.coeff_add, Polynomial.coeff_X_pow, j.isLt.ne,
    ↓reduceIte,zero_add,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    exact ite_eq_right (fun e => hi (Fin.ext e.symm))
  · simp

theorem split_coefficient (h : SplitEquation W L μ) (k : ℕ) (hk : 0 < k) (hr : k ≤ W.rank) :
    letI := (μ.ring (TopCat.of Y)).gradedRing
    DirectSum.of (H ℤ (TopCat.of Y)) (2*k) (Characteristic.chern μ W k) =
      elementary (fun i => DirectSum.of (H ℤ (TopCat.of Y)) 2 (Characteristic.chern μ (L i) 1))
        (List.finRange W.rank) k := by
  let := (μ.ring (TopCat.of Y)).gradedRing
  let j : Fin W.rank := ⟨W.rank-k,by omega⟩
  let a := fun i => DirectSum.of (H ℤ (TopCat.of Y)) 2 (Characteristic.chern μ (L i) 1)
  have e := elementary_reverse a (List.finRange W.rank) j.val k
    (by rw [List.length_finRange]; exact Nat.sub_add_cancel hr)
  have eq : relation W.rank (liftCoeff W (Characteristic.coeff μ (d := 2)
      (fun z => (z 0 : ℂ) + Complex.I * z 1) W)) =
      ((List.finRange W.rank).map fun i => Polynomial.X + Polynomial.C (a i)).prod := h
  rw [← eq,coeff_at] at e
  refine Eq.trans ?_ e
  simp only [Characteristic.chern,Characteristic.classes,hk.ne',↓reduceDIte,hr,liftCoeff,j]
  have transport (s t : ℕ) (e : s = t) (x : H ℤ (TopCat.of Y) s) :
      DirectSum.of (H ℤ (TopCat.of Y)) t (e ▸ x) = DirectSum.of _ s x := by
    cases e
    rfl
  exact transport _ _ _ _
end Topological

section Representatives
open Geo0702.Euler.PfaffianLocalAlgebra
open Specs.Geo0702.Euler.Pfaffian
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {μ : NaturalCohomologyRing.{0,0} ℤ} {F : Change} {p q : ℕ}
    {a b : HStar ℤ (TopCat.of X)} {u v : ∀ x, ExteriorAt S x}

/-- Paired homogeneous representatives. The integral component lives in
the entire direct sum, and the form is evaluated in each exterior algebra.
The common degree is retained separately for de Rham comparison. -/
def Paired (S : Manifold n .euclidean X) (_μ : NaturalCohomologyRing.{0,0} ℤ)
    (F : Change) (p : ℕ) (a : HStar ℤ (TopCat.of X)) (u : ∀ x, ExteriorAt S x) : Prop :=
  ∃ (c : H ℤ (TopCat.of X) p) (α : ChernWeil.ClosedForm S p),
    DirectSum.of (H ℤ (TopCat.of X)) p c = a ∧
    (∀ x, evalForm x p α.val = u x) ∧
    comparisonValue S p (deRhamClassValue S p α) =
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X) p c

theorem Paired.zero : Paired S μ F p 0 0 := by
  refine ⟨0,0,map_zero _,?_,by rw [map_zero,map_zero,map_zero]⟩
  intro x
  exact map_zero (evalForm x p)

theorem Paired.one :
    letI := (μ.ring (TopCat.of X)).gradedRing
    Paired S μ F 0 1 1 := by
  let := (μ.ring (TopCat.of X)).gradedRing
  obtain ⟨ε,hε,he⟩ := (deRhamAlgebraValue S).property.unit_class
  refine ⟨GradedMonoid.GOne.one,ε,rfl,?_,?_⟩
  · intro x
    have hu : ε.val = unitFormValue S := Subtype.ext hε
    rw [hu]
    exact eval_unit x
  · let D := P202.DeRhamRing.intrinsicFormsAlgebra S (calculus S)
    obtain ⟨δ,hδ,hd⟩ := D.laws.2.2.2.2.2.1
    have e : ε = δ := Subtype.ext (Subtype.ext (hε.trans hδ.symm))
    change comparisonValue S 0 ((calculus S).classOf 0 ε) = _
    rw [e,← hd]
    exact (P202.DeRhamRing.comparison_unit S (calculus S) D.product D.laws
      (singularRing (TopCat.of X)) (comparisonValue S) (BDeRham.comparisonLaws.1 S)).trans
        (BDeRham.realCoefficients.2 (Int.castRingHom ℝ) F (TopCat.of X)
          (μ.ring (TopCat.of X))).1.symm

theorem Paired.add (ha : Paired S μ F p a u) (hb : Paired S μ F p b v) :
    Paired S μ F p (a+b) (u+v) := by
  obtain ⟨c,α,rfl,hα,hc⟩ := ha
  obtain ⟨d,β,rfl,hβ,hd⟩ := hb
  refine ⟨c+d,α+β,map_add _ _ _,?_,?_⟩
  · intro x
    change evalForm x p (α.val+β.val) = u x + v x
    rw [map_add,hα,hβ]
  · rw [map_add,map_add,hc,hd,map_add]

theorem Paired.mul (ha : Paired S μ F p a u) (hb : Paired S μ F q b v) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    Paired S μ F (p+q) (a*b) (u*v) := by
  let := (μ.ring (TopCat.of X)).gradedRing
  obtain ⟨c,α,rfl,hα,hc⟩ := ha
  obtain ⟨d,β,rfl,hβ,hd⟩ := hb
  obtain ⟨γ,hγ,he⟩ := (deRhamAlgebraValue S).property.wedge_class p q α β
  refine ⟨(μ.ring (TopCat.of X)).product p q c d,γ,?_,?_,?_⟩
  · rw [DirectSum.of_mul_of,(μ.ring _).product_eq]
  · intro x
    have e : γ.val = wedgeValue α.val β.val := Subtype.ext hγ
    rw [e]
    change evalForm x p α.val * evalForm x q β.val = u x * v x
    rw [hα,hβ]
  · have hw := BDeRham.comparisonLaws.2.2.2 S p q (deRhamClassValue S p α)
      (deRhamClassValue S q β)
    have em := congrArg₂ (fun x y => (singularRing (TopCat.of X)).product p q x y) hc hd
    exact (congrArg (comparisonValue S (p+q)) he.symm).trans ((hw.trans em).trans
      ((BDeRham.realCoefficients.2 (Int.castRingHom ℝ) F (TopCat.of X)
        (μ.ring (TopCat.of X))).2 p q c d).symm)

theorem Paired.elementary_sum {I : Type} (l : List I) (k : ℕ)
    (f : I → HStar ℤ (TopCat.of X)) (w : I → ∀ x, ExteriorAt S x)
    (h : ∀ i, Paired S μ F 2 (f i) (w i)) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    Paired S μ F (2*k) (elementary f l k) (elementary w l k) := by
  let := (μ.ring (TopCat.of X)).gradedRing
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => exact Paired.one
    | succ k => exact Paired.zero
  | cons i l ih =>
    cases k with
    | zero => exact Paired.one
    | succ k =>
      rw [elementary,elementary]
      apply (ih (k+1)).add
      rw [show 2*(k+1) = 2+2*k by omega]
      exact (h i).mul (ih k)

theorem Paired.compare (c : H ℤ (TopCat.of X) p) (α : ChernWeil.ClosedForm S p)
    (h : Paired S μ F p (DirectSum.of (H ℤ (TopCat.of X)) p c) (fun x => evalForm x p α.val)) :
    comparisonValue S p (deRhamClassValue S p α) =
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X) p c := by
  obtain ⟨d,β,hd,hβ,he⟩ := h
  have e : d = c := DirectSum.of_injective (β := H ℤ (TopCat.of X)) p hd
  have g : β = α := Subtype.ext (eval_injective hβ)
  rwa [e,g] at he

end Representatives

section Interpolation

/-- A finite family need not be independent. A linear section of its
synthesis map gives coefficients for every vector in that family. -/
private lemma reconstruct {A : Type} [AddCommGroup A] [Module ℝ A] {m : ℕ}
    (z : Fin m → A) :
    ∃ l : Fin m → A →ₗ[ℝ] ℝ, ∀ i, ∑ j, l j (z i) • z j = z i := by
  let f : (Fin m → ℝ) →ₗ[ℝ] A :=
    { toFun x := ∑ j, x j • z j
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [smul_smul,Finset.smul_sum] }
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,hp⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.range f).ker_subtype
  refine ⟨fun j => (LinearMap.proj j).comp (g.comp p), fun i => ?_⟩
  have hz : z i ∈ LinearMap.range f := by
    refine ⟨Pi.single i 1,?_⟩
    change ∑ j, (Pi.single i (1 : ℝ) : Fin m → ℝ) j • z j = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  let x : LinearMap.range f := ⟨z i,hz⟩
  have e : p (z i) = x := DFunLike.congr_fun hp x
  change f (g (p (z i))) = z i
  rw [e]
  exact congrArg Subtype.val (show f.rangeRestrict (g x) = x from DFunLike.congr_fun hg x)

private theorem interpolate {A : Type} [Ring A] [Algebra ℝ A] {m d r : ℕ}
    (z : Fin m → A) (ψ : MvPolynomial (Fin m) ℝ →ₐ[ℝ] A)
    (hz : ∀ i, ψ (MvPolynomial.X i) = z i)
    (s : Fin d → Fin m) (t : Fin r → Fin m)
    (φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] A) (hφ : ∀ i, φ (MvPolynomial.X i) = z (s i))
    (P : MvPolynomial (Fin d) ℝ) (k : ℕ)
    (h : ∀ l : A →ₗ[ℝ] ℝ, MvPolynomial.eval (fun i => l (z (s i))) P =
      elementary (fun i => l (z (t i))) (List.finRange r) k) :
    φ P = elementary (fun i => z (t i)) (List.finRange r) k := by
  obtain ⟨l,hl⟩ := reconstruct z
  let w (i : Fin m) : MvPolynomial (Fin m) ℝ :=
    ∑ j, l j (z i) • MvPolynomial.X j
  have hw (i : Fin m) : ψ (w i) = z i := by
    simp only [w,map_sum,map_smul,hz,hl]
  let θ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ :=
    MvPolynomial.aeval (fun i => w (s i))
  have eq : θ P = elementary (fun i => w (t i)) (List.finRange r) k := by
    apply MvPolynomial.funext
    intro x
    let L : A →ₗ[ℝ] ℝ := ∑ j, x j • l j
    have hx (i : Fin m) : MvPolynomial.eval x (w i) = L (z i) := by
      change MvPolynomial.aeval x (w i) = _
      simp only [w,L,map_sum,map_smul,MvPolynomial.aeval_X,LinearMap.sum_apply,
        LinearMap.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have he : (MvPolynomial.aeval x : MvPolynomial (Fin m) ℝ →ₐ[ℝ] ℝ).comp θ =
        MvPolynomial.aeval (fun i => L (z (s i))) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
      simp only [MvPolynomial.aeval_X]
      exact hx _
    rw [elementary_map]
    simp only [hx]
    exact (DFunLike.congr_fun he P).trans (h L)
  have hcomp : ψ.comp θ = φ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,θ,MvPolynomial.aeval_X,hw,hφ]
  rw [← hcomp,AlgHom.comp_apply,eq]
  exact (elementary_map _ ψ.toRingHom _ _).trans (by simp only [AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,hw])

end Interpolation

section Diagonal
open Geo0702.Euler.PfaffianLocalAlgebra FormData InvariantRules
open private eval_degree_cast from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
open private Chern.evalCoordinates Chern.substitution from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernPoly
variable {r k n : ℕ} {C : Model r} {Q : homogeneous C.H k}
    {ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat r}
    {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}

private theorem diagonal_scalar (h : Normalized C k Q) (hs : Standard C ρ)
    (u : Fin C.dim → ℝ) (b : Fin r → ℝ)
    (he : Chern.factor • ρ (∑ i, u i • lieBasisVector C.L i) =
      Matrix.diagonal (fun j => (b j : ℂ))) :
    MvPolynomial.eval u (Chern.coordinates Q) = elementary b (List.finRange r) k := by
  obtain ⟨σ,hσ,hQ⟩ := h
  cases hs.unique hσ
  apply Complex.ofReal_injective
  rw [Chern.evalCoordinates,hQ]
  change _ = Complex.ofRealHom (elementary b (List.finRange r) k)
  rw [elementary_map,← elementary_coeff,Chern.total,he]
  apply congrArg (fun p : Polynomial ℂ => p.coeff k)
  simp only [List.finRange,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  rw [← Matrix.det_diagonal]
  congr 1
  ext i j : 2
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]

/-- Test the normalized curvature matrix after applying any real linear
functional to the two-forms. This only involves linear relations. -/
def DiagonalAt (ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat r) (x : X)
    (G : LieForm S C.L 2) (α : Fin r → smoothFormValue S 2) : Prop :=
  ∀ l : ExteriorAt S x →ₗ[ℝ] ℝ,
    Chern.factor • ρ (∑ i, l (evalForm x 2 (G i)) • lieBasisVector C.L i) =
    Matrix.diagonal (fun j => (l (evalForm x 2 (α j)) : ℂ))


/-- Curvature written as a sum along the normalized diagonal generators
satisfies the linear test used in the determinant calculation. -/
theorem diagonal_of_expansion (x : X) (v : Fin r → PrincipalLieAlgebra C.L)
    (hv : ∀ j, Chern.factor • ρ (v j) = Matrix.diagonal (Pi.single j 1))
    (α : Fin r → smoothFormValue S 2) :
    DiagonalAt ρ x (FormRules.expand C.L v α) α := by
  intro l
  let b (j : Fin r) := l (evalForm x 2 (α j))
  have e : (∑ i, l (evalForm x 2 (FormRules.expand C.L v α i)) • lieBasisVector C.L i) =
      ∑ j, b j • v j := by
    apply (principalLieCoordinates C.L).injective
    simp only [map_sum,map_smul,lieBasisVector,LinearEquiv.apply_symm_apply]
    funext t
    simp [FormRules.expand,Finset.sum_apply,Pi.single_apply,b]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e,map_sum,Finset.smul_sum]
  simp only [map_smul,smul_comm Chern.factor (b _),hv]
  ext i j : 2
  by_cases hij : i = j
  · subst j
    simp [Matrix.sum_apply,Pi.single_apply,b,Complex.real_smul]
  · simp [Matrix.sum_apply,Matrix.diagonal_apply_ne _ hij]

theorem diagonal_form (h : Normalized C k Q) (hs : Standard C ρ)
    (x : X) (G : LieForm S C.L 2) (α : Fin r → smoothFormValue S 2)
    (hd : DiagonalAt ρ x G α) :
    evalForm x (k*2) (evenEval (S := S) Q G) =
      elementary (fun j => evalForm x 2 (α j)) (List.finRange r) k := by
  let W := Fin.append G α
  let z := fun i => evalForm x 2 (W i)
  obtain ⟨φ,hφ,eφ⟩ := Chern.forms (H := C.H) (S := S) G even_two x
  have comm (i j) : Commute (z i) (z j) := by
    have e := ExteriorAlgebraResults.wedge_comm (TangentData.TangentSpace S x) 2 2
      ((W i).val x) ((W j).val x)
    rw [(even_two.mul_right 2).neg_one_pow,one_smul] at e
    exact e
  obtain ⟨ψ,hψ⟩ := Chern.substitution z comm
  have ea (i : Fin C.dim) : φ (MvPolynomial.X i) = z (Fin.castAdd r i) := by
    simp only [z,W,Fin.append_left]
    exact hφ i
  have e := interpolate z ψ hψ (Fin.castAdd r) (Fin.natAdd C.dim) φ ea
    (Chern.coordinates Q) k (by
      intro l
      simp only [z,W,Fin.append_left,Fin.append_right]
      exact diagonal_scalar h hs _ _ (hd l))
  rw [eφ] at e
  simp only [z,W,Fin.append_right] at e
  exact e

private lemma eval_cast {p q : ℕ} (e : p = q) (x : X) (a : smoothFormValue S p) :
    evalForm x q (FormRules.shift e a) = evalForm x p a := by
  cases e
  rfl

theorem diagonal_characteristic (h : Normalized C k Q) (hs : Standard C ρ)
    (x : X) (A : LieForm S C.L 1) (α : Fin r → smoothFormValue S 2)
    (hd : DiagonalAt ρ x (localCurvature C.H A) α) :
    evalForm x (2*k) (characteristicForm Q A) =
      elementary (fun j => evalForm x 2 (α j)) (List.finRange r) k := by
  have e := diagonal_form h hs x (localCurvature C.H A) α hd
  simp only [evenEval,eval_cast] at e
  unfold characteristicForm
  rw [eval_degree_cast x (show (∑ _ : Fin k, (2 : ℕ)) = 2*k by simp [Nat.mul_comm])]
  exact e

end Diagonal

section Split
open Geo0702.Euler.PfaffianLocalAlgebra FormData ChernWeil
open Specs.Geo0702.Euler.Pfaffian (frameDomainValue)
open private inclusionDifferential_bijective from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamCoverExactSequence
variable {n k : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold n .euclidean X}

private theorem local_elementary {r : ℕ} (α : Fin r → smoothFormValue S 2)
    (β : smoothFormValue S (2*k)) (x : X) (D : Set X) (hD : IsOpen D) (hx : x ∈ D)
    (h : evalForm (S := openManifold S D hD) ⟨x,hx⟩ (2*k) (restrictForm hD β) =
      elementary (fun j => evalForm (S := openManifold S D hD) ⟨x,hx⟩ 2
        (restrictForm hD (α j))) (List.finRange r) k) :
    evalForm x (2*k) β =
      elementary (fun j => evalForm x 2 (α j)) (List.finRange r) k := by
  let O : Specs.Geo06.DeRhamComplex.OpenSubset S D hD :=
    ⟨openManifold S D hD, (exists_openSubset_smoothManifold S D hD).choose_spec.2.1,
      (exists_openSubset_smoothManifold S D hD).choose_spec.2.2⟩
  let p : D := ⟨x,hx⟩
  let f := SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion p
  have hf : Function.Bijective f :=
    inclusionDifferential_bijective (U := ⟨D,hD⟩) O (cotangentValue S)
      (cotangentValue O.manifold) p
  have hi : LinearMap.ker f.dualMap = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro a b hab
    apply LinearMap.ext
    intro v
    obtain ⟨y,rfl⟩ := hf.2 v
    exact DFunLike.congr_fun hab y
  apply ExteriorAlgebra.map_injective_field hi
  let φ := (ExteriorAlgebra.map f.dualMap).toRingHom
  change φ _ = φ _
  have ev {j : ℕ} (ω : smoothFormValue S j) :
      φ (evalForm x j ω) = evalForm (S := openManifold S D hD) p j (restrictForm hD ω) :=
    (exteriorPower.coe_map (n := j) f.dualMap (ω.val x)).symm
  rw [elementary_map,ev]
  simp only [ev]
  exact h

/-- A unitary line with a chosen connection in the frozen line interface. -/
structure LineData (S : Manifold n .euclidean X) (L : VBundle ℂ X) where
  model : Model 1
  total : Type
  [top : TopologicalSpace total]
  bundle : Principal model S total
  lift : Lift S L
  metric : L.Metric
  link : Link (U 1).subtype bundle.toPrincipalBundle L (some metric)
  smooth : Evaluates (B := bundle) lift link
  ω : PrincipalConnection bundle
  assignment : Assignment bundle
  Q : homogeneous model.H 1
  normalized : ChernLine.Normalized model Q

attribute [instance] LineData.top

def LineData.form {L : VBundle ℂ X} (d : LineData S L) : ClosedForm S 2 :=
  d.assignment.form 1 d.Q d.ω

/-- On a split bundle, local diagonality alone suffices. The comparison
is for the original connection, which need not preserve the splitting. -/
theorem split_comparison (line : ChernLine.resultType)
    {W : VBundle ℂ X} {C : Model W.rank} {B : Principal C S P}
    {Q : homogeneous C.H k} (hQ : Normalized C k Q) (hk : 0 < k) (hr : k ≤ W.rank)
    (L : Fin W.rank → VBundle ℂ X) (d : ∀ i, LineData S (L i))
    (μ : NaturalCohomologyRing.{0,0} ℤ) (F : Change) (hs : SplitEquation W L μ)
    (A : Assignment B) (ω η : PrincipalConnection B)
    {ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat W.rank} (hρ : Standard C ρ)
    (localDiag : ∀ x : X, ∃ (D : Set X) (ho : IsOpen D) (hx : x ∈ D) (s : LocalSection B D ho),
      DiagonalAt (S := openManifold S D ho) ρ ⟨x,hx⟩
        (localCurvature C.H (localForm B η s))
        (fun i => restrictForm ho (d i).form.val)) :
    Represents W A ω Q μ F := by
  let := (μ.ring (TopCat.of X)).gradedRing
  let f := fun i => DirectSum.of (H ℤ (TopCat.of X)) 2 (Characteristic.chern μ (L i) 1)
  let w := fun i x => evalForm x 2 (d i).form.val
  have hp (i) : Paired S μ F 2 (f i) (w i) := by
    let t := d i
    exact ⟨Characteristic.chern μ (L i) 1,t.form,rfl,fun _ => rfl,
      (line t.model).2 t.Q t.normalized t.lift t.metric t.bundle t.link t.smooth
        t.ω t.assignment μ F⟩
  have e : (fun x => evalForm x (2*k) (A.form k Q η).val) =
      elementary w (List.finRange W.rank) k := by
    funext x
    obtain ⟨D,ho,hx,s,hd⟩ := localDiag x
    let ev : (∀ y, ExteriorAt S y) →+* ExteriorAt S x := Pi.evalRingHom _ x
    change _ = ev (elementary w (List.finRange W.rank) k)
    rw [elementary_map]
    apply local_elementary (fun i => (d i).form.val) _ x D ho hx
    rw [A.glues k Q η s]
    exact diagonal_characteristic hQ hρ _ _ _ hd
  unfold Represents
  rw [← A.represents,A.represents k Q η]
  apply Paired.compare (μ := μ)
  rw [e,split_coefficient W L μ hs k hk hr]
  exact Paired.elementary_sum _ _ f w hp

end Split

section AdaptedFrames
open FiniteSmooth
variable {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold n .euclidean X} {V : VBundle ℂ X}
    {A : Lift S V} {m : V.Metric} {C : Model V.rank} {B : Principal C S P}
    (J : Link (U V.rank).subtype B.toPrincipalBundle V (some m))

private theorem realize_frame (x : X) (b : Std ℂ V.rank ≃ₗ[ℂ] V.E x)
    (hb : ∀ v w, m.inner x (b v) (b w) = pairing v w) :
    ∃ q, B.proj q = x ∧ ∀ v, J.ev q v = ⟨x,b v⟩ := by
  obtain ⟨c,_,hc⟩ := B.toPrincipalBundle.covers x
  let p := c.section ⟨x,hc⟩
  have hp : B.proj p = x := c.section_proj _
  obtain ⟨a,ha,he⟩ := J.linear x p hp
  change ∀ v w, m.inner x (a v) (a w) = pairing v w at he
  let g : U V.rank := ⟨b.trans a.symm, by
    intro v w
    rw [← he]
    simp [hb]⟩
  refine ⟨B.action.act p g,(B.proj_act p g).trans hp,fun v => ?_⟩
  rw [J.act,ha]
  change (⟨x,a (a.symm (b v))⟩ : V.Total) = _
  rw [LinearEquiv.apply_symm_apply]

def AlongLines (z : Levels m V.rank) (q : P) : Prop :=
  B.proj q = z.base ∧ ∃ b : Std ℂ V.rank ≃ₗ[ℂ] V.E z.base,
    (∀ v, J.ev q v = ⟨z.base,b v⟩) ∧
    ∀ i, (z.lines i).val = Submodule.span ℂ {b (Pi.single i 1)}

/-- Local smooth lifts of the full adapted frames to the original principal bundle. -/
theorem adapted_lift (hJ : Evaluates (B := B) A J) (T : Tower A m) (x : Flag V) :
    ∃ (D : Set (Flag V)) (ho : IsOpen D) (_ : x ∈ D) (q : D → P),
      IsSmooth (openManifold T.flags D ho) B.totalManifold q ∧
      ∀ z, AlongLines (B := B) J (T.identify z.val) (q z) := by
  obtain ⟨U,b,hu,hx,hb,hl,hs⟩ := T.adapted V.rank le_rfl (T.identify x)
  let D := T.identify ⁻¹' U
  have ho : IsOpen D := hu.preimage T.identify.continuous
  let f : D → Levels m V.rank := fun z => T.identify z.val
  choose q hq he using fun z : D => realize_frame (B := B) J _ (b (f z)) (hb _ z.property)
  refine ⟨D,ho,hx,q,?_,fun z => ⟨hq z,b (f z),he z,hl _ z.property⟩⟩
  apply (hJ.2 _ q).1.mpr
  intro v
  unfold Plot
  have e : (fun z => J.ev (q z) v) =
      (fun z : D => (⟨(f z).base,b (f z) v⟩ : V.Total)) := funext fun z => he z v
  rw [e]
  have hi : IsSmooth (openManifold T.flags D ho) T.flags Subtype.val :=
    (exists_openSubset_smoothManifold T.flags D ho).choose_spec.2.2
  intro z
  have hf := manifoldContDiffAt_comp T.flags.smoothStructure.property.1.1
    (hi z) (T.forward z.val)
  exact manifoldContDiffAt_comp (T.level V.rank le_rfl).smoothStructure.property.1.1
    hf (hs v _ z.property)

/-- On an overlap every change of adapted frame acts separately on each
coordinate. The chosen scalars are the actual diagonal matrix entries. -/
theorem AlongLines.transition {z : Levels m V.rank} {q : P} {g : U V.rank}
    (h : AlongLines (B := B) J z q)
    (h' : AlongLines (B := B) J z (B.action.act q g)) (j : Fin V.rank) :
    g.val (Pi.single j 1) = entry j j g • Pi.single j 1 := by
  obtain ⟨_,a,ha,la⟩ := h
  obtain ⟨_,b,hb,lb⟩ := h'
  have e := hb (Pi.single j 1)
  rw [J.act,ha] at e
  have e' : a (g.val (Pi.single j 1)) = b (Pi.single j 1) :=
    Bundle.TotalSpace.mk_inj.mp e
  have hm : b (Pi.single j 1) ∈ Submodule.span ℂ {a (Pi.single j 1)} := by
    rw [← la,lb]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  have eg : g.val (Pi.single j 1) = c • Pi.single j 1 :=
    a.injective (by rw [map_smul,e',hc])
  have ec : entry j j g = c := by simp [entry,eg]
  rw [ec,eg]

theorem AlongLines.off_diagonal {z : Levels m V.rank} {q : P} {g : U V.rank}
    (h : AlongLines (B := B) J z q)
    (h' : AlongLines (B := B) J z (B.action.act q g)) {i j : Fin V.rank}
    (hij : i ≠ j) : entry i j g = 0 := by
  unfold entry
  rw [AlongLines.transition J h h' j]
  simp [hij]

theorem AlongLines.unitary {z : Levels m V.rank} {q : P} {g : U V.rank}
    (h : AlongLines (B := B) J z q)
    (h' : AlongLines (B := B) J z (B.action.act q g)) (j : Fin V.rank) :
    star (entry j j g) * entry j j g = 1 := by
  have he := g.property (Pi.single j 1) (Pi.single j 1)
  rw [AlongLines.transition J h h' j] at he
  simpa [pairing,Pi.single_apply] using he

theorem AlongLines.cocycle {z : Levels m V.rank} {q : P} {g u : U V.rank}
    (h : AlongLines (B := B) J z q)
    (h' : AlongLines (B := B) J z (B.action.act q g)) (j : Fin V.rank) :
    entry j j (u*g) = entry j j u * entry j j g := by
  change u.val (g.val (Pi.single j 1)) j = _
  rw [AlongLines.transition J h h' j,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

end AdaptedFrames

section Flags
open FiniteSmooth FormData

/-- Geometric input to descent. There is no assertion about cohomology here.
The normalization uses only linear identities between curvature two-forms. -/
def FlagConnections : Prop :=
  ∀ {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold n .euclidean X} {V : VBundle ℂ X}
    (A : Lift S V) (m : V.Metric) {C : Model V.rank} (B : Principal C S P)
    (J : Link (U V.rank).subtype B.toPrincipalBundle V (some m)),
    Evaluates (B := B) A J → 2 ≤ V.rank →
    ∀ (T : Tower A m) (p : C(Flag V,X)), (∀ a, p a = a.base) →
    ∀ ρ, Standard C ρ →
    ∃ (E : SmoothPrincipalPullback B T.flags p p.continuous)
      (L : Fin V.rank → VBundle ℂ (Flag V)) (_ : Characteristic.LineSplitting (V.pullback p) L)
      (d : ∀ i, LineData T.flags (L i)) (η : PrincipalConnection E.bundle),
      ∀ x : Flag V, ∃ (D : Set (Flag V)) (ho : IsOpen D) (hx : x ∈ D)
        (s : LocalSection E.bundle D ho),
        DiagonalAt (S := openManifold T.flags D ho) ρ ⟨x,hx⟩
          (localCurvature C.H (localForm E.bundle η s))
          (fun i => ChernWeil.restrictForm ho (d i).form.val)

/-- Apply smooth and topological naturality to the very same flag
projection. No compactness of the base is needed for this reduction. -/
theorem flag_reduction (line : ChernLine.resultType) (towers : FiniteSmooth.complexType)
    (inj : FlagSplitting.complexType.{0,0}) (cw : ChernWeil.resultType.{0})
    (nat : Characteristic.complexType.{0}) (split : Characteristic.splitComplexType.{0})
    (block : FlagConnections) : resultType := by
  apply reduce_to_higher line
  intro r hr C k hk hkr Q hQ n X P _ _ S V A m B J hJ ω D μ F
  have rank := J.rank
  subst r
  obtain ⟨T⟩ := towers A m hJ.1
  obtain ⟨p,hp,hi,_⟩ := (inj ℝ).1 X V m
  obtain ⟨ρ,hρ⟩ := standard_exists C
  obtain ⟨E,L,s,d,η,hd⟩ := block A m B J hJ hr T p hp ρ hρ
  obtain ⟨D'⟩ := (cw E.bundle).1
  refine descend p E.smooth_baseMap (hi _) D D' ω η Q μ F ?_ ?_ ?_
  · refine (cw B).2 E.bundle p E.smooth_baseMap (fun q => q.val.2) E.smooth_totalMap
      ?_ ?_ D D' k Q
    · intro q
      rw [E.underlying]
      exact q.property.symm
    · intro q g
      rw [E.underlying]
      rfl
  · exact (nat μ V).2.2.2.2.2 p k
  · exact split_comparison (W := V.pullback p) (B := E.bundle) (C := C) line hQ hk hkr L d μ F (split μ (V.pullback p) L s)
      D' η η hρ hd

end Flags
end JointTopology.Bundles.ChernForm

namespace JointTopology.Bundles.ChernForm
open SmoothManifolds SmoothFrames Frames FiniteSmooth FormData ChernWeil
open Specs.Geo0702.Core.Principal

set_option maxHeartbeats 1600000 in
/-- The flag manifold supplies smooth local lifts. The lifts diagonalize
all the transitions on the same cover, so no transition of an
independently chosen refinement of a line bundle needs to be compared. -/
theorem flagConnections (block : ChernBlockConnection.resultType) : FlagConnections := by
  intro n X P _ _ S V A m C B J hJ hr T p hp ρ hρ
  choose D ho hx q hq ha using adapted_lift (B := B) J hJ T
  let U₀ : ChernFlagLines.Domains (Flag V) := ⟨D,ho,fun y => ⟨y,hx y⟩⟩
  have hb : ∀ i (y : D i), B.proj (q i y) = p y.val := by
    intro i y
    rw [(ha i y).1,hp]
    obtain ⟨L,u,h,_⟩ := T.incidence y.val
    rw [h]
  have diag : ∀ i j (x : D i) (y : D j) g, x.val = y.val →
      q j y = B.action.act (q i x) g → ChernFlagLines.Diagonal g := by
    intro i j x y g e he
    have h := ha j y
    rw [he,← e] at h
    exact AlongLines.transition (B := B) J (ha i x) h
  have hs : IsSmooth T.flags S p := by
    obtain ⟨_,_,_,_,h⟩ := T.projection
    rw [show ⇑p = Flag.base from funext hp]
    exact h.1
  obtain ⟨E,s,_,M,L,⟨split⟩,matches'⟩ :=
    ChernFlagLines.result A m B J hJ p hs U₀ q hq hb diag
  let ω (a) := (Connections.result.{0,0}.2 (L a).B).1.some
  let W (a) := (ChernWeil.result (L a).B).1.some
  obtain ⟨Q,hQ⟩ := ChernLine.exists_normalized M
  let data (a) : LineData T.flags (L a).V :=
    ⟨M,(L a).total,(L a).B,(L a).A,(L a).metric,(L a).J,(L a).eval,ω a,W a,Q,hQ⟩
  have key := block hr C M ρ hρ Q hQ (Z := fun a => (L a).total)
    E.bundle (fun a => (L a).B) ω D ho U₀.covers s (fun a => (L a).s)
  obtain ⟨η,v,hv,hcurv⟩ := key (by
    intro i j k Z _ R x y g h₁ h₂ hg he a
    exact matches' a i j R x y g h₁ h₂ hg he)
  refine ⟨E,_,split,data,η,?_⟩
  intro x
  refine ⟨D x,ho x,hx x,s x,?_⟩
  rw [hcurv]
  have e : (fun a => restrictForm (ho x) (data a).form.val) =
      fun a => InvariantData.characteristicForm Q (localForm (L a).B (ω a) ((L a).s x)) := by
    funext a
    exact (W a).glues 1 Q (ω a) ((L a).s x)
  rw [e]
  exact diagonal_of_expansion _ v hv _

theorem from_blocks (h : ChernBlockConnection.resultType) : resultType :=
  flag_reduction ChernLine.comparison FiniteSmooth.complexFlags
    FlagSplitting.complex ChernWeil.result Characteristic.complex
    Characteristic.splitComplex (flagConnections h)

end JointTopology.Bundles.ChernForm

theorem JointTopology.Bundles.ChernForm.comparison :
    JointTopology.Bundles.ChernForm.resultType :=
  JointTopology.Bundles.ChernForm.from_blocks JointTopology.Bundles.ChernBlockConnection.result
