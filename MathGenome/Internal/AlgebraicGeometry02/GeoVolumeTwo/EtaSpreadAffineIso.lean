import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSpreadAffineIso
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.FinitePresentation
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations

open scoped TensorProduct nonZeroDivisors
open Filter
universe u
namespace GeoVolumeTwo.Spread
noncomputable section

variable (R : Type u) [CommRing R] [IsDomain R]

/-- A field equipped with a map from the base. -/
structure Point where
  K : Type u
  [field : Field K]
  [alg : Algebra R K]

attribute [instance] Point.field Point.alg

/-- An eventual assertion holds for every field point of some nonempty principal open. -/
def generic : Filter (Point R) where
  sets := {s | ∃ r : R, r ≠ 0 ∧ ∀ i : Point R, algebraMap R i.K r ≠ 0 → i ∈ s}
  univ_sets := ⟨1, one_ne_zero, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨r, hr, h⟩ hst
    exact ⟨r, hr, fun i hi => hst (h i hi)⟩
  inter_sets := by
    rintro s t ⟨r, hr, h⟩ ⟨a, ha, g⟩
    refine ⟨r*a, mul_ne_zero hr ha, fun i hi => ?_⟩
    rw [map_mul, mul_ne_zero_iff] at hi
    exact ⟨h i hi.1, g i hi.2⟩

variable {R} {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

abbrev inc (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    {A : Type u} [CommRing A] [Algebra R A] : A →ₐ[R] K ⊗[R] A :=
  Algebra.TensorProduct.includeRight

lemma cancels (d : R⁰) (B : Type u) [CommRing B] [Algebra R B] :
    ∀ᶠ i in generic R, ∀ x y : i.K ⊗[R] B, (d : R) • x = (d : R) • y → x = y := by
  refine ⟨d, nonZeroDivisors.coe_ne_zero d, fun i hi x y h => ?_⟩
  apply (isUnit_iff_ne_zero.mpr hi).smul_left_cancel.mp
  rwa [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]

/-- A generic element and a family of fibre elements have the same numerator
after multiplication by a common denominator on a principal open. -/
def Rep (x : FractionRing R ⊗[R] B) (y : ∀ i : Point R, i.K ⊗[R] B) : Prop :=
  ∃ (d : R⁰) (b : B), (d : R) • x = inc R (FractionRing R) b ∧
    ∀ᶠ i in generic R, (d : R) • y i = inc R i.K b

lemma represent (x : FractionRing R ⊗[R] B) :
    ∃ y, Rep x y := by
  obtain ⟨⟨b,d⟩, h⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R (FractionRing R) B 1) x
  refine ⟨fun i => (algebraMap R i.K d)⁻¹ • inc R i.K b, d, b, h,
    d, nonZeroDivisors.coe_ne_zero d, fun i hi => ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [← IsScalarTower.algebraMap_smul i.K, smul_smul, mul_inv_cancel₀ hi, one_smul]

variable {x x' : FractionRing R ⊗[R] B} {y y' : ∀ i : Point R, i.K ⊗[R] B}

/-- An equality in the generic fibre may need an additional multiplier to kill
base torsion. Cancel both multipliers on a smaller open. -/
lemma Rep.eq_inc (h : Rep x y) (b : B) (hx : x = inc R (FractionRing R) b) :
    ∀ᶠ i in generic R, y i = inc R i.K b := by
  obtain ⟨d,a,ha,hy⟩ := h
  rw [hx, ← map_smul] at ha
  obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists R⁰
    (TensorProduct.mk R (FractionRing R) B 1) (x₁ := (d : R) • b) (x₂ := a)).mp ha
  change (c : R) • (d : R) • b = (c : R) • a at hc
  filter_upwards [hy, cancels d B, cancels c B] with i hi hd he
  apply hd
  rw [hi, ← map_smul]
  apply he
  rw [← map_smul, ← map_smul, hc]

lemma Rep.add (h : Rep x y) (h' : Rep x' y') : Rep (x+x') (fun i => y i + y' i) := by
  obtain ⟨d,b,hb,hy⟩ := h
  obtain ⟨e,a,ha,hz⟩ := h'
  refine ⟨d*e, (e : R) • b + (d : R) • a, ?_, ?_⟩
  · rw [Submonoid.coe_mul, smul_add, mul_smul, smul_comm, hb, mul_smul, ha,
      map_add, map_smul, map_smul]
  · filter_upwards [hy,hz] with i hi hj
    rw [Submonoid.coe_mul, smul_add, mul_smul, smul_comm, hi, mul_smul, hj,
      map_add, map_smul, map_smul]

lemma Rep.mul (h : Rep x y) (h' : Rep x' y') : Rep (x*x') (fun i => y i * y' i) := by
  obtain ⟨d,b,hb,hy⟩ := h
  obtain ⟨e,a,ha,hz⟩ := h'
  refine ⟨d*e, b*a, ?_, ?_⟩
  · rw [Submonoid.coe_mul, mul_smul_mul_comm, hb, ha, map_mul]
  · filter_upwards [hy,hz] with i hi hj
    rw [Submonoid.coe_mul, mul_smul_mul_comm, hi, hj, map_mul]

abbrev HomAt (R K B C : Type u) [CommRing R] [Field K] [Algebra R K]
    [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] :=
  (K ⊗[R] B) →ₐ[K] (K ⊗[R] C)

/-- Represent the images of polynomial generators, then impose the finitely many
kernel relations simultaneously. The family records the image of each base element
so that inverse identities can be checked on a further open. -/
lemma spread [IsNoetherianRing R] [Algebra.FiniteType R B]
    (f : HomAt R (FractionRing R) B C) :
    ∃ y : B → ∀ i : Point R, i.K ⊗[R] C,
      (∀ b, Rep (f (inc R (FractionRing R) b)) (y b)) ∧
      ∀ᶠ i in generic R, ∃ g : HomAt R i.K B C, ∀ b, g (inc R i.K b) = y b i := by
  classical
  have : Algebra.FinitePresentation R B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n,q,hq,s,hs⟩ := Algebra.FinitePresentation.out (R := R) (A := B)
  let F := (f.restrictScalars R).comp ((inc R (FractionRing R)).comp q)
  choose z hz using fun j : Fin n => represent (F (MvPolynomial.X j))
  let p (i : Point R) : MvPolynomial (Fin n) R →ₐ[R] i.K ⊗[R] C :=
    MvPolynomial.aeval (fun j => z j i)
  have hp (a : MvPolynomial (Fin n) R) : Rep (F a) (fun i => p i a) := by
    induction a using MvPolynomial.induction_on with
    | C r =>
      refine ⟨1, algebraMap R C r, ?_, Eventually.of_forall fun i => ?_⟩
      · rw [Submonoid.coe_one, one_smul, AlgHom.commutes]
        exact F.commutes r
      · rw [Submonoid.coe_one, one_smul, AlgHom.commutes]
        exact (p i).commutes r
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | mul_X a j ha =>
      have hX : Rep (F (MvPolynomial.X j)) (fun i => p i (MvPolynomial.X j)) := by
        simpa only [p, MvPolynomial.aeval_X] using hz j
      simp only [map_mul]
      exact ha.mul hX
  choose t ht using (fun b => hq b)
  refine ⟨fun b i => p i (t b), fun b => ?_, ?_⟩
  · have H := hp (t b)
    simp only [F, AlgHom.comp_apply, ht] at H
    exact H
  have hrel : ∀ᶠ i in generic R, ∀ a ∈ s, p i a = 0 := by
    apply (eventually_all_finset s).mpr
    intro a ha
    have hqa : q a = 0 := by
      change q.toRingHom a = 0
      rw [← RingHom.mem_ker]
      rw [← hs]
      exact Ideal.subset_span ha
    have H := (hp a).eq_inc 0 (by simp [F,hqa])
    simpa only [map_zero] using H
  filter_upwards [hrel] with i hi
  have hker : RingHom.ker q.toRingHom ≤ RingHom.ker (p i).toRingHom := by
    rw [← hs, Ideal.span_le]
    exact fun a ha => RingHom.mem_ker.mpr (hi a ha)
  let g := q.liftOfSurjective hq (p i) hker
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId i.K _) g (fun _ _ => Commute.all _ _),
    fun b => ?_⟩
  have hg : g b = p i (t b) := by
    rw [← AlgHom.liftOfSurjective_apply q hq (p i) hker (t b), ht]
  simpa only [inc, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul] using hg

/-- Descend one composite identity by checking it on a finite set of generators. -/
lemma inverse [Algebra.FiniteType R B]
    (f : HomAt R (FractionRing R) B C) (g : HomAt R (FractionRing R) C B)
    (h : ∀ x, g (f x) = x)
    (v : B → ∀ i : Point R, i.K ⊗[R] C) (w : C → ∀ i : Point R, i.K ⊗[R] B)
    (hv : ∀ b, Rep (f (inc R (FractionRing R) b)) (v b))
    (hw : ∀ c, Rep (g (inc R (FractionRing R) c)) (w c)) :
    ∀ᶠ i in generic R, ∀ (a : HomAt R i.K B C) (z : HomAt R i.K C B),
      (∀ b, a (inc R i.K b) = v b i) → (∀ c, z (inc R i.K c) = w c i) →
      z.comp a = AlgHom.id _ _ := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  have H : ∀ᶠ i in generic R, ∀ b ∈ s, ∀ z : HomAt R i.K C B,
      (∀ c, z (inc R i.K c) = w c i) → z (v b i) = inc R i.K b := by
    apply (eventually_all_finset s).mpr
    intro b _
    obtain ⟨d,c,hc,hi⟩ := hv b
    have he : g (inc R (FractionRing R) c) = inc R (FractionRing R) ((d : R) • b) := by
      rw [← hc, map_smul (inc R (FractionRing R))]
      exact (map_smul (g.restrictScalars R) (d : R) (f (inc R (FractionRing R) b))).trans
        (congrArg (fun x => (d : R) • x) (h _))
    filter_upwards [hi, (hw c).eq_inc _ he, cancels d B] with i hi' hw' hd
    intro z hz
    apply hd
    rw [← map_smul (inc R i.K), ← hw', ← hz, ← hi']
    exact (map_smul (z.restrictScalars R) (d : R) _).symm
  filter_upwards [H] with i hi
  intro a z ha hz
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply AlgHom.ext_of_adjoin_eq_top hs
    intro b hb
    change z (a (inc R i.K b)) = inc R i.K b
    rw [ha]
    exact hi b hb z hz

end
end GeoVolumeTwo.Spread

open GeoVolumeTwo.Spread

theorem GeoVolumeTwo.etaSpreadAffineIso
    (R B C : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    [CommRing C] [Algebra R C] [Algebra.FiniteType R C]
    (he : Nonempty ((FractionRing R ⊗[R] B) ≃ₐ[FractionRing R] (FractionRing R ⊗[R] C))) :
    ∃ s : R, s ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra R L], algebraMap R L s ≠ 0 →
      Nonempty ((L ⊗[R] B) ≃ₐ[L] (L ⊗[R] C)) := by
  obtain ⟨e⟩ := he
  obtain ⟨v,hv,hf⟩ := spread e.toAlgHom
  obtain ⟨w,hw,hg⟩ := spread e.symm.toAlgHom
  have h₁ := Spread.inverse e.toAlgHom e.symm.toAlgHom e.symm_apply_apply v w hv hw
  have h₂ := Spread.inverse e.symm.toAlgHom e.toAlgHom e.apply_symm_apply w v hw hv
  have H : ∀ᶠ i in generic R, Nonempty ((i.K ⊗[R] B) ≃ₐ[i.K] (i.K ⊗[R] C)) := by
    filter_upwards [hf,hg,h₁,h₂] with i hi hj h k
    obtain ⟨a,ha⟩ := hi
    obtain ⟨z,hz⟩ := hj
    exact ⟨AlgEquiv.ofAlgHom a z (k z a hz ha) (h a z ha hz)⟩
  obtain ⟨s,hs,h⟩ := H
  exact ⟨s,hs,fun L _ _ hL => h ⟨L⟩ hL⟩
