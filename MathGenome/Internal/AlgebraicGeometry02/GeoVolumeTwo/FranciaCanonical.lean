import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FranciaCharts
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Determinant
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FranciaCanonical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace GeoVolumeTwo.FranciaCanonical
open KaehlerDifferential
variable {F : Type*} [Field F]
section
variable {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  (w : M [⋀^Fin 3]→ₗ[F] N) (x y z : M)

private lemma add0 (b : M) : w ![x + b,y,z] = w ![x,y,z] + w ![b,y,z] := by
  have h (a : M) : Function.update ![x,y,z] (0 : Fin 3) a = ![a,y,z] := by
    funext j
    fin_cases j <;> rfl
  simpa only [h] using w.map_update_add ![x,y,z] 0 x b

private lemma smul0 (r : F) : w ![r • x,y,z] = r • w ![x,y,z] := by
  have h (a : M) : Function.update ![x,y,z] (0 : Fin 3) a = ![a,y,z] := by
    funext j
    fin_cases j <;> rfl
  simpa only [h] using w.map_update_smul ![x,y,z] 0 r x

private lemma add1 (b : M) : w ![x,y + b,z] = w ![x,y,z] + w ![x,b,z] := by
  have h (a : M) : Function.update ![x,y,z] (1 : Fin 3) a = ![x,a,z] := by
    funext j
    fin_cases j <;> rfl
  simpa only [h] using w.map_update_add ![x,y,z] 1 y b

private lemma smul1 (r : F) : w ![x,r • y,z] = r • w ![x,y,z] := by
  have h (a : M) : Function.update ![x,y,z] (1 : Fin 3) a = ![x,a,z] := by
    funext j
    fin_cases j <;> rfl
  simpa only [h] using w.map_update_smul ![x,y,z] 1 r y

private lemma zero01 : w ![x,x,z] = 0 :=
  w.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

private lemma add2 (b : M) : w ![x,y,z + b] = w ![x,y,z] + w ![x,y,b] := by
  have h (a : M) : Function.update ![x,y,z] (2 : Fin 3) a = ![x,y,a] := by
    funext j
    fin_cases j <;> rfl
  simpa only [h] using w.map_update_add ![x,y,z] 2 z b

private lemma smul2 (r : F) : w ![x,y,r • z] = r • w ![x,y,z] := by
  have h (a : M) : Function.update ![x,y,z] (2 : Fin 3) a = ![x,y,a] := by
    funext j
    fin_cases j <;> rfl
  simpa only [h] using w.map_update_smul ![x,y,z] 2 r z

private lemma zero02 : w ![x,y,x] = 0 :=
  w.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)

private lemma zero12 : w ![x,y,y] = 0 :=
  w.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
private lemma sub2 (b : M) : w ![x,y,z - b] = w ![x,y,z] - w ![x,y,b] := by
  have h (a : M) : Function.update ![x,y,z] (2 : Fin 3) a = ![x,y,a] := by
    funext j
    fin_cases j <;> rfl
  simpa only [h] using w.map_update_sub ![x,y,z] 2 z b
end

variable (k : Type*) [Field k] [Algebra k F]

def vol (a b c : F) :=
  exteriorPower.ιMulti F 3 ![D k F a, D k F b, D k F c]

/-- In coordinates s = xᵢy, t = xⱼ/xᵢ, r = xᵢ²z. -/
lemma positive_volume (s t r : F) (hs : s ≠ 0) :
    vol k s (s*t) (r/s^2) = s⁻¹ • vol k s t r := by
  simp only [vol, Derivation.leibniz, Derivation.leibniz_div, Derivation.leibniz_pow,
    sub2, sub_zero, two_smul, Nat.reduceSub, pow_one,
    add1, add2, smul1, smul2, zero01, zero02,
    smul_zero, add_zero, smul_smul]
  congr 1
  field_simp


lemma quotient_volume (a b v : F) (hv : v ≠ 0) :
    vol k (a*v) (b*v) ((v^2)⁻¹) = (-(2:F) / v) • vol k a b v := by
  simp only [vol, Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz_pow,
    two_smul, Nat.reduceSub, pow_one, add0, add1, smul0, smul1, smul2,
    zero02, zero12, smul_zero, zero_add, smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

lemma volume_swap (a b c : F) : vol k b a c = -vol k a b c := by
  have h : ![D k F a,D k F b,D k F c] ∘ Equiv.swap 0 1 = ![D k F b,D k F a,D k F c] := by
    funext i
    fin_cases i <;> rfl
  unfold vol
  rw [← h, AlternatingMap.map_swap _ _ (by decide : (0 : Fin 3) ≠ 1)]


open AlgebraicGeometry Order CategoryTheory
open SchemeFoundations.DivisorSpecs (WeilDiv HasEquation)
open GeoVolumeTwo.Birational
universe u
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- Construct the Weil divisor directly from the proposed Cartier multiple.
This keeps local finiteness even before verifying its differential description. -/
def signedHalf (neg : Bool) (W : WeilDiv X) : QDiv X :=
  let f : ℤ → ℚ := fun n => if neg then -(n : ℚ) / 2 else (n : ℚ) / 2
  let hf : f 0 = 0 := by simp [f]
  ⟨W.val.mapRange f hf, (W.val.support_mapRange_subset f hf).trans W.property⟩

omit [IsIntegral X] [IsLocallyNoetherian X] in
lemma signedHalf_coeff (neg : Bool) (W : WeilDiv X) (x : X) :
    (signedHalf neg W).val x =
      if neg then -(W.val x : ℚ) / 2 else (W.val x : ℚ) / 2 := rfl

lemma fromLocalOrders (neg : Bool) (C : CartierDiv X)
    (hN : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃ D : QDiv X, CartierMultiple (if neg then -D else D) 2 C ∧
      ∀ (x : X) (U : X.Opens), x ∈ U → ∀ f : X.functionFieldˣ, HasEquation C U f →
        ∀ b : X.functionField,
          Scheme.ord f.val x = (if neg then -(2 * Scheme.ord b x) else 2 * Scheme.ord b x) →
          D.val x = Scheme.ord b x := by
  obtain ⟨w, hw, _⟩ := SchemeFoundations.CartierWeilComparison.comparison X
    (fun x => ⟨inferInstance, hN x⟩)
  refine ⟨signedHalf neg (w C), ⟨by decide, ?_⟩, ?_⟩
  · intro U f hf x _
    have he : (w C).val x.val = Scheme.ord f.val x.val := hw C U f hf x
    cases neg
    · change (↑(2 : ℕ) : ℚ) * (signedHalf false (w C)).val x.val = _
      rw [signedHalf_coeff, he]
      norm_num
      ring
    · change (↑(2 : ℕ) : ℚ) * (-(signedHalf true (w C)).val x.val) = _
      rw [signedHalf_coeff, he]
      norm_num
      ring
  · intro x U hx f hf b hb
    have he : (w C).val x = Scheme.ord f.val x := hw C U f hf ⟨x,hx⟩
    rw [signedHalf_coeff, he, hb]
    cases neg <;> norm_num


open scoped TensorProduct
def square {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (k' : K) (m : M) :=
  k' • (m ⊗ₜ[K] m)

lemma square_smul {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (a b : K) (m : M) : square a (b • m) = square (a * b^2) m := by
  simp only [square, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    smul_smul, pow_two]

/-- The frame of twice the canonical divisor on the xᵢ-chart. -/
lemma positive_square (s t r : F) (hs : s ≠ 0) :
    square (s^2) (vol k s (s*t) (r/s^2)) = square (1:F) (vol k s t r) := by
  rw [positive_volume k s t r hs, square_smul, ← mul_pow, mul_inv_cancel₀ hs, one_pow]

/-- Changing the order of the two invariant linear coordinates does not
change the squared form. -/
lemma square_swap (a b c d : F) :
    square d (vol k b a c) = square d (vol k a b c) := by
  rw [volume_swap, ← neg_one_smul F (vol k a b c), square_smul]
  simp

/-- On the sign cover the rational square multiplied by the invariant
v² = y²/z becomes four times the ordinary regular volume square. -/
lemma quotient_square (a b v : F) (hv : v ≠ 0) :
    square (v^2) (vol k (a*v) (b*v) ((v^2)⁻¹)) = square (4:F) (vol k a b v) := by
  rw [quotient_volume k a b v hv, square_smul, ← mul_pow]
  congr 1
  field_simp
  ring

lemma sign_invariance (a b v : F) :
    square (1:F) (vol k (-a) (-b) (-v)) = square (1:F) (vol k a b v) := by
  have h : vol k (-a) (-b) (-v) = (-1:F) • vol k a b v := by
    unfold vol
    rw [map_neg, map_neg, map_neg, ← neg_one_smul F (D k F a),
      ← neg_one_smul F (D k F b), ← neg_one_smul F (D k F v), smul0, smul1, smul2]
    rw [smul_smul, smul_smul, neg_mul_neg, one_mul, one_mul]
  rw [h, square_smul]
  simp

open SchemeFoundations.LineBundleSpecs (Section sectionMap restrictSection)
open SchemeFoundations.DivisorSpecs (sectionInField)
open private frameStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private FrameAt FrameAt.generator FrameAt.isFrame FrameAt.mem_open frameExists GenericCoordinates genericValue genericValue_smul
  genericValue_res frameValueUnit frame_equations_agree divisorFromFrames
  genericFractionalHom genericFractionalHom_isIso fractionalModelIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard


omit [IsLocallyNoetherian X] in
lemma normalizedDivisor (L : LineBundle X) (s : Section L.val ⊤) (U : X.Opens)
    (x : U) (hs : IsIso (sectionMap (restrictSection (homOfLE (le_top : U ≤ ⊤)) s)))
    (a : X.functionFieldˣ) :
    ∃ C : CartierDiv X, Nonempty (associatedModule C ≅ L.val) ∧
      ∀ (V : X.Opens) (y : V) (t : Section L.val V), IsIso (sectionMap t) →
        ∀ r : Γ(X,V), restrictSection (homOfLE (le_top : V ≤ ⊤)) s = r • t →
          ∃ f : X.functionFieldˣ, HasEquation C V f ∧ f.val * a.val = sectionInField y r := by
  let Fm : ∀ z : X, FrameAt L.val z := fun z => Classical.choice (frameExists L.property z)
  let B := Fm (genericPoint X)
  let e₀ : GenericCoordinates L.val :=
    (frameStalkEquiv (FrameAt.generator B) (FrameAt.isFrame B) (genericPoint X) (FrameAt.mem_open B)).symm
  let i : U ⟶ ⊤ := homOfLE le_top
  let b := frameValueUnit e₀ (restrictSection i s) hs x
  let e : GenericCoordinates L.val := e₀.trans (LinearEquiv.smulOfUnit (a * b⁻¹))
  let C := divisorFromFrames e Fm
  let φ := genericFractionalHom e Fm
  let : IsIso φ := genericFractionalHom_isIso e Fm
  refine ⟨C, ⟨(fractionalModelIso C).symm ≪≫ (asIso φ).symm⟩, ?_⟩
  intro V y t ht r hr
  refine ⟨(frameValueUnit e t ht y)⁻¹, ?_, ?_⟩
  · intro z
    exact frame_equations_agree e (FrameAt.generator (Fm z.val)) t (FrameAt.isFrame (Fm z.val)) ht
      ⟨z.val, (FrameAt.mem_open (Fm z.val))⟩ y ⟨z.val, (FrameAt.mem_open (Fm z.val)), z.property⟩
  · have ha : genericValue e (restrictSection i s) x = a.val := by
      change (a * b⁻¹).val * b.val = a.val
      simp
    have he : genericValue e (restrictSection (homOfLE (le_top : V ≤ ⊤)) s) y = a.val := by
      rw [genericValue_res, ← ha, genericValue_res]
      rfl
    rw [hr, genericValue_smul] at he
    change (frameValueUnit e t ht y).val⁻¹ * a.val = _
    rw [← he, mul_comm, mul_assoc]
    exact (congrArg (sectionInField y r * ·) (frameValueUnit e t ht y).val_inv).trans (mul_one _)

open HomogeneousLocalization
open Specs.GeoVolumeTwo.Veronese (Twist)

/-- Take h = x₀² and a = (x₀y)² on the positive model, or h = y²
and a = 1 on the negative model. The equation on D₊(g) is (h/g)/a. -/
lemma twistDivisor {B : Type u} [CommRing B] (G : ℕ → AddSubgroup B) [GradedRing G]
    [IsIntegral (Proj G)] (L : LineBundle (Proj G)) (hL : Twist G 2 L)
    (h : G 2) (x : Proj.basicOpen G h.val) (a : (Proj G).functionFieldˣ) :
    ∃ C : CartierDiv (Proj G), Nonempty (associatedModule C ≅ L.val) ∧
      ∀ (g : G 2) (y : Proj.basicOpen G g.val), ∃ f : (Proj G).functionFieldˣ,
        HasEquation C (Proj.basicOpen G g.val) f ∧
        f.val * a.val = sectionInField y (Proj.awayToSection G g.val
          (Away.mk G g.property 1 h.val (by simp))) := by
  obtain ⟨_, s, hs⟩ := hL
  obtain ⟨C, i, he⟩ := normalizedDivisor L (s h) _ x (hs h).1 a
  exact ⟨C, i, fun g y => he _ y _ (hs g).1 _ ((hs g).2 h)⟩

open SchemeFoundations.LineBundleSpecs (IsLineBundle ampleOpens tensorPower)
open SchemeFoundations.LineBundles (tensorIso powerIsLineBundle)
open private nonvanishing_iso isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
section
variable {Y Z : Scheme.{u}} {M N : Y.Modules}

lemma lineOfIso (e : M ≅ N) (h : IsLineBundle M) : IsLineBundle N := by
  intro y
  obtain ⟨U, hy, ⟨i⟩⟩ := h y
  exact ⟨U, hy, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e.symm ≪≫ i⟩⟩

private def powIso (e : M ≅ N) : ∀ n, tensorPower M n ≅ tensorPower N n
  | 0 => Iso.refl _
  | n + 1 => tensorIso (powIso e n) e

lemma ampleOpens_subset (e : M ≅ N) (h : IsLineBundle M) :
    ampleOpens M ⊆ ampleOpens N := by
  rintro U ⟨ha,n,hn,s,hs⟩
  have hM : IsLineBundle (tensorPower M n) := powerIsLineBundle Y M h (Int.ofNat n)
  exact ⟨ha,n,hn,(powIso e n).hom.app ⊤ s,
    (nonvanishing_iso hM (lineOfIso (powIso e n) hM) (powIso e n) s).trans hs⟩

lemma relativeOfIso (p : Y ⟶ Z) (L T : LineBundle Y) (e : L.val ≅ T.val)
    (h : IsRelativelyAmple p L) : IsRelativelyAmple p T := by
  intro z
  obtain ⟨U,hz,hc,hL,ha⟩ := h z
  let i := (Scheme.Modules.restrictFunctor (p ⁻¹ᵁ U.1).ι).mapIso e
  have hT := lineOfIso i hL
  refine ⟨U,hz,hc,hT,?_⟩
  change TopologicalSpace.Opens.IsBasis (ampleOpens (T.val.restrict (p ⁻¹ᵁ U.1).ι))
  rw [Set.Subset.antisymm (ampleOpens_subset i.symm hT) (ampleOpens_subset i hL)]
  exact ha

lemma resApp (f : M ⟶ N) {U V : Y.Opens} (i : V ⟶ U) (s : Section M U) :
    restrictSection i (f.app U s) = f.app V (restrictSection i s) := by
  exact (PresheafOfModules.naturality_apply f.val i.op s).symm

lemma frameOfIso (e : M ≅ N) {U : Y.Opens} (s : Section M U)
    (h : IsIso (sectionMap s)) : IsIso (sectionMap (e.hom.app U s)) := by
  rw [isIso_sectionMap_iff] at h ⊢
  intro W hw
  simp only [resApp, ← Scheme.Modules.Hom.app_smul]
  exact (ConcreteCategory.bijective_of_isIso (e.hom.app W)).comp (h W hw)

open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
lemma restrictApp (f : M ⟶ N) {U V : Y.Opens} (h : V ≤ U) (s : Section M U) :
    restrictModule h (f.app U s) = f.app V (restrictModule h s) := resApp f (homOfLE h) s

lemma twistOfIso {B : Type u} [CommRing B] (G : ℕ → AddSubgroup B) [GradedRing G]
    (L T : LineBundle (Proj G)) (e : L.val ≅ T.val) (h : Twist G 2 L) : Twist G 2 T := by
  obtain ⟨hc,s,hs⟩ := h
  refine ⟨hc, fun i => e.hom.app ⊤ (s i), fun i => ⟨?_, fun j => ?_⟩⟩
  · simp only [restrictApp]
    exact frameOfIso e _ (hs i).1
  · simp only [restrictApp, (hs i).2 j, Scheme.Modules.Hom.app_smul]

lemma relativeBaseIso (p : Y ⟶ Z) {T : Scheme.{u}} (e : Z ≅ T) (L : LineBundle Y)
    (h : IsRelativelyAmple p L) : IsRelativelyAmple (p ≫ e.hom) L := by
  intro z
  obtain ⟨U,hz,hc,hL,ha⟩ := h (e.inv z)
  refine ⟨⟨e.inv ⁻¹ᵁ U.val, U.property.preimage e.inv⟩,hz,?_⟩
  have eq : (p ≫ e.hom) ⁻¹ᵁ (e.inv ⁻¹ᵁ U.val) = p ⁻¹ᵁ U.val := by
    rw [← Scheme.Hom.comp_preimage, Category.assoc, e.hom_inv_id, Category.comp_id]
  let P (W : Y.Opens) : Prop :=
    ∃ (_ : CompactSpace W.toScheme) (h : IsLineBundle (L.val.restrict W.ι)),
      IsAmple ⟨_,h⟩
  exact (congrArg P eq).mpr ⟨hc,hL,ha⟩
end

open Specs.GeoVolumeTwo.FranciaGrading Specs.GeoVolumeTwo.FranciaCharts

/-- The ample Cartier divisor with explicit chart equations. -/
lemma modelCartier {k : Type u} [Field k] {neg : Bool} (S : Side k neg)
    [IsIntegral (Proj S.gr)] (e : S.gr 0 ≃+* A k) (hg : S.geometry)
    (h : S.gr 2) (x : Proj.basicOpen S.gr h.val) (a : (Proj S.gr).functionFieldˣ) :
    ∃ C : CartierDiv (Proj S.gr),
      (∃ hC, Twist S.gr 2 ⟨associatedModule C,hC⟩ ∧
        IsRelativelyAmple (contraction S e) ⟨associatedModule C,hC⟩) ∧
      ∀ (g : S.gr 2) (y : Proj.basicOpen S.gr g.val), ∃ f : (Proj S.gr).functionFieldˣ,
        HasEquation C (Proj.basicOpen S.gr g.val) f ∧
        f.val * a.val = sectionInField y (Proj.awayToSection S.gr g.val
          (Away.mk S.gr g.property 1 h.val (by simp))) := by
  obtain ⟨_,_,L,hL,_,ha⟩ := hg
  obtain ⟨C,⟨i⟩,he⟩ := twistDivisor S.gr L hL h x a
  let T : LineBundle (Proj S.gr) := ⟨associatedModule C,lineOfIso i.symm L.property⟩
  refine ⟨C, ⟨T.property, twistOfIso S.gr L T i.symm hL, ?_⟩, he⟩
  exact relativeBaseIso (Proj.toSpecZero S.gr) (Scheme.Spec.mapIso e.symm.toCommRingCatIso.op)
    T (relativeOfIso _ L T i.symm ha)


open SignQuotient (P)

/-- Nonvanishing at the generic point of a polynomial chart, or after
any formally étale extension of the coordinate ring to a field. -/
lemma polynomial_wedge_ne_zero [Algebra (P k) F] [IsScalarTower k (P k) F]
    [Algebra.FormallyEtale (P k) F] :
    exteriorPower.ιMulti F 3 (fun i : Fin 3 =>
      D k F (algebraMap (P k) F (MvPolynomial.X i))) ≠ 0 := by
  let b := ((mvPolynomialBasis k (Fin 3)).baseChange F).map
    (tensorKaehlerEquivOfFormallyEtale k (P k) F)
  have hb : (fun i : Fin 3 => D k F (algebraMap (P k) F (MvPolynomial.X i))) = ⇑b := by
    funext i
    simp only [b, Module.Basis.map_apply, Module.Basis.baseChange_apply,
      mvPolynomialBasis_apply, tensorKaehlerEquivOfFormallyEtale_apply,
      mapBaseChange_tmul, one_smul, map_D]
  rw [hb]
  intro h
  have he := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, b.det_self, map_zero] at he
  exact one_ne_zero he


/-- The local comparison can be made up to any regular unit. On the
negative z-chart this unit absorbs xᵢ²z on its nonvanishing locus. -/
lemma orderOfSquare (neg : Bool) (x : X) (f : X.functionFieldˣ)
    (b : X.functionField) (hb : b ≠ 0) (U : X.Opens) (hx : x ∈ U)
    (u : Γ(X,U)) (hu : IsUnit u)
    (eq : letI : Nonempty U := ⟨⟨x,hx⟩⟩
          (if neg then f.val * b^2 else f.val / b^2) = X.germToFunctionField U u) :
    Scheme.ord f.val x = (if neg then -(2 * Scheme.ord b x) else 2 * Scheme.ord b x) := by
  let : Nonempty U := ⟨⟨x,hx⟩⟩
  have ho := Scheme.ord_of_isUnit hu hx
  have h2 : Scheme.ord (b^2) x = 2 * Scheme.ord b x := by
    rw [pow_two, Scheme.ord_mul hb hb, two_mul]
  cases neg
  · change f.val / b^2 = X.germToFunctionField U u at eq
    rw [(div_eq_iff (pow_ne_zero 2 hb)).mp eq,
      Scheme.ord_mul (fun h => hu.ne_zero (X.germToFunctionField_injective U
        (h.trans (map_zero _).symm))) (pow_ne_zero 2 hb), ho, zero_add, h2]
    rfl
  · change f.val * b^2 = X.germToFunctionField U u at eq
    rw [← eq, Scheme.ord_mul f.ne_zero (pow_ne_zero 2 hb), h2] at ho
    exact eq_neg_of_add_eq_zero_left ho

end GeoVolumeTwo.FranciaCanonical
end
open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.Birational GeoVolumeTwo.SignQuotient
open SchemeFoundations.DivisorSpecs (functionFieldPullback generic_image)
universe u
noncomputable section
namespace GeoVolumeTwo.FranciaCanonical
section
variable {Y : Scheme.{u}} {B C : Type u} [CommRing B] [CommRing C]

def reg (p : Y ⟶ Spec (.of B)) (U : Y.Opens) : B →+* Γ(Y,U) :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ p.appLE ⊤ U le_top).hom

lemma appTopEq (p : Y ⟶ Spec (.of B)) : p.appLE ⊤ ⊤ le_top = p.appTop :=
  (p.app_eq_appLE (U := ⊤)).symm

lemma reg_comp (p : Y ⟶ Spec (.of B)) (U : Y.Opens) (f : C →+* B) :
    reg (p ≫ Spec.map (CommRingCat.ofHom f)) U = (reg p U).comp f := by
  unfold reg
  rw [← Scheme.Hom.appLE_comp_appLE p _ ⊤ ⊤ U (by simp) le_top,
    appTopEq, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

variable [IsIntegral Y]
def rat (p : Y ⟶ Spec (.of B)) : B →+* Y.functionField :=
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y,trivial⟩⟩
  (Y.germToFunctionField ⊤).hom.comp (reg p ⊤)

lemma rat_eq (p : Y ⟶ Spec (.of B)) (U : Y.Opens) [Nonempty U] (b : B) :
    rat p b = Y.germToFunctionField U (reg p U b) := by
  have h : reg p U b = Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (reg p ⊤ b) := by
    unfold reg
    exact congrArg (fun f : Γ(Spec (.of B),⊤) ⟶ Γ(Y,U) => f ((Scheme.ΓSpecIso (.of B)).inv b)) (Scheme.Hom.appLE_map p (U := ⊤) (V := ⊤) le_top (homOfLE (le_top : U ≤ ⊤)).op).symm
  rw [h]
  unfold rat Scheme.germToFunctionField
  simp only [RingHom.comp_apply, TopCat.Presheaf.germ_res_apply]

lemma rat_pull [IsDomain B] (p : Y ⟶ Spec (.of B)) [IsDominant p] (b : B) :
    functionFieldPullback p (rat (𝟙 (Spec (.of B))) b) = rat p b := by
  let v := specializes_of_eq (generic_image p)
  let t := (Scheme.ΓSpecIso (.of B)).inv b
  have h (q : Y ⟶ Spec (.of B)) : reg q ⊤ b = q.app ⊤ t := by
    unfold reg
    rw [appTopEq]
    rfl
  have h0 : reg (𝟙 (Spec (.of B))) ⊤ b = t := by
    unfold reg
    rw [appTopEq, Scheme.Hom.appTop, Scheme.Hom.id_app]
    rfl
  unfold rat
  simp only [RingHom.comp_apply, h, h0]
  change ((Spec (.of B)).presheaf.germ ⊤ (genericPoint (Spec (.of B))) (by trivial) ≫ (Spec (.of B)).presheaf.stalkSpecializes v ≫
    p.stalkMap (genericPoint Y)) t = _
  erw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  rfl

omit [IsIntegral Y] in
lemma reg_chart (p : Y ⟶ Spec (.of B)) (U : Y.Opens) (j : U.toScheme ⟶ Spec (.of C))
    (f : B →+* C) (h : U.ι ≫ p = j ≫ Spec.map (CommRingCat.ofHom f)) :
    reg p U = (U.topIso.hom.hom.comp (reg j ⊤)).comp f := by
  rw [RingHom.comp_assoc, ← reg_comp, ← h]
  have hU : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  unfold reg
  rw [← Scheme.Hom.appLE_comp_appLE U.ι p ⊤ U ⊤ le_top U.ι_preimage_self.ge, hU]
  ext b
  change _ = (((Scheme.ΓSpecIso (.of B)).inv ≫ p.appLE ⊤ U le_top ≫ U.topIso.inv) ≫ U.topIso.hom) b
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [IsIntegral Y] in
lemma reg_etale (p : Y ⟶ Spec (.of B)) [Etale p] [IsAffine Y] :
    (reg p ⊤).Etale := by
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).inv))
    (p.etale_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_top)

variable {k : Type u} [Field k]

omit [IsIntegral Y] in
lemma etaleFrameOfMap (p : Y ⟶ Spec (.of k)) (U : Y.affineOpens) (m : P k →+* Γ(Y,U.val))
    (hm : m.Etale) (hc : ∀ r, m (MvPolynomial.C r) = reg p U.val r) :
    EtaleFrame p U (fun i => m (MvPolynomial.X i)) := by
  let := (reg p U.val).toAlgebra
  have eq : (MvPolynomial.aeval (R := k) (fun i => m (MvPolynomial.X i))).toRingHom = m := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [hc]
      exact MvPolynomial.aeval_C _ _
    · intro i
      exact MvPolynomial.aeval_X _ _
  exact (congrArg RingHom.Etale eq).mpr hm

lemma frame_ne (p : Y ⟶ Spec (.of k)) (U : Y.affineOpens) [Nonempty U.val]
    (m : P k →+* Γ(Y,U.val)) (hm : m.Etale) (hc : ∀ r, m (MvPolynomial.C r) = reg p U.val r) :
    letI := (rat p).toAlgebra
    exteriorPower.ιMulti Y.functionField 3 (fun i : Fin 3 =>
      KaehlerDifferential.D k Y.functionField (Y.germToFunctionField U.val (m (MvPolynomial.X i)))) ≠ 0 := by
  let := (rat p).toAlgebra
  let := m.toAlgebra
  let := ((Y.germToFunctionField U.val).hom.comp m).toAlgebra
  have : IsScalarTower (P k) Γ(Y,U.val) Y.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k (P k) Y.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    change rat p r = Y.germToFunctionField U.val (m (MvPolynomial.C r))
    rw [hc, rat_eq p U.val]
  have : IsFractionRing Γ(Y,U.val) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U.val U.property
  have : Algebra.Etale (P k) Γ(Y,U.val) := hm
  have : Algebra.FormallyEtale Γ(Y,U.val) Y.functionField :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors Γ(Y,U.val))
  have : Algebra.FormallyEtale (P k) Y.functionField :=
    Algebra.FormallyEtale.comp (P k) Γ(Y,U.val) Y.functionField
  exact polynomial_wedge_ne_zero k

omit [IsIntegral Y] in
lemma viaChart {T : Scheme.{u}} (p : Y ⟶ Spec (.of B)) (q : T ⟶ Spec (.of B))
    (U : (Spec (.of B)).Opens) [IsIso (p ∣_ U)] [IsIso (q ∣_ U)]
    (j : Spec (.of C) ⟶ T) [IsOpenImmersion j] (h : q ⁻¹ᵁ U ≤ j.opensRange)
    (f : B →+* C) (hf : j ≫ q = Spec.map (CommRingCat.ofHom f)) :
    ∃ i : (p ⁻¹ᵁ U).toScheme ⟶ Spec (.of C), IsOpenImmersion i ∧
      (p ⁻¹ᵁ U).ι ≫ p = i ≫ Spec.map (CommRingCat.ofHom f) := by
  let l := p ∣_ U ≫ inv (q ∣_ U) ≫ (q ⁻¹ᵁ U).ι
  have hl : Set.range l ⊆ Set.range j := by
    rintro _ ⟨a,rfl⟩
    exact h (((inv (q ∣_ U)) ((p ∣_ U) a)).property)
  refine ⟨IsOpenImmersion.lift j l hl, inferInstance, ?_⟩
  rw [← hf, ← Category.assoc, IsOpenImmersion.lift_fac]
  simp only [l, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]

omit [IsIntegral Y] in
lemma localizedMap {T : Scheme.{u}} (p : Y ⟶ Spec (.of B)) (q : T ⟶ Spec (.of B))
    (U : (Spec (.of B)).Opens) (hU : IsAffineOpen U) [IsIso (p ∣_ U)] [IsIso (q ∣_ U)]
    (j : Spec (.of C) ⟶ T) [IsOpenImmersion j] (h : q ⁻¹ᵁ U ≤ j.opensRange)
    (f : B →+* C) (hf : j ≫ q = Spec.map (CommRingCat.ofHom f)) :
    IsAffineOpen (p ⁻¹ᵁ U) ∧ ∃ m : C →+* Γ(Y,p ⁻¹ᵁ U), m.Etale ∧
      ∀ b, reg p (p ⁻¹ᵁ U) b = m (f b) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine (p ⁻¹ᵁ U).toScheme := IsAffine.of_isIso (p ∣_ U)
  obtain ⟨i,hi,eq⟩ := viaChart p q U j h f hf
  refine ⟨this, (p ⁻¹ᵁ U).topIso.hom.hom.comp (reg i ⊤),
    RingHom.Etale.stableUnderComposition _ _ (reg_etale i)
      (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso _)), ?_⟩
  intro b
  rw [reg_chart p _ i f eq]
  rfl
end

open Specs.GeoVolumeTwo.FranciaGrading Specs.GeoVolumeTwo.FranciaCharts
open HomogeneousLocalization
open private xy xxz wtX findInvariant invariantFactor chart chartRange fromA fromA_poly
  basicEq memBase from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FranciaCharts
variable {k : Type u} [Field k] {s : Bool}
abbrev base (k : Type u) [Field k] := Spec (CommRingCat.of (A k))

lemma inverted (S : Side k s) (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k)) (r : A k) (hr : r.val ∈ invariants k)
    (hn : r.val ≠ 0) : IsIso (contraction S e ∣_ PrimeSpectrum.basicOpen r) := by
  obtain ⟨d,a,c,hd,ha,hc,ht⟩ := invariantFactor S r hr
  exact FranciaCharts.localizedContraction S e he r a hd ha c hc ht hn

lemma liesIn (S : Side k s) (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k)) (r : A k)
    (a : S.ring) {d : ℕ} (c : R k) (hc : MvPolynomial.IsWeightedHomogeneous w c (-degree s d))
    (hr : r.val = a.val * c) :
    contraction S e ⁻¹ᵁ PrimeSpectrum.basicOpen r ≤ Proj.basicOpen S.gr a := by
  let t := e.symm r
  have ht : t.val.val = r.val := by rw [← he t]; simp [t]
  have h : contraction S e ⁻¹ᵁ PrimeSpectrum.basicOpen r = Proj.basicOpen S.gr t.val := by
    ext x
    exact (memBase S.gr t x).not
  rw [h, ← basicEq S t a c hc (ht.trans hr), Proj.basicOpen_mul]
  exact inf_le_left


open MvPolynomial
def pivot (k : Type u) [Field k] (i : Fin 2) (zcase : Bool) : A k :=
  if zcase then xxz k i i else xy k i

lemma pivot_mem (i : Fin 2) (b : Bool) : (pivot k i b).val ∈ invariants k := by
  cases b
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨(i,i),rfl⟩
lemma pivot_ne (i : Fin 2) (b : Bool) : (pivot k i b).val ≠ 0 := by
  cases b
  · exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  · exact mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)

variable [IsAlgClosed k] [CharZero k]
lemma pivot_exists (p : PrimeSpectrum (A k)) (hp : p ∉ Set.range (vertex k)) :
    ∃ i b, pivot k i b ∉ p.asIdeal := by
  obtain ⟨r,hr,hn⟩ := findInvariant p hp
  rcases hr with ⟨i,hi⟩|⟨⟨i,j⟩,hi⟩
  · exact ⟨i,false, (show pivot k i false = r from Subtype.ext hi).symm ▸ hn⟩
  · refine ⟨i,true, fun h => hn ((p.isPrime.pow_mem_iff_mem 2 (by decide)).mp ?_)⟩
    have eq : r ^ 2 = pivot k i true * xxz k j j := by
      apply Subtype.ext
      change r.val ^ 2 = (x k i * x k i * z k) * (x k j * x k j * z k)
      change x k i * x k j * z k = r.val at hi
      rw [← hi]
      ring
    rw [eq]
    exact Ideal.mul_mem_right _ _ h

lemma modelChart (S : Side k s) (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k)) (i : Fin 2) (b : Bool) :
    let p := contraction S e
    let U := p ⁻¹ᵁ PrimeSpectrum.basicOpen (pivot k i b)
    IsAffineOpen U ∧ ∃ m : P k →+* Γ(Proj S.gr,U), m.Etale ∧
      ∀ a, reg p U a = m (plusEval k i a.val) := by
  obtain ⟨_,_,_,ho,hg,_⟩ := FranciaGrading.result k
  obtain ⟨T⟩ := ho false
  obtain ⟨d,hd⟩ := (hg false T).1
  let a : T.ring := ⟨_,T.contains 1 _ (wtX k i)⟩
  have ha : a ∈ T.gr 1 := wtX k i
  obtain ⟨g,hg⟩ := (FranciaCharts.coordinateRings k).1 T i a ha rfl
  let j := chart T ha Nat.one_pos g
  let f := g.toRingHom.comp (fromA T d a)
  have hf : j ≫ contraction T d = Spec.map (CommRingCat.ofHom f) := by
    unfold j chart contraction
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  let r := pivot k i b
  have h : contraction T d ⁻¹ᵁ PrimeSpectrum.basicOpen r ≤ j.opensRange := by
    rw [show j.opensRange = _ from chartRange T ha Nat.one_pos g]
    cases b
    · exact liesIn T d hd _ a (d := 1) (y k) (isWeightedHomogeneous_X k w 2) rfl
    · have hcz : IsWeightedHomogeneous w (x k i * z k) (-degree false 1) :=
        (wtX k i).mul (show IsWeightedHomogeneous w (z k) (-2) from isWeightedHomogeneous_X k w 3)
      exact liesIn T d hd _ a _ hcz (mul_assoc _ _ _)
  have := inverted S e he r (pivot_mem i b) (pivot_ne i b)
  have := inverted T d hd r (pivot_mem i b) (pivot_ne i b)
  obtain ⟨hu,m,hm,hc⟩ := localizedMap (contraction S e) (contraction T d) _
    (IsAffineOpen.Spec_basicOpen (R := CommRingCat.of (A k)) r) j h f hf
  exact ⟨hu,m,hm,fun t => (hc t).trans (congrArg m (fromA_poly T d hd ha hg t))⟩


section
variable {Y : Scheme.{u}} {B : Type u} [CommRing B] (p : Y ⟶ Spec (.of B))

lemma reg_unit (r : B) : IsUnit (reg p (p ⁻¹ᵁ PrimeSpectrum.basicOpen r) r) := by
  have eq : p ⁻¹ᵁ PrimeSpectrum.basicOpen r = Y.basicOpen (p.app ⊤ ((Scheme.ΓSpecIso (.of B)).inv r)) := by
    rw [← basicOpen_eq_of_affine (R := CommRingCat.of B), Scheme.preimage_basicOpen]
  rw [eq]
  exact Y.toRingedSpace.isUnit_res_basicOpen _

variable [IsDomain B] [IsIntegral Y]
lemma rat_inj [IsDominant p] : Function.Injective (rat p) := by
  intro a b h
  rw [← rat_pull p, ← rat_pull p] at h
  have hh := (functionFieldPullback p).injective h
  let Z := Spec (CommRingCat.of B)
  have : Nonempty (⊤ : Z.Opens) := ⟨⟨genericPoint Z,trivial⟩⟩
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).inv).1
  apply Z.germToFunctionField_injective ⊤
  unfold rat reg at hh
  rw [appTopEq, Scheme.Hom.appTop, Scheme.Hom.id_app, Category.comp_id] at hh
  exact hh

omit [IsIntegral Y] in
lemma dominant_of_basic (r : B) (hr : r ≠ 0) [IsIso (p ∣_ PrimeSpectrum.basicOpen r)] :
    IsDominant p := by
  let U : (Spec (.of B)).Opens := PrimeSpectrum.basicOpen r
  have hn : (U : Set (Spec (.of B))).Nonempty := by
    refine ⟨(⟨⊥,inferInstance⟩ : PrimeSpectrum B), ?_⟩
    exact hr
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense hn)
  have : IsDominant ((p ⁻¹ᵁ U).ι ≫ p) := by
    rw [← morphismRestrict_ι]
    infer_instance
  exact IsDominant.of_comp (p ⁻¹ᵁ U).ι p
end

open private plus minus from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FranciaGrading

lemma noetherian (S : Side k s) (e : S.gr 0 ≃+* A k) :
    IsLocallyNoetherian (Proj S.gr) := by
  have ht : Algebra.FiniteType (S.gr 0) S.ring := by
    cases s
    · exact (plus S).2.2
    · exact (minus S).2.2
  have hf : Algebra.FiniteType k (A k) := by
    rw [(FranciaGrading.result k).1]
    exact Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).union (Set.finite_range _))
  have : IsNoetherianRing (A k) := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing (S.gr 0) := isNoetherianRing_of_ringEquiv _ e.symm
  exact LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecZero S.gr)

open private normalizeChart whole from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Veronese
open private fromA_mk from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FranciaCharts
open SchemeFoundations.DivisorSpecs (sectionInField HasEquation)

omit [IsAlgClosed k] [CharZero k] in
lemma reg_away (S : Side k s) (e : S.gr 0 ≃+* A k) (g : S.gr 2) (t : A k) :
    reg (contraction S e) (Proj.basicOpen S.gr g.val) t =
    Proj.awayToSection S.gr g.val (fromA S e g.val t) := by
  let v := Proj.awayι S.gr g.val g.property (by decide)
  have hv : v.opensRange = Proj.basicOpen S.gr g.val := Proj.opensRange_awayι ..
  let l := v.appLE _ _ (whole v hv)
  have ha := normalizeChart S.gr g.property (by decide) (whole v hv)
  have hl : IsIso l := by
    have hh : (Proj.basicOpenIsoAway S.gr g.val g.property (by decide)).hom ≫ l =
        (Scheme.ΓSpecIso (CommRingCat.of (Away S.gr g.val))).inv := ha
    rw [← Iso.eq_inv_comp] at hh
    rw [hh]
    infer_instance
  suffices eq : (Scheme.ΓSpecIso (CommRingCat.of (A k))).inv ≫
      (contraction S e).appLE ⊤ (Proj.basicOpen S.gr g.val) le_top =
      CommRingCat.ofHom (fromA S e g.val) ≫ Proj.awayToSection S.gr g.val by
    unfold reg
    rw [eq]
    rfl
  apply (cancel_mono l).mp
  have eq : v ≫ contraction S e = Spec.map (CommRingCat.ofHom (fromA S e g.val)) := by
    rw [contraction, show v = Proj.awayι S.gr g.val g.property (by decide) from rfl,
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  unfold l
  erw [Category.assoc, Scheme.Hom.appLE_comp_appLE, appTopEq, eq, Category.assoc, ha,
    Scheme.ΓSpecIso_inv_naturality]

omit [IsAlgClosed k] [CharZero k] in
lemma ratio_mul (S : Side k s) (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k)) (h g : S.gr 2) (t u : A k)
    (eq : h.val.val * t.val = u.val * g.val.val) :
    Away.mk S.gr g.property 1 h.val (by simp) * fromA S e g.val t = fromA S e g.val u := by
  obtain ⟨a,ha,ea,ht⟩ := fromA_mk S e he g.property t
  obtain ⟨b,hb,eb,hu⟩ := fromA_mk S e he g.property u
  rw [ht,hu]
  apply HomogeneousLocalization.val_injective
  simp only [val_mul,Away.val_mk,Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [Submonoid.coe_one,one_mul,Submonoid.coe_mul,pow_one,pow_zero,mul_one]
  apply Subtype.ext
  simp only [Subring.coe_mul,ea,eb]
  exact eq.trans (mul_comm _ _)

omit [IsAlgClosed k] [CharZero k] in
lemma field_ratio (S : Side k s) [IsIntegral (Proj S.gr)] (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k)) (h g : S.gr 2) (t u : A k)
    (eq : h.val.val * t.val = u.val * g.val.val) (z : Proj.basicOpen S.gr g.val) :
    sectionInField z (Proj.awayToSection S.gr g.val
      (Away.mk S.gr g.property 1 h.val (by simp))) * rat (contraction S e) t =
      rat (contraction S e) u := by
  let U := Proj.basicOpen S.gr g.val
  let : Nonempty U := ⟨z⟩
  have hreg (r : A k) : rat (contraction S e) r =
      sectionInField z (Proj.awayToSection S.gr g.val (fromA S e g.val r)) := by
    rw [rat_eq _ (Proj.basicOpen S.gr g.val), reg_away]
    exact ((Proj S.gr).algebraMap_germ_eq_germToFunctionField z.property _).symm
  rw [hreg t,hreg u, ← map_mul]
  exact congrArg (fun a => sectionInField z (Proj.awayToSection S.gr g.val a))
    (ratio_mul S e he h g t u eq)

def coordinate (k : Type u) [Field k] (s : Bool) (i : Fin 2) (b : Bool) : R k :=
  if s then (if b then z k else y k ^ 2) else x k i ^ 2

omit [IsAlgClosed k] [CharZero k] in
lemma coordinate_degree (k : Type u) [Field k] (s : Bool) (i : Fin 2) (b : Bool) :
    IsWeightedHomogeneous w (coordinate k s i b) (degree s 2) := by
  cases s
  · exact (wtX k i).pow 2
  cases b
  · exact (show IsWeightedHomogeneous w (y k) (-1) from isWeightedHomogeneous_X k w 2).pow 2
  · exact isWeightedHomogeneous_X k w 3

def gen (S : Side k s) (i : Fin 2) (b : Bool) : S.gr 2 :=
  ⟨⟨_,S.contains 2 _ (coordinate_degree k s i b)⟩, coordinate_degree k s i b⟩

omit [IsAlgClosed k] [CharZero k] in
lemma gen_open (S : Side k s) (e : S.gr 0 ≃+* A k)
    (he : ∀ f, (e f : R k) = (f.val : R k)) (i : Fin 2) (b : Bool) :
    contraction S e ⁻¹ᵁ PrimeSpectrum.basicOpen (pivot k i b) ≤
      Proj.basicOpen S.gr (gen S i b).val := by
  cases s
  · let a : S.ring := ⟨_,S.contains 1 _ (wtX k i)⟩
    change _ ≤ Proj.basicOpen S.gr (a^2)
    rw [pow_two, Proj.basicOpen_mul, inf_idem]
    cases b
    · exact liesIn S e he _ a (d := 1) (y k) (isWeightedHomogeneous_X k w 2) rfl
    · exact liesIn S e he _ a (d := 1) (x k i * z k)
        ((wtX k i).mul (show IsWeightedHomogeneous w (z k) (-2) from isWeightedHomogeneous_X k w 3))
        (mul_assoc _ _ _)
  · cases b
    · let a : S.ring := ⟨_,S.contains 1 _ (show IsWeightedHomogeneous w (y k) (-1) from
        isWeightedHomogeneous_X k w 2)⟩
      change _ ≤ Proj.basicOpen S.gr (a^2)
      rw [pow_two, Proj.basicOpen_mul, inf_idem]
      exact liesIn S e he _ a (d := 1) (x k i) (by simpa [degree] using wtX k i) (mul_comm _ _)
    · exact liesIn S e he _ _ (d := 2) (x k i * x k i)
        (by simpa [degree] using (wtX k i).mul (wtX k i)) (mul_comm _ _)

section
variable {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ base k)

def lin (i : Fin 2) := rat p (xy k i)
def quadVal (i : Fin 2) := rat p (xxz k i i)
def coords : Fin 3 → Y.functionField :=
  ![lin p 0,lin p 1,quadVal p 0 / (lin p 0)^2]

omit [IsAlgClosed k] [CharZero k] in
lemma lin_ne [IsDominant p] (i : Fin 2) : lin p i ≠ 0 :=
  fun h => pivot_ne (k := k) i false (congrArg Subtype.val
    (rat_inj p (h.trans (map_zero _).symm)))

omit [IsAlgClosed k] [CharZero k] in
lemma third [IsDominant p] (i : Fin 2) : coords p 2 = quadVal p i / lin p i ^ 2 := by
  change quadVal p 0 / lin p 0 ^ 2 = _
  rw [div_eq_div_iff (pow_ne_zero _ (lin_ne p 0)) (pow_ne_zero _ (lin_ne p i))]
  unfold quadVal lin
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
  apply congrArg (rat p)
  apply Subtype.ext
  change x k 0 * x k 0 * z k * (x k i * y k)^2 = x k i * x k i * z k * (x k 0 * y k)^2
  ring

omit [IsAlgClosed k] [CharZero k] in
lemma coords_pull [IsDominant p] :
    (fun j => functionFieldPullback p (coords (𝟙 (base k)) j)) = coords p := by
  funext j
  fin_cases j <;> simp [coords, lin, quadVal, map_div₀, rat_pull, base]

omit [IsAlgClosed k] [CharZero k] in
lemma pivot_unit_order [IsLocallyNoetherian Y] (i : Fin 2) (b : Bool) (a : Y)
    (ha : a ∈ p ⁻¹ᵁ PrimeSpectrum.basicOpen (pivot k i b)) :
    Scheme.ord (rat p (pivot k i b)) a = 0 := by
  let U := p ⁻¹ᵁ PrimeSpectrum.basicOpen (pivot k i b)
  have : Nonempty U := ⟨⟨a,ha⟩⟩
  rw [rat_eq p U]
  exact Scheme.ord_of_isUnit (reg_unit p _) ha
end

end GeoVolumeTwo.FranciaCanonical
end
open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.Birational GeoVolumeTwo.SignQuotient
open SchemeFoundations.DivisorSpecs (functionFieldPullback generic_image sectionInField HasEquation)
noncomputable section
namespace GeoVolumeTwo.FranciaCanonical
open Specs.GeoVolumeTwo.FranciaGrading Specs.GeoVolumeTwo.FranciaCharts
open HomogeneousLocalization MvPolynomial
open private xy xxz from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FranciaCharts
variable {k : Type u} [Field k] {s : Bool}
section
variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]

lemma ord_one (a : Y) : Scheme.ord (1 : Y.functionField) a = 0 := by
  have h := Scheme.ord_mul (X := Y) (x := a) one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

lemma ord_sq (a : Y) {f : Y.functionField} (hf : f ≠ 0) :
    Scheme.ord (f^2) a = 2 * Scheme.ord f a := by
  rw [pow_two, Scheme.ord_mul hf hf, two_mul]

lemma ord_inverse_square (a : Y) {f b : Y.functionField} (hf : f ≠ 0)
    (h : b^2 * f^2 = 1) : b ≠ 0 ∧ Scheme.ord b a = - Scheme.ord f a := by
  have hb : b ≠ 0 := fun e => by simp [e] at h
  have hh := congrArg (fun v => Scheme.ord v a) h
  rw [Scheme.ord_mul (pow_ne_zero _ hb) (pow_ne_zero _ hf), ord_sq a hb, ord_sq a hf,ord_one] at hh
  exact ⟨hb, by omega⟩
end

section
variable {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ base k) [IsDominant p]

def normVal (s : Bool) : Y.functionFieldˣ :=
  if s then 1 else Units.mk0 (lin p 0 ^ 2) (pow_ne_zero _ (lin_ne p 0))

def denom (k : Type u) [Field k] (s : Bool) (i : Fin 2) (b : Bool) : A k :=
  if s && b then xxz k i i else xy k i ^ 2

def numer (k : Type u) [Field k] (s : Bool) (i : Fin 2) : A k :=
  if s then xy k i ^ 2 else xy k 0 ^ 2

lemma gen_relation (S : Side k s) (i : Fin 2) (b : Bool) :
    (gen S 0 false).val.val * (denom k s i b).val =
      (numer k s i).val * (gen S i b).val.val := by
  cases s <;> cases b <;>
    simp only [gen,coordinate,denom,numer,Bool.and_false,Bool.false_and,Bool.true_and,
      Bool.false_eq_true,ite_true,ite_false,xy,xxz,Subalgebra.coe_pow] <;> ring

lemma ord_relation [IsLocallyNoetherian Y] (a : Y) (i : Fin 2) (b : Bool)
    (ha : a ∈ p ⁻¹ᵁ PrimeSpectrum.basicOpen (pivot k i b)) (s : Bool)
    (f : Y.functionFieldˣ) (eq : f.val * (normVal p s).val * rat p (denom k s i b) =
      rat p (numer k s i)) :
    Scheme.ord f.val a = if s then -(2 * (-Scheme.ord (lin p i) a))
      else 2 * (-Scheme.ord (lin p i) a) := by
  have hv := pivot_unit_order p i b a ha
  cases s
  · change f.val * lin p 0 ^ 2 * rat p (xy k i ^ 2) = rat p (xy k 0 ^ 2) at eq
    rw [map_pow,map_pow] at eq
    change f.val * lin p 0 ^ 2 * lin p i ^ 2 = lin p 0 ^ 2 at eq
    have hh := congrArg (fun v => Scheme.ord v a) eq
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Scheme.ord_mul (mul_ne_zero f.ne_zero (pow_ne_zero _ (lin_ne p 0)))
        (pow_ne_zero _ (lin_ne p i)),Scheme.ord_mul f.ne_zero (pow_ne_zero _ (lin_ne p 0)),
        ord_sq a (lin_ne p i),ord_sq a (lin_ne p 0)] at hh
    omega
  · change f.val * 1 * rat p (denom k true i b) = rat p (xy k i ^ 2) at eq
    rw [mul_one,map_pow] at eq
    have hne : rat p (denom k true i b) ≠ 0 := by
      intro h
      rw [h,mul_zero] at eq
      exact pow_ne_zero 2 (lin_ne p i) eq.symm
    have hh := congrArg (fun v => Scheme.ord v a) eq
    change Scheme.ord (f.val * rat p (denom k true i b)) a = Scheme.ord (lin p i ^ 2) a at hh
    rw [Scheme.ord_mul f.ne_zero hne,ord_sq a (lin_ne p i)] at hh
    have ho : Scheme.ord (rat p (denom k true i b)) a = 0 := by
      cases b
      · change Scheme.ord (rat p (xy k i ^ 2)) a = 0
        rw [map_pow]
        change Scheme.ord (lin p i ^ 2) a = 0
        rw [ord_sq a (lin_ne p i)]
        change Scheme.ord (lin p i) a = 0 at hv
        rw [hv,mul_zero]
      · exact hv
    dsimp
    omega
end

section
variable {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ base k) [IsDominant p]

def wedge3 (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (v : Fin 3 → F) :=
  exteriorPower.ιMulti F 3 (fun j => KaehlerDifferential.D k F (v j))

lemma wedge3_eq (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (v : Fin 3 → F) :
    wedge3 k v = vol k (v 0) (v 1) (v 2) := by
  unfold wedge3 vol
  congr 1
  funext j
  fin_cases j <;> rfl

lemma eval_lin (i : Fin 2) : plusEval k i (xy k i).val = X 1 := by
  fin_cases i <;> simp [plusEval, xy, x, y, Fin.castLE]

lemma eval_quad (i : Fin 2) : plusEval k i (xxz k i i).val = X 2 := by
  fin_cases i <;> simp [plusEval, xxz, x, z, Fin.castLE]

lemma eval_other (i j : Fin 2) (h : i ≠ j) :
    plusEval k i (xy k j).val = X 0 * X 1 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | simp [plusEval,xy,x,y,Fin.castLE]

lemma volume_chart [Algebra k Y.functionField] (i : Fin 2) (m : P k →+* Y.functionField)
    (hc : ∀ a, rat p a = m (plusEval k i a.val)) :
    ∃ d : Y.functionField, d^2 * lin p i ^ 2 = 1 ∧
      wedge3 k (coords p) = d • wedge3 k (fun j => m (X j)) := by
  have hl : m (X 1) = lin p i := (congrArg m (eval_lin i).symm).trans (hc _).symm
  have hq : m (X 2) = quadVal p i := (congrArg m (eval_quad i).symm).trans (hc _).symm
  have hx (j : Fin 2) (h : i ≠ j) : lin p j = lin p i * m (X 0) := by
    unfold lin
    rw [hc,eval_other i j h,map_mul,hl,mul_comm]
    rfl
  rw [wedge3_eq,wedge3_eq,third p i]
  change ∃ d : Y.functionField, d^2 * lin p i ^ 2 = 1 ∧
    vol k (lin p 0) (lin p 1) (quadVal p i / lin p i ^ 2) =
      d • vol k (m (X 0)) (m (X 1)) (m (X 2))
  rw [hl,hq]
  have hsq : (lin p i)⁻¹ ^ 2 * lin p i ^ 2 = 1 := by
    rw [← mul_pow,inv_mul_cancel₀ (lin_ne p i),one_pow]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · refine ⟨-(lin p 0)⁻¹, by rw [neg_sq]; exact hsq, ?_⟩
    rw [hx 1 (by decide), positive_volume _ _ _ _ (lin_ne p 0),
      volume_swap k (m (X 0)) (lin p 0),smul_neg]
    exact (neg_smul _ _).symm
  · refine ⟨(lin p 1)⁻¹, hsq, ?_⟩
    rw [volume_swap k (lin p 1) (lin p 0),hx 0 (by decide),
      positive_volume _ _ _ _ (lin_ne p 1),volume_swap k (m (X 0)) (lin p 1),smul_neg,neg_neg]
end

variable [IsAlgClosed k] [CharZero k]
section
variable (S : Side k s) [IsIntegral (Proj S.gr)] [IsLocallyNoetherian (Proj S.gr)]
    (e : S.gr 0 ≃+* A k) (he : ∀ f, (e f : R k) = (f.val : R k))
    [IsDominant (contraction S e)]

set_option maxHeartbeats 900000 in
include he in
lemma frameAtPivot (i : Fin 2) (b : Bool) (a : Proj S.gr)
    (ha : a ∈ contraction S e ⁻¹ᵁ PrimeSpectrum.basicOpen (pivot k i b)) :
    let p := contraction S e
    let q := p ≫ baseMap k
    letI := (rat q).toAlgebra
    wedge3 k (coords p) ≠ 0 ∧
    ∃ (U : (Proj S.gr).affineOpens) (hx : a ∈ U.1) (v : Fin 3 → Γ(Proj S.gr,U.1)),
      EtaleFrame q U v ∧
      letI : Nonempty U.1 := ⟨⟨a,hx⟩⟩
      ∃ d : (Proj S.gr).functionField, d ≠ 0 ∧
        wedge3 k (coords p) = d • wedge3 k (fun j => (Proj S.gr).germToFunctionField U.1 (v j)) ∧
        Scheme.ord d a = - Scheme.ord (lin p i) a := by
  intro p q
  let alg := (rat q).toAlgebra
  obtain ⟨hU,m,hm,hc⟩ := modelChart S e he i b
  let U : (Proj S.gr).affineOpens := ⟨_,hU⟩
  have : Nonempty U.val := ⟨⟨a,ha⟩⟩
  have hconst (r : k) : m (C r) = reg q U.val r := by
    unfold q baseMap
    rw [reg_comp, RingHom.comp_apply, hc]
    change _ = m (plusEval k i (C r))
    simp [plusEval]
  let n := ((Proj S.gr).germToFunctionField U.val).hom.comp m
  have hn (t : A k) : rat p t = n (plusEval k i t.val) := by
    rw [rat_eq p U.val, hc]
    rfl
  obtain ⟨d,hd,hw⟩ := volume_chart p i n hn
  obtain ⟨hd0,ho⟩ := ord_inverse_square a (lin_ne p i) hd
  refine ⟨?_,U,ha,_,etaleFrameOfMap q U m hm hconst,d,hd0,hw,ho⟩
  rw [hw]
  exact smul_ne_zero hd0 (frame_ne q U m hm hconst)

omit [IsAlgClosed k] [CharZero k] [IsLocallyNoetherian (Proj S.gr)] in
lemma referencePoint : genericPoint (Proj S.gr) ∈
    contraction S e ⁻¹ᵁ PrimeSpectrum.basicOpen (pivot k 0 false) := by
  change contraction S e (genericPoint (Proj S.gr)) ∈ PrimeSpectrum.basicOpen _
  rw [generic_image, genericPoint_eq_bot_of_affine]
  exact fun h => pivot_ne (k := k) 0 false (congrArg Subtype.val (show pivot k 0 false = 0 from h))
end

omit [IsAlgClosed k] [CharZero k] in
lemma formOfFrames {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (q : Y ⟶ Spec (.of k)) (v : Fin 3 → Y.functionField) (D : QDiv Y)
    (hd : schemeDimension Y = 3)
    (hn : letI := (rat q).toAlgebra
          wedge3 k v ≠ 0)
    (hf : letI := (rat q).toAlgebra
          ∀ a : Y, Order.coheight a = 1 →
            ∃ (U : Y.affineOpens) (hx : a ∈ U.1) (t : Fin 3 → Γ(Y,U.1)),
              EtaleFrame q U t ∧
              letI : Nonempty U.1 := ⟨⟨a,hx⟩⟩
              ∃ d : Y.functionField, d ≠ 0 ∧
                wedge3 k v = d • wedge3 k (fun j => Y.germToFunctionField U.1 (t j)) ∧
                D.val a = Scheme.ord d a) : FormDivisor q 3 1 v D := by
  unfold FormDivisor
  simp only [one_smul]
  exact ⟨hd, hn, hf⟩

set_option maxHeartbeats 900000 in
lemma onModel (S : Side k s) [IsIntegral (Proj S.gr)] [IsLocallyNoetherian (Proj S.gr)]
    (e : S.gr 0 ≃+* A k) (he : ∀ f, (e f : R k) = (f.val : R k)) [IsDominant (contraction S e)] :
    let p := contraction S e
    ∃ (D : QDiv (Proj S.gr)) (C : CartierDiv (Proj S.gr)),
      FormDivisor (p ≫ baseMap k) 3 1 (coords p) D ∧
      CartierMultiple (if s then -D else D) 2 C ∧
      ∃ h, Specs.GeoVolumeTwo.Veronese.Twist S.gr 2 ⟨associatedModule C,h⟩ ∧
        IsRelativelyAmple p ⟨associatedModule C,h⟩ := by
  intro p
  have hp := referencePoint S e
  let ref : Proj.basicOpen S.gr (gen S 0 false).val := ⟨_,gen_open S e he 0 false hp⟩
  obtain ⟨C, hC, hlocal⟩ := modelCartier S e ((FranciaGrading.result k).2.2.2.2.1 s S).2
    (gen S 0 false) ref (normVal p s)
  obtain ⟨D,hD,hd⟩ := fromLocalOrders s C (FranciaCharts.normalModels s S).2
  refine ⟨D,C,?_,hD,hC⟩
  let alg := (rat (p ≫ baseMap k)).toAlgebra
  refine formOfFrames _ _ _ (FranciaCharts.dimension s S) (frameAtPivot S e he 0 false _ hp).1 ?_
  intro a ha
  have off : p a ∉ Set.range (vertex k) := by
    intro h
    have hc := FranciaCharts.codimension s S e he a h
    rw [ringKrullDim_stalk_eq_coheight, ha] at hc
    exact absurd hc (by norm_num)
  obtain ⟨i,b,hi⟩ := pivot_exists (p a) off
  obtain ⟨U,hx,v,hv,d,hd0,hw,ho⟩ := (frameAtPivot S e he i b a hi).2
  refine ⟨U,hx,v,hv,d,hd0,hw,?_⟩
  have ha' : a ∈ Proj.basicOpen S.gr (gen S i b).val := gen_open S e he i b hi
  obtain ⟨f,hf,heq⟩ := hlocal (gen S i b) ⟨a,ha'⟩
  apply hd a _ ha' f hf
  rw [ho]
  apply ord_relation p a i b hi s f
  rw [heq]
  exact field_ratio S e he _ _ _ _ (gen_relation S i b) ⟨a,ha'⟩

theorem result : Specs.GeoVolumeTwo.FranciaCanonical.result.{u} := by
  intro k _ _ _ Z
  have hZ : IsIntegral Z := inferInstanceAs (IsIntegral (Spec (CommRingCat.of (A k))))
  refine ⟨hZ,1,coords (𝟙 (base k)),?_⟩
  intro s S e he X p
  have hX := (FranciaCharts.normalModels s S).1
  have hn := noetherian S e
  have := inverted S e he (pivot k 0 false) (pivot_mem _ _) (pivot_ne _ _)
  have hdom : IsDominant p := dominant_of_basic p (pivot k 0 false)
    (fun h => pivot_ne (k := k) 0 false (congrArg Subtype.val h))
  refine ⟨hX,hn,hdom,?_⟩
  rw [map_one, coords_pull p]
  exact onModel S e he

end GeoVolumeTwo.FranciaCanonical
