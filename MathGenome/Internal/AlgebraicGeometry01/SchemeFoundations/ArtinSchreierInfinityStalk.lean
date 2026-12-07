import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ArtinSchreierInfinityStalk

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs (StalkRing)
open Specs.SchemeFoundations.GluedAffineLines (affineLine origin)
open Specs.SchemeFoundations.RelativeDifferentialRamification (pointAlgebra)

namespace SchemeFoundations.ArtinSchreierInfinityStalk

noncomputable section

universe u

/-- Pullback on stalks with the target point specified by an equality. -/
private abbrev stalkAt {X Y : Scheme.{u}} (f : X ⟶ Y) (a : X) (b : Y)
    (h : f a = b) : Y.presheaf.stalk b ⟶ X.presheaf.stalk a :=
  (Y.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom ≫ f.stalkMap a

private theorem stalkAt_self {X Y : Scheme.{u}} (f : X ⟶ Y) (a : X) :
    stalkAt f a (f a) rfl = f.stalkMap a := by
  simp [stalkAt, TopCat.Presheaf.stalkCongr_hom]

private theorem stalkAt_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : X) (b : Y) (c : Z) (hf : f a = b) (hg : g b = c) :
    stalkAt (f ≫ g) a c ((Scheme.Hom.comp_apply f g a).trans
      ((congrArg g hf).trans hg)) = stalkAt g b c hg ≫ stalkAt f a b hf := by
  subst b
  subst c
  change stalkAt (f ≫ g) a ((f ≫ g) a) rfl = _
  rw [stalkAt_self, stalkAt_self, stalkAt_self, Scheme.Hom.stalkMap_comp]

private theorem stalkAt_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (e : f = g) (a : X) (b : Y) (hf : f a = b) (hg : g a = b) :
    stalkAt f a b hf = stalkAt g a b hg := by
  subst g
  rfl

@[reassoc]
private theorem germ_stalkAt {X Y : Scheme.{u}} (f : X ⟶ Y) (a : X) (b : Y)
    (h : f a = b) :
    Y.presheaf.germ ⊤ b trivial ≫ stalkAt f a b h =
      f.appTop ≫ X.presheaf.germ ⊤ a trivial := by
  subst b
  rw [stalkAt_self]
  exact f.germ_stalkMap ⊤ a trivial

/-- The germ of the global section specified by an element of an affine ring. -/
private abbrev affineGerm (R : CommRingCat.{u}) (a : Spec R) :
    R ⟶ (Spec R).presheaf.stalk a :=
  (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ a trivial

@[reassoc]
private theorem affineGerm_naturality {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (b : Spec S) (a : Spec R) (h : Spec.map φ b = a) :
    affineGerm R a ≫ stalkAt (Spec.map φ) b a h = φ ≫ affineGerm S b := by
  simp only [affineGerm, Category.assoc, germ_stalkAt, Scheme.ΓSpecIso_inv_naturality_assoc]

private theorem affineGerm_stalkIso (R : CommRingCat.{u}) (a : PrimeSpectrum R) :
    affineGerm R a ≫ (Spec.stalkIso R a).hom =
      CommRingCat.ofHom (algebraMap R (Localization.AtPrime a.asIdeal)) := by
  simp [affineGerm]

/-- The structure map on germs at a point over an affine base. -/
private abbrev baseGerm {X : Scheme.{u}} {R : CommRingCat.{u}} (q : X ⟶ Spec R)
    (a : X) : R ⟶ X.presheaf.stalk a :=
  (Scheme.ΓSpecIso R).inv ≫ q.appTop ≫ X.presheaf.germ ⊤ a trivial

@[reassoc]
private theorem baseGerm_comp {X Y : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Y) (q : Y ⟶ Spec R) (a : X) (b : Y) (h : f a = b) :
    baseGerm q b ≫ stalkAt f a b h = baseGerm (f ≫ q) a := by
  simp only [baseGerm, Category.assoc, germ_stalkAt]
  rfl

private theorem evalZero_origin (k : Type u) [Field k] (a : Spec (CommRingCat.of k)) :
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : k)).toRingHom) a = origin k := by
  apply PrimeSpectrum.ext
  ext v
  have ha : a.asIdeal = ⊥ := @Ideal.eq_bot_of_prime k _ a.asIdeal a.isPrime
  change (Polynomial.aeval (0 : k) v ∈ a.asIdeal) ↔
    v ∈ Ideal.span ({Polynomial.X} : Set (Polynomial k))
  rw [ha, Ideal.mem_bot, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.aeval_def]
  exact Iff.rfl

/-- The localized chart diagram determines the pullback of the infinity parameter. -/
theorem normalizedInfinityStalk :
    Specs.SchemeFoundations.ArtinSchreierInfinityStalk.normalizedInfinityStalk.{u} := by
  intro k _ _ p hp _ Y q _ j _ f hjq hfq d B η tB u hdiag o x A t
  let _ := pointAlgebra q x
  let R := CommRingCat.of (Polynomial k)
  let S := CommRingCat.of k
  let T := CommRingCat.of B
  let ε : Polynomial k →ₐ[k] k := Polynomial.aeval 0
  let s : Spec S ⟶ Spec R := Spec.map (CommRingCat.ofHom ε.toRingHom)
  let φ : R ⟶ T := CommRingCat.ofHom (Polynomial.aeval u).toRingHom
  let κ : Spec S := IsLocalRing.closedPoint k
  have hs : s κ = o := evalZero_origin k κ
  have hsSection : (s ≫ j) ≫ q = 𝟙 (Spec S) := by
    rw [Category.assoc, hjq]
    change Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    ext c : 2
    exact ε.commutes c
  have hxClosed : IsClosed ({x} : Set Y) := by
    have : IsClosedImmersion (s ≫ j) := isClosedImmersion_of_comp_eq_id q _ hsSection
    have hrange : Set.range (s ≫ j) = {x} := by
      rw [Set.range_eq_singleton]
      intro a
      rw [Subsingleton.elim a κ, Scheme.Hom.comp_apply, hs]
    rw [← hrange]
    exact (s ≫ j).isClosedEmbedding.isClosed_range
  have hd : IsUnit (ε d) := by
    have hp' : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
    simpa only [d, map_sub, map_one, map_pow, ε, Polynomial.aeval_X, zero_pow hp', sub_zero]
      using (isUnit_one : IsUnit (1 : k))
  let χ : B →ₐ[k] k := IsLocalization.Away.liftAlgHom d hd
  let r : Spec S ⟶ Spec T := Spec.map (CommRingCat.ofHom χ.toRingHom)
  let z : Spec T := r κ
  have hrη : r ≫ η = s := by
    change Spec.map (CommRingCat.ofHom χ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) B)) = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact congrArg (fun e : Polynomial k →+* k => CommRingCat.ofHom e)
      (IsLocalization.Away.lift_comp d hd)
  have hχt : χ tB = 0 :=
    (IsLocalization.Away.lift_eq d hd Polynomial.X).trans (Polynomial.aeval_X 0)
  have hrφ : r ≫ Spec.map φ = s := by
    have hEval : χ.comp (Polynomial.aeval u) = ε := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, u, map_mul, map_pow, hχt,
        zero_pow hp.out.ne_zero, zero_mul, ε]
    change Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ Spec.map φ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact congrArg (fun e : Polynomial k →ₐ[k] k => CommRingCat.ofHom e.toRingHom) hEval
  have hη : η z = o := by
    change η (r κ) = _
    rw [← Scheme.Hom.comp_apply, hrη, hs]
  have hφ : Spec.map φ z = o := by
    change Spec.map φ (r κ) = _
    rw [← Scheme.Hom.comp_apply, hrφ, hs]
  have hηj : (η ≫ j) z = x := by rw [Scheme.Hom.comp_apply, hη]
  have h : f x = x := by
    have he := congrArg (fun m : Spec T ⟶ Y => m z) hdiag
    change f (j (η z)) = j (Spec.map φ z) at he
    simpa only [hη, hφ] using he

  let aIso := Spec.stalkIso R o
  let iIso : Y.presheaf.stalk x ≅ CommRingCat.of A := asIso (j.stalkMap o) ≪≫ aIso
  have hi : baseGerm q x ≫ iIso.hom = CommRingCat.ofHom (algebraMap k A) := calc
    _ = baseGerm (j ≫ q) o ≫ aIso.hom := by
      change baseGerm q x ≫ j.stalkMap o ≫ aIso.hom = _
      rw [← Category.assoc]
      exact congrArg (fun m : S ⟶ (Spec R).presheaf.stalk o => m ≫ aIso.hom)
        (by simpa only [stalkAt_self] using baseGerm_comp j q o (j o) rfl)
    _ = CommRingCat.ofHom Polynomial.C ≫ (affineGerm R o ≫ aIso.hom) := by
      rw [hjq]
      simp only [baseGerm, affineGerm, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc]
      rfl
    _ = _ := by
      have ha := affineGerm_stalkIso R o
      have ha' := congrArg (fun m : R ⟶ CommRingCat.of A => CommRingCat.ofHom Polynomial.C ≫ m) ha
      exact ha'.trans rfl
  let i : StalkRing x ≃ₐ[k] A := AlgEquiv.ofRingEquiv
    (f := iIso.commRingCatIsoToRingEquiv)
    (fun c => congrArg (fun m : S ⟶ CommRingCat.of A => m c) hi)
  let F := stalkAt f x x h
  have hF : baseGerm q x ≫ F = baseGerm q x := (baseGerm_comp f q x x h).trans (by rw [hfq])
  let fAlg : StalkRing x →ₐ[k] StalkRing x :=
    { __ := F.hom
      commutes' := fun c => congrArg (fun m : S ⟶ Y.presheaf.stalk x => m c) hF }
  let g : A →ₐ[k] A := i.toAlgHom.comp (fAlg.comp i.symm.toAlgHom)
  refine ⟨hxClosed, h, i, g, fun _ => rfl, ?_, ?_⟩
  · intro v
    change i (fAlg v) = g (i v)
    simp [g]

  let aMap := stalkAt η z o hη
  let bMap := stalkAt (Spec.map φ) z o hφ
  have hdiagram : F ≫ j.stalkMap o ≫ aMap = j.stalkMap o ≫ bMap := calc
    _ = stalkAt ((η ≫ j) ≫ f) z x
        ((Scheme.Hom.comp_apply _ _ _).trans ((congrArg f hηj).trans h)) := by
      rw [stalkAt_comp (η ≫ j) f z x x hηj h, stalkAt_comp η j z o x hη rfl,
        stalkAt_self]
    _ = stalkAt (Spec.map φ ≫ j) z x
        ((Scheme.Hom.comp_apply _ _ _).trans (congrArg j hφ)) :=
      stalkAt_congr hdiag z x _ _
    _ = _ := by rw [stalkAt_comp (Spec.map φ) j z o x hφ rfl, stalkAt_self]

  let ℓ := aIso.inv ≫ aMap
  have : IsIso (η.stalkMap z) := by dsimp [η]; infer_instance
  have : IsIso ℓ := by dsimp [ℓ, aMap]; infer_instance
  have ht : aIso.inv t = affineGerm R o Polynomial.X :=
    congrArg (fun m : R ⟶ (Spec R).presheaf.stalk o => m Polynomial.X)
      (Spec.algebraMap_stalkIso_inv (R := R) (x := o))
  have hiAt (v : StalkRing x) : aIso.inv (i v) = j.stalkMap o v := by
    change aIso.inv (aIso.hom (j.stalkMap o v)) = _
    simp
  have hℓt : ℓ t = affineGerm T z tB := calc
    _ = aMap (affineGerm R o Polynomial.X) := by change aMap (aIso.inv t) = _; rw [ht]
    _ = _ := congrArg (fun m : R ⟶ (Spec T).presheaf.stalk z => m Polynomial.X)
      (affineGerm_naturality _ z o hη)
  have hℓg : ℓ (g t) = affineGerm T z u := calc
    _ = aMap (j.stalkMap o (F (i.symm t))) := by
      change aMap (aIso.inv (i (F (i.symm t)))) = _
      rw [hiAt]
    _ = bMap (j.stalkMap o (i.symm t)) :=
      congrArg (fun m : Y.presheaf.stalk x ⟶ (Spec T).presheaf.stalk z => m (i.symm t))
        hdiagram
    _ = bMap (affineGerm R o Polynomial.X) := by
      rw [← hiAt, i.apply_symm_apply, ht]
    _ = _ := by
      have he := congrArg (fun m : R ⟶ (Spec T).presheaf.stalk z => m Polynomial.X)
        (affineGerm_naturality φ z o hφ)
      change bMap (affineGerm R o Polynomial.X) = affineGerm T z (φ Polynomial.X) at he
      have hX : φ Polynomial.X = u := Polynomial.aeval_X u
      rwa [hX] at he
  have hu : u * (1 - tB ^ (p - 1)) = tB ^ p := by
    have hdB : algebraMap (Polynomial k) B d = 1 - tB ^ (p - 1) := by
      simp only [d, map_sub, map_one, map_pow, tB]
    rw [← hdB]
    change (tB ^ p * IsLocalization.Away.invSelf d) * algebraMap (Polynomial k) B d = _
    rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf d), IsLocalization.Away.mul_invSelf,
      mul_one]
  apply (ConcreteCategory.bijective_of_isIso ℓ).injective
  rw [map_mul, map_sub, map_one, map_pow, map_pow, hℓg, hℓt]
  simpa only [map_mul, map_sub, map_one, map_pow] using congrArg (affineGerm T z) hu

end

end SchemeFoundations.ArtinSchreierInfinityStalk
