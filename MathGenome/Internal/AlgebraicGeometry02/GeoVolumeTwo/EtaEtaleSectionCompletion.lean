import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaEtaleSectionCompletion
import Mathlib.RingTheory.MvPowerSeries.Equiv

open AdicCompletion
universe u
noncomputable section
namespace GeoVolumeTwo
namespace EtaEtaleSectionCompletion

variable {P B T : Type u} [CommRing P] [CommRing B] [CommRing T]

private lemma pow_le_comap (f : P →+* B) {J : Ideal P} {I : Ideal B}
    (h : J ≤ I.comap f) (n : ℕ) : J ^ n ≤ (I ^ n).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h) _

private lemma nil_ker (f : B →+* T) {I : Ideal B} {n : ℕ}
    (h : I = RingHom.ker f ^ n) (hle : I ≤ RingHom.ker f) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.lift I f hle)) := by
  refine ⟨n, ?_⟩
  rw [Ideal.ker_quotient_lift, ← Ideal.map_pow, ← h ]
  change _ = (⊥ : Ideal (B ⧸ I))
  rw [Ideal.map_eq_bot_iff_le_ker,
    Ideal.mk_ker]

/-- Formal étaleness identifies the thickenings of a common quotient. -/
private lemma levels [Algebra P B] [Algebra.Etale P B]
    (r : B →+* T) (hs : Function.Surjective (r.comp (algebraMap P B)))
    (n : ℕ) (J : Ideal P) (I : Ideal B)
    (hJ : J = RingHom.ker (r.comp (algebraMap P B)) ^ n)
    (hI : I = RingHom.ker r ^ n) :
    ∃ e : (P ⧸ J) ≃ₐ[P] (B ⧸ I), ∀ p, e (Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk I (algebraMap P B p) := by
  let g := Algebra.ofId P B
  have hji : J ≤ I.comap g := by
    rw [hJ, hI]
    exact pow_le_comap (I := RingHom.ker r) (algebraMap P B) le_rfl n
  let q := Ideal.quotientMapₐ I g hji
  refine ⟨AlgEquiv.ofBijective q ?_, fun p => rfl⟩
  by_cases hn : n = 0
  · subst n
    simp only [pow_zero] at hJ hI
    subst J I
    have : Subsingleton (P ⧸ (1 : Ideal P)) := (Ideal.Quotient.subsingleton_iff).mpr (by simp)
    have : Subsingleton (B ⧸ (1 : Ideal B)) := (Ideal.Quotient.subsingleton_iff).mpr (by simp)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  let t := r.comp (algebraMap P B)
  let := t.toAlgebra
  let a : P →ₐ[P] T := Algebra.ofId _ _
  let b : B →ₐ[P] T := ⟨r, fun _ => rfl⟩
  have hj : J ≤ RingHom.ker t := hJ ▸ Ideal.pow_le_self hn
  have hi : I ≤ RingHom.ker r := hI ▸ Ideal.pow_le_self hn
  let u := Ideal.Quotient.liftₐ J a (fun x hx => hj hx)
  let v := Ideal.Quotient.lift I r hi
  have hu : Function.Surjective u := fun y => by
    obtain ⟨p,hp⟩ := hs y
    exact ⟨Ideal.Quotient.mk J p, hp⟩
  have hnil : IsNilpotent (RingHom.ker u.toRingHom) := nil_ker t hJ hj
  let l := Algebra.FormallySmooth.liftOfSurjective b u hu hnil
  have hl (x : B) : u (l x) = r x :=
    Algebra.FormallySmooth.liftOfSurjective_apply b u hu hnil x
  have hq (x : P ⧸ J) : v (q x) = u x := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have he : q.comp l = Ideal.Quotient.mkₐ P I :=
    Algebra.FormallyUnramified.ext' v (nil_ker r hI hi) _ _ fun x =>
      (hq (l x)).trans (hl x)
  have hk : RingHom.ker r ≤ (RingHom.ker u.toRingHom).comap l.toRingHom :=
    fun x hx => (hl x).trans hx
  have hu0 : RingHom.ker u.toRingHom ^ n = ⊥ := by
    change RingHom.ker (Ideal.Quotient.lift J t hj) ^ n = ⊥
    rw [Ideal.ker_quotient_lift, ← Ideal.map_pow, ← hJ, Ideal.map_eq_bot_iff_le_ker,
      Ideal.mk_ker]
  have hk' := pow_le_comap _ hk n
  rw [hu0, ← hI] at hk'
  let w := Ideal.Quotient.liftₐ I l (fun x hx => show l x = 0 from hk' hx)
  constructor
  · have hw : Function.LeftInverse w q := by
      intro x
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact l.commutes p
    exact hw.injective
  · intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨l x, AlgHom.congr_fun he x⟩

variable {D : Type u} [CommRing D] [Algebra D P] [Algebra D B]

private abbrev levelIdeal (J : Ideal P) (n : ℕ) : Ideal P := J ^ n • ⊤

private lemma completion (r : B →ₐ[D] D) (g : P →ₐ[D] B) (hg : g.toRingHom.Etale)
    (J : Ideal P) (hJ : J = RingHom.ker (r.toRingHom.comp g.toRingHom)) :
    ∃ e : AdicCompletion J P ≃ₐ[D] AdicCompletion (RingHom.ker r) B,
      ∀ (x : AdicCompletion J P) (p : P) (n : ℕ),
        x.val n = Ideal.Quotient.mk (levelIdeal J n) p →
        (e x).val n = Ideal.Quotient.mk (levelIdeal (RingHom.ker r) n) (g p) := by
  let := g.toRingHom.toAlgebra
  have : Algebra.Etale P B := hg
  let I := RingHom.ker r
  have hs : Function.Surjective (r.toRingHom.comp (algebraMap P B)) := by
    intro d
    refine ⟨algebraMap D P d, ?_⟩
    change r (g _) = d
    rw [g.commutes, r.commutes]
    rfl
  choose e he using fun n => levels r.toRingHom hs n (levelIdeal J n) (levelIdeal I n)
    (by rw [levelIdeal, smul_eq_mul, Ideal.mul_top, hJ]; rfl)
    (by rw [levelIdeal, smul_eq_mul, Ideal.mul_top]; rfl)
  have compat {m n : ℕ} (h : m ≤ n) (z : P ⧸ levelIdeal J n) :
      transitionMap I B h (e n z) = e m (transitionMap J P h z) := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [he, transitionMap_ideal_mk, transitionMap_ideal_mk, he]
  let f : AdicCompletion J P → AdicCompletion I B := fun x =>
    ⟨fun n => e n (x.val n), fun h => (compat h _).trans (congrArg _ (x.property h))⟩
  let l : AdicCompletion I B → AdicCompletion J P := fun y =>
    ⟨fun n => (e n).symm (y.val n), by
      intro m n h
      apply (e m).injective
      rw [← compat, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, y.property h]⟩
  let E : AdicCompletion J P ≃ₐ[D] AdicCompletion I B :=
    { toFun := f
      invFun := l
      left_inv := fun x => Subtype.ext (funext fun n => (e n).symm_apply_apply _)
      right_inv := fun x => Subtype.ext (funext fun n => (e n).apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (funext fun n => map_mul (e n) (x.val n) (y.val n))
      map_add' := fun x y => Subtype.ext (funext fun n => map_add (e n) (x.val n) (y.val n))
      commutes' := fun d => Subtype.ext (funext fun n =>
        (he n (algebraMap D P d)).trans (congrArg (Ideal.Quotient.mk _) (g.commutes d))) }
  exact ⟨E, fun x p n h => (congrArg (e n) h).trans (he n p)⟩

private lemma origin (r : B →ₐ[D] D) (g : MvPolynomial Unit D →ₐ[D] B)
    (hx : r (g (MvPolynomial.X ())) = 0) :
    r.toRingHom.comp g.toRingHom = MvPolynomial.constantCoeff := by
  apply MvPolynomial.ringHom_ext
  · intro d
    change r (g (algebraMap D _ d)) = _
    rw [g.commutes, r.commutes, MvPolynomial.constantCoeff_C]
    rfl
  · rintro ⟨⟩
    rw [RingHom.comp_apply, MvPolynomial.constantCoeff_X]
    exact hx

private lemma originIdeal :
    MvPolynomial.idealOfVars Unit D =
    RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial Unit D →+* D) := by
  ext p
  rw [← pow_one (MvPolynomial.idealOfVars Unit D), MvPolynomial.mem_pow_idealOfVars_iff',
    RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
  simp [Finsupp.degree_eq_zero_iff]

end EtaEtaleSectionCompletion

open EtaEtaleSectionCompletion
theorem etaEtaleSectionCompletion :
  ∀ {D B : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    [CommRing B] [Algebra D B] [IsNoetherianRing B]
    (r : B →ₐ[D] D) (g : MvPolynomial Unit D →ₐ[D] B),
    g.toRingHom.Etale → r (g (MvPolynomial.X ())) = 0 →
    ∃ e : AdicCompletion (RingHom.ker r) B ≃ₐ[D] PowerSeries D,
      PowerSeries.constantCoeff.comp (e.toRingEquiv.toRingHom.comp (algebraMap B _)) =
        r.toRingHom := by
  intro D B _ _ _ _ _ _ r g hg hx
  have ho := origin r g hx
  obtain ⟨e,he⟩ := completion r g hg (MvPolynomial.idealOfVars Unit D)
    (by rw [ho, originIdeal])
  let a := (MvPowerSeries.toAdicCompletionAlgEquiv Unit D).restrictScalars D
  refine ⟨e.symm.trans a.symm, RingHom.ext fun b => ?_⟩
  let y := algebraMap B (AdicCompletion (RingHom.ker r) B) b
  let s := a.symm (e.symm y)
  change MvPowerSeries.constantCoeff s = r b
  let p := MvPowerSeries.truncTotal 1 s
  have h := he (a s) p 1 MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal
  have hy : e (a s) = y := by simp [s]
  rw [hy] at h
  change Ideal.Quotient.mk (levelIdeal (RingHom.ker r) 1) b =
    Ideal.Quotient.mk _ (g p) at h
  rw [Ideal.Quotient.eq, levelIdeal, pow_one, smul_eq_mul, Ideal.mul_top,
    RingHom.mem_ker, map_sub, sub_eq_zero] at h
  have hp : r (g p) = p.constantCoeff := RingHom.congr_fun ho p
  rw [h, hp]
  simp [p, MvPowerSeries.constantCoeff_truncTotal_eq_ite]

end GeoVolumeTwo
