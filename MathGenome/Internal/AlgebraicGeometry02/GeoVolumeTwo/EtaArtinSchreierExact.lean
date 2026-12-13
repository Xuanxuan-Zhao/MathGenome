import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaArtinSchreierExact
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaKummer
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Algebra

open AlgebraicGeometry CategoryTheory Limits Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.QC GeoVolumeTwo.Etale.AS GeoVolumeTwo.Etale.Slice
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
namespace GeoVolumeTwo.EtaArtinSchreierExact
variable {X Y : Scheme.{u}} {l : ℕ}

lemma coeff_ext {A : AbSheaf X} {i j : coeff X l ⟶ A}
    (h : unitMap X l ≫ i.hom = unitMap X l ≫ j.hom) : i = j :=
  ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv
    (cyclicPre X l) A).injective h

lemma gen_ext {A : AddCommGrpCat.{u}} {i j : AddCommGrpCat.of (cyclicCoefficients X l) ⟶ A}
    (h : i (1 : cyclicCoefficients X l) = j (1 : cyclicCoefficients X l)) : i = j := by
  ext x
  obtain ⟨n,hn⟩ := ZMod.intCast_surjective x.down
  have hx : x = n • (1 : cyclicCoefficients X l) := by
    apply ULift.ext
    change x.down = n • (1 : ZMod l)
    rw [zsmul_eq_mul, mul_one, hn]
  rw [hx, map_zsmul, map_zsmul, h]

def terminalId (X : Scheme.{u}) : IsTerminal (identityObject X) := by
  apply IsTerminal.ofUniqueHom (fun U => MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial)
  intro U m
  apply MorphismProperty.Over.Hom.ext
  simpa [identityObject] using MorphismProperty.Over.w m

lemma isoCriterion {c : continuousChange.{u}} (a : Adjoints AddCommGrpCat.{u} c)
    (f : Y ⟶ X) (e : (inverseImage AddCommGrpCat f).obj (coeff X l) ⟶ coeff Y l)
    (he : unitMap X l ≫ ((a f).homEquiv _ _ e).hom =
        Functor.whiskerLeft (change f).op (unitMap Y l)) : IsIso e := by
  apply isIso_of_coyoneda_map_bijective
  intro T
  let A := AddCommGrpCat.of (cyclicCoefficients X l)
  let L := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} (terminalId X)
  let R := constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u}
    ((terminalId Y).ofIso (overIdentity f).symm)
  let b := ((a f).homEquiv (coeff X l) T).trans (L.homEquiv A _)
  suffices (fun x : coeff Y l ⟶ T => e ≫ x) = (R.homEquiv A T).trans b.symm by
    rw [this]
    exact Equiv.bijective _
  funext x
  apply b.injective
  change b (e ≫ x) = b (b.symm ((R.homEquiv A T) x))
  rw [Equiv.apply_symm_apply]
  unfold b
  rw [Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
  have w := NatTrans.congr_app he (op (identityObject X))
  let U := op (identityObject X)
  let q := x.hom.app ((change f).op.obj U)
  change (𝟙 A ≫ (unitMap X l).app U) ≫
    (((a f).homEquiv _ _ e).hom.app U ≫ q) =
    (𝟙 A ≫ (unitMap Y l).app ((change f).op.obj U)) ≫ q
  rw [Category.id_comp, Category.id_comp, ← Category.assoc]
  exact congrArg (fun r => r ≫ q) w

theorem compatibility : Specs.GeoVolumeTwo.EtaArtinSchreierExact.compatibility.{u} := by
  intro c a X Y f l _ h g i j hi hj r hr
  let B := (direct AddCommGrpCat c f).obj (coeff Y l)
  let v : cyclicPre X l ⟶ B.obj := Functor.whiskerLeft (change f).op (unitMap Y l)
  let b := (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv
    (cyclicPre X l) B
  let e := ((a f).homEquiv (coeff X l) (coeff Y l)).symm (b.symm v)
  have he : unitMap X l ≫ ((a f).homEquiv _ _ e).hom = v := by
    unfold e
    rw [Equiv.apply_symm_apply]
    exact b.apply_symm_apply v
  have := isoCriterion (c := c) a f e he
  refine ⟨asIso e, he, ?_⟩
  apply ((a f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right]
  apply coeff_ext
  change unitMap X l ≫ i.hom ≫ r.hom = unitMap X l ≫ ((a f).homEquiv _ _ e).hom ≫ _
  rw [← Category.assoc, ← Category.assoc, he]
  apply NatTrans.ext
  funext U
  apply gen_ext (X := X) (l := l)
  change r.hom.app (op U.unop) (i.hom.app _ _) = j.hom.app (op ((change f).obj U.unop)) _
  rw [hr]
  let φ := (pullback.fst U.unop.hom f).appTop.hom
  exact (congrArg φ (hi U.unop)).trans ((map_one φ).trans (hj ((change f).obj U.unop)).symm)

section
open Polynomial
lemma adjoinSolution {R : Type u} [CommRing R] (a : R) (hl : l.Prime) (hz : (l : R) = 0) :
    ∃ (S : Type u) (_ : CommRing S) (i : R →+* S) (b : S),
      RingHom.Etale i ∧ Function.Surjective (PrimeSpectrum.comap i) ∧ b ^ l - b = i a := by
  let P := Polynomial.X ^ l - (Polynomial.X + C a)
  have hd : (Polynomial.X + C a).degree < (l : WithBot ℕ) :=
    lt_of_le_of_lt ((degree_add_le _ _).trans (max_le degree_X_le (degree_C_le.trans zero_le_one)))
      (by exact_mod_cast hl.one_lt)
  have hm : P.Monic := monic_X_pow_sub hd
  let S := AdjoinRoot P
  let b := AdjoinRoot.root P
  let i := algebraMap R S
  refine ⟨S, inferInstance, i, b, ?_, ?_, ?_⟩
  · let D : StandardEtalePair R := {
      f := P
      monic_f := hm
      g := derivative P
      cond := ⟨1,0,1,by simp⟩ }
    let t := AdjoinRoot.mk P (derivative P)
    have ht : IsUnit t := by
      have e : derivative P = -1 := by
        simp [P, derivative_X_pow, show (l : R[X]) = 0 by rw [← map_natCast C, hz, map_zero]]
      simp [t, e]
    let e : S ≃ₐ[S] Localization.Away t :=
      IsLocalization.atUnits _ (.powers t) (by rintro _ ⟨m,rfl⟩; exact ht.pow m)
    exact RingHom.etale_algebraMap.mpr
      (Algebra.Etale.of_equiv (D.equivAwayAdjoinRoot.trans (e.restrictScalars R).symm))
  · have : Module.Finite R S := hm.finite_adjoinRoot
    have : FaithfulSMul R S := by
      apply (faithfulSMul_iff_algebraMap_injective R S).mpr
      cases subsingleton_or_nontrivial R with
      | inl h => exact Function.injective_of_subsingleton _
      | inr h =>
        apply AdjoinRoot.of.injective_of_monic_of_degree_pos hm
        unfold P
        rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hd), degree_X_pow]
        exact_mod_cast hl.pos
    exact Algebra.IsIntegral.comap_surjective R S
  · apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    simpa [P, b, sub_eq_zero, i, S] using AdjoinRoot.eval₂_root P
end

lemma diff_apply {h : ok X} {t : sheaf X h ⟶ sheaf X h} (ht : AS.power l t)
    (U : X.Etale) (x : Γ(U.left, ⊤)) :
    (t - 𝟙 _).hom.app (op U) x = x ^ l - x := by
  exact congrArg (fun y : Γ(U.left, ⊤) => y - x) (ht U x)

lemma epiDiff {h : ok X} {t : sheaf X h ⟶ sheaf X h} (ht : AS.power l t)
    (hl : l.Prime) (hz : (l : Γ(X, ⊤)) = 0) : Epi (t - 𝟙 _) := by
  suffices Sheaf.IsLocallySurjective (t - 𝟙 _) by exact Sheaf.epi_of_isLocallySurjective _
  constructor
  intro U a
  have hzU : (l : Γ(U.left, ⊤)) = 0 := by rw [← map_natCast U.hom.appTop.hom, hz, map_zero]
  obtain ⟨S, inst, i, b, he, hs, hb⟩ := adjoinSolution (show Γ(U.left, ⊤) from a) hl hzU
  let p := Spec.map (CommRingCat.ofHom i)
  have : Etale p := HasRingHomProperty.Spec_iff (P := @Etale) |>.mpr he
  have : Surjective p := ⟨hs⟩
  let g := EtaGm.realize (RingHom.id Γ(U.left, ⊤))
  let q := pullback.snd p g
  let r := pullback.fst p g
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (q ≫ U.hom) (by infer_instance)
  let f : V ⟶ U := MorphismProperty.Over.homMk q rfl
  apply EtaKummer.cover
  intro x
  refine ⟨V, f, ?_, q.surjective x⟩
  let k := EtaGm.coord r
  have hk : k.comp i = q.appTop.hom := by
    rw [show k = EtaGm.coord r from rfl, ← EtaGm.coord_map]
    change EtaGm.coord (r ≫ p) = _
    rw [show r ≫ p = q ≫ g from pullback.condition]
    have hh : EtaGm.coord (q ≫ g) = q.appTop.hom.comp (EtaGm.coord g) := by
      unfold EtaGm.coord
      rw [Scheme.Hom.comp_appTop, ← Category.assoc]
      rfl
    rw [hh, show EtaGm.coord g = _ from EtaGm.coord_realize _]
    rfl
  refine ⟨k b, (diff_apply ht V (k b)).trans ?_⟩
  change k b ^ l - k b = q.appTop.hom a
  rw [← map_pow, ← map_sub, hb, ← hk]
  rfl

lemma equalNear (a b : Γ(X, ⊤)) (ha : a ^ l = a) (hb : b ^ l = b)
    (hz : (l : Γ(X, ⊤)) = 0) (x : X) (h : X.Γevaluation x a = X.Γevaluation x b) :
    ∃ U : X.Opens, x ∈ U ∧ U.ι.appTop a = U.ι.appTop b := by
  let s := (∑ j ∈ Finset.range l, a ^ j * b ^ (l - 1 - j)) - 1
  have eq : s * (a - b) = 0 := by
    unfold s
    rw [sub_mul, geom_sum₂_mul, ha, hb, one_mul, sub_self]
  let U := X.basicOpen s
  refine ⟨U, ?_, ?_⟩
  · apply (X.mem_basicOpen s x trivial).mpr
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    let φ := (X.Γevaluation x).hom
    change φ s ≠ 0
    have hh : φ a = φ b := h
    have hφ : (l : X.residueField x) = 0 := by rw [← map_natCast φ, hz, map_zero]
    unfold s
    rw [map_sub, RingHom.map_geom_sum₂, hh, geom_sum₂_self, hφ, zero_mul, map_one]
    simp
  · have hs : IsUnit (U.ι.appTop.hom s) := by
      have e : U.ι.appTop = X.presheaf.map (homOfLE (X.basicOpen_le s)).op ≫ U.topIso.inv := by
        rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv, ← Functor.map_comp]
        congr 1
      rw [e]
      exact (X.toRingedSpace.isUnit_res_basicOpen s).map U.topIso.inv.hom
    change U.ι.appTop.hom a = U.ι.appTop.hom b
    apply sub_eq_zero.mp
    apply hs.mul_right_inj.mp
    rw [mul_zero, ← map_sub, ← map_mul, eq, map_zero]

def scalar (φ : ZMod l →+* Γ(X, ⊤)) (U : X.Etale) :=
  U.hom.appTop.hom.comp φ

def constants (φ : ZMod l →+* Γ(X, ⊤)) : cyclicPre X l ⟶ O X where
  app U := AddCommGrpCat.ofHom
    ((scalar φ U.unop).comp ULift.ringEquiv.toRingHom).toAddMonoidHom
  naturality := by
    intro U V f
    apply gen_ext (X := X) (l := l)
    change scalar φ V.unop 1 = f.unop.left.appTop.hom (scalar φ U.unop 1)
    rw [map_one, map_one, map_one]

lemma fixedNear [Fact l.Prime] (φ : ZMod l →+* Γ(X, ⊤))
    (a : Γ(X, ⊤)) (ha : a ^ l = a) (x : X) :
    ∃ (c : ZMod l) (U : X.Opens), x ∈ U ∧ U.ι.appTop (φ c) = U.ι.appTop a := by
  let i := (X.Γevaluation x).hom
  have : CharP (X.residueField x) l := charP_of_injective_ringHom (i.comp φ).injective l
  have h : i a ∈ (⊥ : Subfield (X.residueField x)) :=
    (Subfield.mem_bot_iff_pow_eq_self _ l).mpr (by rw [← map_pow, ha])
  obtain ⟨n,hn⟩ := (mem_bot_iff_intCast l _).mp h
  refine ⟨n, equalNear _ _ ?_ ha ?_ x ?_⟩
  · rw [← map_pow, ZMod.pow_card]
  · rw [← map_natCast φ, CharP.cast_eq_zero (ZMod l) l, map_zero]
  · change i (φ n) = i a
    rw [map_intCast, map_intCast, hn]

lemma localEquivalence [Fact l.Prime] (φ : ZMod l →+* Γ(X, ⊤))
    {h : ok X} {t : sheaf X h ⟶ sheaf X h} (ht : AS.power l t)
    {K : AbSheaf X} (m : K ⟶ sheaf X h) [Mono m] (hm : m ≫ (t - 𝟙 _) = 0)
    (v : cyclicPre X l ⟶ K.obj) (hv : v ≫ m.hom = constants φ) :
    X.smallEtaleTopology.W v := by
  have eval (U : X.Etale) (c : cyclicCoefficients X l) :
      m.hom.app (op U) (v.app (op U) c) = scalar φ U c.down :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hv (op U)) c
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  constructor
  · constructor
    intro U a b hab
    apply EtaKummer.cover
    intro x
    let i := (U.unop.left.Γevaluation x).hom
    have he : a = b := by
      apply ULift.ext
      apply (i.comp (scalar φ U.unop)).injective
      exact congrArg i ((eval U.unop a).symm.trans
        ((congrArg (m.hom.app U) hab).trans (eval U.unop b)))
    subst b
    exact ⟨_, 𝟙 U.unop, rfl, x, rfl⟩
  · constructor
    intro U a
    apply EtaKummer.cover
    intro x
    let b : Γ(U.left, ⊤) := m.hom.app (op U) a
    have hb : b ^ l = b := by
      apply sub_eq_zero.mp
      exact (diff_apply ht U b).symm.trans
        (congrArg (fun z : K ⟶ sheaf X h => z.hom.app (op U) a) hm)
    obtain ⟨c,W,hx,hw⟩ := fixedNear (scalar φ U) b hb x
    let V : X.Etale := MorphismProperty.Over.mk ⊤ (W.ι ≫ U.hom) (by infer_instance)
    let f : V ⟶ U := MorphismProperty.Over.homMk W.ι rfl
    let d : cyclicCoefficients X l := ⟨c⟩
    refine ⟨V, f, ⟨d, ?_⟩, ⟨x,hx⟩, rfl⟩
    let E := ev.{u} X.smallEtaleTopology V
    apply (AddCommGrpCat.mono_iff_injective (E.map m)).mp (E.map_mono m)
    have e : (O X).map f.op (m.hom.app (op U) (v.app (op U) d)) =
        (O X).map f.op (m.hom.app (op U) a) := by
      rw [eval]
      exact hw
    have nat (z : K.obj.obj (op U)) :
        m.hom.app (op V) (K.obj.map f.op z) = (O X).map f.op (m.hom.app (op U) z) :=
      ConcreteCategory.congr_hom (m.hom.naturality f.op) z
    exact (congrArg (m.hom.app (op V)) (ConcreteCategory.congr_hom (v.naturality f.op) d)).trans
      ((nat _).trans (e.trans (nat _).symm))

lemma kernelOfConstants [Fact l.Prime] (φ : ZMod l →+* Γ(X, ⊤))
    {h : ok X} {t : sheaf X h ⟶ sheaf X h} (ht : AS.power l t)
    (i : coeff X l ⟶ sheaf X h) (hi : unitMap X l ≫ i.hom = constants φ) :
    ∃ w : i ≫ (t - 𝟙 _) = 0, Nonempty (IsLimit (KernelFork.ofι i w)) := by
  let d := t - 𝟙 _
  have w : i ≫ d = 0 := by
    apply coeff_ext
    change unitMap X l ≫ i.hom ≫ d.hom = unitMap X l ≫ 0
    rw [← Category.assoc, hi, comp_zero]
    ext U c
    refine (diff_apply ht U.unop (scalar φ U.unop c.down)).trans ?_
    change scalar φ U.unop c.down ^ l - scalar φ U.unop c.down = 0
    rw [← map_pow, ZMod.pow_card, sub_self]
  let k := kernel.lift d i w
  let v := unitMap X l ≫ k.hom
  have hv : v ≫ (kernel.ι d).hom = constants φ := by
    unfold v
    rw [Category.assoc]
    change unitMap X l ≫ (k ≫ kernel.ι d).hom = _
    rw [show k ≫ kernel.ι d = i from kernel.lift_ι _ _ _, hi]
  have hw := localEquivalence φ ht (kernel.ι d) (kernel.condition d) v hv
  have hi' := (X.smallEtaleTopology.W_iff v).mp hw
  let adj := sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}
  have hk : IsIso k := by
    have he : k = (adj.homEquiv (cyclicPre X l) (kernel d)).symm v :=
      ((adj.homEquiv _ _).symm_apply_apply k).symm
    rw [he, Adjunction.homEquiv_counit]
    unfold adj
    infer_instance
  refine ⟨w, ⟨IsLimit.ofIsoLimit (kernelIsKernel d) (Fork.ext (asIso k).symm ?_)⟩⟩
  change inv k ≫ i = kernel.ι d
  rw [IsIso.inv_comp_eq]
  exact (kernel.lift_ι _ _ _).symm

theorem exactSequence : Specs.GeoVolumeTwo.EtaArtinSchreierExact.exactSequence.{u} := by
  intro k _ l hl _ X p h
  have : Fact l.Prime := ⟨hl⟩
  let φ := (EtaGm.coord p).comp (ZMod.castHom (dvd_refl l) k)
  let i := ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv
    (cyclicPre X l) (sheaf X h)).symm (constants φ)
  have hi : unitMap X l ≫ i.hom = constants φ :=
    (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).homEquiv
      (cyclicPre X l) (sheaf X h) |>.apply_symm_apply _
  refine ⟨i, ?_, fun t ht => ⟨epiDiff ht hl ?_, kernelOfConstants φ ht i hi⟩⟩
  · intro U
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hi (op U))
      (1 : cyclicCoefficients X l)).trans (map_one (scalar φ U))
  · rw [← map_natCast φ, CharP.cast_eq_zero (ZMod l) l, map_zero]

end GeoVolumeTwo.EtaArtinSchreierExact
