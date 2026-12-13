import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaKummer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaGm

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaKummer
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

theorem compatibility : Specs.GeoVolumeTwo.EtaKummer.compatibility.{u} := by
  intro d c a X Y f n
  constructor <;> apply (a f).homEquiv _ _ |>.injective <;>
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] <;>
    simp only [
      rootsPull, Equiv.apply_symm_apply]
  · rfl
  · ext U x
    exact map_nsmul (resRoot 0 (pullback.fst U.unop.hom f)) n x

variable {X : Scheme.{u}} {d : rootsDescent.{u}} {n : ℕ}

lemma root_ext {T : Scheme.{u}} {x y : Roots n T}
    (h : x.toMul.val.val = y.toMul.val.val) : x = y :=
  Additive.toMul.injective (Subtype.ext (Units.ext h))

lemma kernelEq (d : rootsDescent.{u}) (X : Scheme.{u}) (n : ℕ) :
    kummerIn d X n ≫ kummerPower d X n = 0 := by
  ext U x
  apply root_ext
  change (x.toMul.val.val ^ n) = 1
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp x.toMul.property]
  rfl

def liftRoot {W : AbSheaf X} (g : W ⟶ Gm d X) (h : g ≫ kummerPower d X n = 0) :
    W ⟶ rootsSheaf d X n where
  hom := {
    app U := AddCommGrpCat.ofHom {
      toFun x := Additive.ofMul ⟨(g.hom.app U x).toMul.val, by
        rw [mem_rootsOfUnity]
        exact congrArg (fun z : Roots 0 U.unop.left => z.toMul.val)
          (congrArg (fun f : W ⟶ Gm d X => f.hom.app U x) h)⟩
      map_zero' := by apply root_ext; simp
      map_add' := by intro x y; apply root_ext; simp; rfl }
    naturality := by
      intro U V f
      ext x
      apply root_ext
      exact congrArg (fun z : Roots 0 V.unop.left => z.toMul.val.val)
        (ConcreteCategory.congr_hom (g.hom.naturality f) x) }

def kernelLimit (d : rootsDescent.{u}) (X : Scheme.{u}) (n : ℕ) :
    IsLimit (KernelFork.ofι (kummerIn d X n) (kernelEq d X n)) := by
  refine KernelFork.IsLimit.ofι _ _ (fun g h => liftRoot g h) ?_ ?_
  · intro W g h
    ext U x
    rfl
  · intro W g h m hm
    ext U x
    apply root_ext
    exact congrArg (fun f : W ⟶ Gm d X => (f.hom.app U x).toMul.val.val) hm

lemma cover {U : X.Etale} {S : Sieve U}
    (h : ∀ x : U.left, ∃ (V : X.Etale) (f : V ⟶ U), S f ∧ x ∈ Set.range f.left) :
    S ∈ X.smallEtaleTopology U := by
  choose V f hf hx using h
  refine X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows V f) ?_ ?_
  · rwa [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, hx x⟩

section
open Polynomial
variable {R : Type u} [CommRing R]

lemma rootAlgebra (a : Rˣ) (hn : 0 < n) (hu : IsUnit (n : R)) :
    ∃ (S : Type u) (_ : CommRing S) (i : R →+* S) (b : Sˣ),
      RingHom.Etale i ∧ Function.Surjective (PrimeSpectrum.comap i) ∧ b.val ^ n = i a := by
  let p := Polynomial.X ^ n - C a.val
  have hm : p.Monic := monic_X_pow_sub_C _ hn.ne'
  let S := AdjoinRoot p
  let b := AdjoinRoot.root p
  let i := algebraMap R S
  have hb : b ^ n = i a := by
    simpa [p, b, sub_eq_zero, i, S] using AdjoinRoot.eval₂_root p
  have ub : IsUnit b := isUnit_of_dvd_unit (dvd_pow_self _ hn.ne')
    (hb.symm ▸ a.isUnit.map i)
  refine ⟨S, inferInstance, i, ub.unit, ?_, ?_, hb⟩
  · let P : StandardEtalePair R := {
      f := p
      monic_f := hm
      g := derivative p
      cond := ⟨1,0,1,by simp⟩ }
    let t := AdjoinRoot.mk p (derivative p)
    have ht : IsUnit t := by
      have e : t = (n : S) * b ^ (n-1) := by
        simp [t, p, derivative_X_pow, b, S]
      rw [e]
      exact (show IsUnit (n : S) by simpa using hu.map i).mul (ub.pow _)
    let e : S ≃ₐ[S] Localization.Away t :=
      IsLocalization.atUnits _ (.powers t) (by rintro _ ⟨m,rfl⟩; exact ht.pow m)
    apply RingHom.etale_algebraMap.mpr
    exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.restrictScalars R).symm)
  · have : Module.Finite R S := hm.finite_adjoinRoot
    have : FaithfulSMul R S := by
      apply (faithfulSMul_iff_algebraMap_injective R S).mpr
      cases subsingleton_or_nontrivial R with
      | inl h => exact Function.injective_of_subsingleton _
      | inr h =>
        exact AdjoinRoot.of.injective_of_monic_of_degree_pos hm
          (by unfold p; rw [degree_X_pow_sub_C hn]; exact_mod_cast hn)
    exact Algebra.IsIntegral.comap_surjective R S
end
lemma powerLocal (d : rootsDescent.{u}) (hn : 0 < n) (hu : IsUnit (n : Γ(X, ⊤))) :
    Sheaf.IsLocallySurjective (kummerPower d X n) := by
  constructor
  intro U a
  have hnU : IsUnit (n : Γ(U.left, ⊤)) := by
    rw [← map_natCast U.hom.appTop.hom]; exact hu.map _
  obtain ⟨S, inst, i, b, he, hs, hb⟩ := rootAlgebra a.toMul.val hn hnU
  let p := Spec.map (CommRingCat.ofHom i)
  have : Etale p := HasRingHomProperty.Spec_iff (P := @Etale) |>.mpr he
  have : Surjective p := ⟨hs⟩
  let g := EtaGm.realize (RingHom.id Γ(U.left, ⊤))
  let q := pullback.snd p g
  let l := pullback.fst p g
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (q ≫ U.hom) (by infer_instance)
  let f : V ⟶ U := MorphismProperty.Over.homMk q rfl
  apply cover
  intro x
  refine ⟨V, f, ?_, q.surjective x⟩
  let k := EtaGm.coord l
  have hk : k.comp i = q.appTop.hom := by
    rw [show k = EtaGm.coord l from rfl, ← EtaGm.coord_map]
    change EtaGm.coord (l ≫ p) = _
    rw [show l ≫ p = q ≫ g from pullback.condition]
    have hh : EtaGm.coord (q ≫ g) = q.appTop.hom.comp (EtaGm.coord g) := by
      unfold EtaGm.coord
      rw [Scheme.Hom.comp_appTop, ← Category.assoc]
      rfl
    rw [hh, show EtaGm.coord g = _ from EtaGm.coord_realize _]
    rfl
  refine ⟨(EtaGm.unitsEquiv V.left).symm (Additive.ofMul (Units.map k.toMonoidHom b)), ?_⟩
  apply root_ext
  change k b.val ^ n = q.appTop.hom a.toMul.val.val
  rw [← map_pow, hb, ← hk]
  rfl

theorem exactSequence : Specs.GeoVolumeTwo.EtaKummer.exactSequence.{u} := by
  intro d X n hn hu
  have := powerLocal d hn hu
  exact ⟨Sheaf.epi_of_isLocallySurjective _, kernelEq d X n, ⟨kernelLimit d X n⟩⟩

section
variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] {ζ : R}

/-- No two powers coalesce under specialization away from n. -/
lemma primitiveMap [Nontrivial S] (i : R →+* S) (hn : 0 < n) (hu : IsUnit (n : R))
    (h : IsPrimitiveRoot ζ n) : IsPrimitiveRoot (i ζ) n := by
  refine IsPrimitiveRoot.mk_of_lt _ hn (by rw [← map_pow, h.pow_eq_one, map_one]) ?_
  intro m hm hmn he
  have eq : (∑ j ∈ Finset.range n, (ζ ^ m) ^ j) * (ζ ^ m - 1) = 0 := by
    rw [geom_sum_mul, ← pow_mul, mul_comm m, pow_mul, h.pow_eq_one, one_pow, sub_self]
  have e := (mul_eq_zero.mp eq).resolve_right
    (sub_ne_zero.mpr (h.pow_ne_one_of_pos_of_lt hm.ne' hmn))
  have en : (n : S) = 0 := by simpa [he] using congrArg i e
  exact (hu.map i).ne_zero (by rw [map_natCast, en])

def rootOf (x : Γ(X, ⊤)) (hn : 0 < n) (h : x ^ n = 1) : Roots n X :=
  let u : IsUnit x := isUnit_of_dvd_unit (dvd_pow_self _ hn.ne') (by rw [h]; exact isUnit_one)
  Additive.ofMul ⟨u.unit, (mem_rootsOfUnity _ _).mpr (Units.ext h)⟩

def powers (z : Roots n X) : cyclicPre X n ⟶ rootsPre X n where
  app U := AddCommGrpCat.ofHom
    ((LinearMap.toSpanSingleton (ZMod n) (Roots n U.unop.left)
      (resRoot n U.unop.hom z)).toAddMonoidHom.comp ULift.ringEquiv.toAddEquiv.toAddMonoidHom)
  naturality := by
    intro U V f
    ext x
    change x.down • resRoot n V.unop.hom z =
      resRoot n f.unop.left (x.down • resRoot n U.unop.hom z)
    rw [ZMod.map_smul]
    exact congrArg (fun y : Roots n V.unop.left => x.down • y)
      ((congrArg (fun g => resRoot n g z) (MorphismProperty.Over.w f.unop).symm).trans
        (resRoot_comp n f.unop.left U.unop.hom z))

lemma powers_eval [NeZero n] (z : Roots n X) (U : X.Etale) (a : ULift.{u} (ZMod n)) :
    ((powers z).app (op U) a).toMul.val.val =
      U.hom.appTop z.toMul.val.val ^ a.down.val := by
  change (a.down • resRoot n U.hom z).toMul.val.val = _
  conv_lhs => rw [← ZMod.natCast_zmod_val a.down, Nat.cast_smul_eq_nsmul]
  rfl
end


lemma agreeNear (a b : Roots n X) (hn : IsUnit (n : Γ(X, ⊤))) (x : X)
    (h : X.Γevaluation x a.toMul.val.val = X.Γevaluation x b.toMul.val.val) :
    ∃ U : X.Opens, x ∈ U ∧ resRoot n U.ι a = resRoot n U.ι b := by
  let A := a.toMul.val.val
  let B := b.toMul.val.val
  let s := ∑ j ∈ Finset.range n, A ^ j * B ^ (n - 1 - j)
  have eq : s * (A - B) = 0 := by
    unfold s; rw [geom_sum₂_mul]
    unfold A B
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      (mem_rootsOfUnity _ _).mp a.toMul.property, (mem_rootsOfUnity _ _).mp b.toMul.property,
      sub_self]
  let U := X.basicOpen s
  refine ⟨U, ?_, ?_⟩
  · apply (X.mem_basicOpen s x trivial).mpr
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    let i := (X.Γevaluation x).hom
    change i s ≠ 0
    have hh : i A = i B := h
    unfold s
    rw [RingHom.map_geom_sum₂, hh, geom_sum₂_self]
    exact ((show IsUnit (n : X.residueField x) by rw [← map_natCast i]; exact hn.map i).mul
      ((b.toMul.val.isUnit.map i).pow _)).ne_zero
  · have hs : IsUnit (U.ι.appTop.hom s) := by
      have e : U.ι.appTop = X.presheaf.map (homOfLE (X.basicOpen_le s)).op ≫ U.topIso.inv := by
        rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv, ← Functor.map_comp]
        congr 1
      rw [e]
      exact (X.toRingedSpace.isUnit_res_basicOpen s).map U.topIso.inv.hom
    apply root_ext
    change U.ι.appTop.hom A = U.ι.appTop.hom B
    apply sub_eq_zero.mp
    apply hs.mul_right_inj.mp
    rw [mul_zero, ← map_sub, ← map_mul, eq, map_zero]

def primitiveEverywhere (z : Roots n X) : Prop :=
  ∀ (U : X.Etale) (x : U.left),
    IsPrimitiveRoot (U.left.Γevaluation x (U.hom.appTop z.toMul.val.val)) n

lemma powersW [NeZero n] (z : Roots n X) (hn : IsUnit (n : Γ(X, ⊤)))
    (hz : primitiveEverywhere z) : X.smallEtaleTopology.W (powers z) := by
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  constructor
  · constructor
    intro U a b h
    apply cover
    intro x
    have eq := congrArg (fun t : Roots n U.unop.left => t.toMul.val.val) h
    change ((powers z).app (op U.unop) a).toMul.val.val =
      ((powers z).app (op U.unop) b).toMul.val.val at eq
    rw [powers_eval, powers_eval] at eq
    have e := congrArg (U.unop.left.Γevaluation x).hom eq
    rw [map_pow, map_pow] at e
    have hab : a = b := ULift.ext (ZMod.val_injective n
      ((hz U.unop x).pow_inj a.down.val_lt b.down.val_lt e))
    subst b
    exact ⟨_, 𝟙 U.unop, rfl, x, rfl⟩
  · constructor
    intro U a
    apply cover
    intro x
    let i := (U.left.Γevaluation x).hom
    have ha : i a.toMul.val.val ^ n = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp a.toMul.property]
      exact map_one i
    obtain ⟨m, hm, he⟩ := (hz U x).eq_pow_of_pow_eq_one ha
    let c : ULift.{u} (ZMod n) := ⟨m⟩
    have hc : i ((powers z).app (op U) c).toMul.val.val = i a.toMul.val.val := by
      rw [powers_eval, map_pow, show c.down.val = m from ZMod.val_natCast_of_lt hm]
      exact he
    have hu : IsUnit (n : Γ(U.left, ⊤)) := by
      rw [← map_natCast U.hom.appTop.hom]; exact hn.map _
    obtain ⟨W, hx, hw⟩ := agreeNear ((powers z).app (op U) c) a hu x hc
    let V : X.Etale := MorphismProperty.Over.mk ⊤ (W.ι ≫ U.hom) (by infer_instance)
    let f : V ⟶ U := MorphismProperty.Over.homMk W.ι rfl
    refine ⟨V, f, ⟨c, ?_⟩, ⟨x,hx⟩, rfl⟩
    exact (ConcreteCategory.congr_hom ((powers z).naturality f.op) c).trans hw

theorem trivialization : Specs.GeoVolumeTwo.EtaKummer.trivialization.{u} := by
  intro d R _ _ n hn hu ζ h X i
  have : NeZero n := ⟨hn.ne'⟩
  let z : Roots n X := rootOf (i ζ) hn (by rw [← map_pow, h.pow_eq_one, map_one])
  have hz : primitiveEverywhere z := fun U x =>
    primitiveMap (((U.left.Γevaluation x).hom.comp U.hom.appTop.hom).comp i) hn hu h
  have hx : IsUnit (n : Γ(X, ⊤)) := by rw [← map_natCast i]; exact hu.map _
  have hi := (X.smallEtaleTopology.W_iff (powers z)).mp (powersW z hx hz)
  let adj := sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}
  let e := (adj.homEquiv (cyclicPre X n) (rootsSheaf d X n)).symm (powers z)
  have : IsIso e := by
    unfold e
    rw [Adjunction.homEquiv_counit]
    unfold adj
    infer_instance
  refine ⟨asIso e, fun U => ?_⟩
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_sheafifyLift X.smallEtaleTopology (powers z) (d X n)) (op U))
    (1 : cyclicCoefficients X n)
  refine (congrArg (fun t : Roots n U.left => t.toMul.val.val) eq).trans ?_
  change ((1 : ZMod n) • resRoot n U.hom z).toMul.val.val = _
  rw [one_smul]
  rfl
end GeoVolumeTwo.EtaKummer
