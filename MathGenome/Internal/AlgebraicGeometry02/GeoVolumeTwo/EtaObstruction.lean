import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaForget
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaObstruction
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Module.ZMod

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus Pretriangulated
open GeoVolumeTwo.Etale.Obstruction GeoVolumeTwo.Etale.Coefficients
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaObstruction

@[reducible] def comparisonAt : Specs.GeoVolumeTwo.EtaObstruction.compareType.{u} :=
  @GeoVolumeTwo.Etale.Obstruction.comparisonAt.{u}

section
variable {D : Type*} [Category* D] [Abelian D]

lemma compareRows {I J Q R X Y Z : D} {f : I ⟶ Q} {d : Q ⟶ X}
    {g : J ⟶ R} {e : R ⟶ Y} {k : Y ⟶ Z}
    {u : I ⟶ J} {v : Q ⟶ R} {w : X ⟶ Y}
    [IsIso u] [IsIso v] [Epi d]
    {a : f ≫ d = 0} {b : g ≫ e = 0} {c : e ≫ k = 0}
    (A : (ShortComplex.mk f d a).Exact) (B : (ShortComplex.mk g e b).Exact)
    (C : (ShortComplex.mk e k c).Exact)
    (h : f ≫ v = u ≫ g) (l : d ≫ w = v ≫ e) :
    Mono w ∧ ∃ z : w ≫ k = 0, Mono (cokernel.desc w k z) := by
  have ma : Mono (cokernel.desc f d a) := A.mono_cokernelDesc
  have ea : Epi (cokernel.desc f d a) := epi_of_epi_fac (cokernel.π_desc f d a)
  have ia := isIso_of_mono_of_epi (cokernel.desc f d a)
  have mb : Mono (cokernel.desc g e b) := B.mono_cokernelDesc
  have eq : cokernel.desc f d a ≫ w = cokernel.map f g u v h ≫ cokernel.desc g e b := by
    rw [← cancel_epi (cokernel.π f)]
    simp [cokernel.map, l]
  have mw : Mono (cokernel.desc f d a ≫ w) := by rw [eq]; infer_instance
  have z : w ≫ k = 0 := by rw [← cancel_epi d, ← Category.assoc, l, Category.assoc, c, comp_zero, comp_zero]
  refine ⟨by rw [← (IsIso.inv_comp_eq _).mpr eq.symm]; infer_instance, z, ShortComplex.Exact.mono_cokernelDesc (S := ShortComplex.mk w k z) ?_⟩
  let φ : ShortComplex.mk e k c ⟶ ShortComplex.mk w k z :=
    ShortComplex.homMk (inv v ≫ d) (𝟙 _) (𝟙 _) (by simp [l]) (by simp)
  have : Epi φ.τ₁ := inferInstanceAs (Epi (inv v ≫ d))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 Y))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 Z))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp C
end

section
variable {T : Scheme.{u}}
lemma sectionsKilled (F : AbSheaf T) (m : ℕ) (U : T.Etaleᵒᵖ) (x : F.obj.obj U) :
    (m • 𝟙 F : F ⟶ F).hom.app U x = m • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul, ← ih]
    rfl

lemma liftCoefficients (F : AbSheaf T) (n : ℤ) (h : n • 𝟙 F = 0) :
    ∃ M : ModSheaf T (cyclicCoefficients T n.natAbs),
      (drop _ T).obj M = F := by
  let R := cyclicCoefficients T n.natAbs
  have hz : n.natAbs • 𝟙 F = 0 := natAbs_nsmul_eq_zero.mpr h
  let modZ (U : T.Etaleᵒᵖ) : Module (ZMod n.natAbs) (F.obj.obj U) :=
    AddCommGroup.zmodModule fun x => by rw [← sectionsKilled, hz]; rfl
  let modR (U : T.Etaleᵒᵖ) : Module R (F.obj.obj U) :=
    Module.compHom _ (ULift.ringEquiv.toRingHom : R →+* ZMod n.natAbs)
  let P : T.Etaleᵒᵖ ⥤ ModuleCat.{u} R :=
    { obj := fun U => ModuleCat.of R (F.obj.obj U)
      map := fun f => ModuleCat.ofHom
        { (F.obj.map f).hom with
          map_smul' := fun r x => ZMod.map_smul (F.obj.map f).hom r.down x }
      map_id := by intro U; ext x; exact ConcreteCategory.congr_hom (F.obj.map_id U) x
      map_comp := by intro U V W f g; ext x; exact ConcreteCategory.congr_hom (F.obj.map_comp f g) x }
  have hs : Presheaf.IsSheaf T.smallEtaleTopology P := by
    have : ReflectsLimitsOfSize.{u,u+1} (underlying R) := ModuleCat.forget₂AddCommGroup_reflectsLimitOfSize
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (underlying R)
    exact F.property
  exact ⟨⟨P, hs⟩, rfl⟩

lemma dropKilled (n : ℤ) (I : ModSheaf T (cyclicCoefficients T n.natAbs)) :
    n • 𝟙 ((drop _ T).obj I) = 0 := by
  apply natAbs_nsmul_eq_zero.mp
  apply Sheaf.hom_ext
  ext U x
  rw [sectionsKilled]
  suffices ∀ y : I.obj.obj U, n.natAbs • y = 0 from this x
  intro y
  rw [← Nat.cast_smul_eq_nsmul (cyclicCoefficients T n.natAbs)]
  have hz : (n.natAbs : cyclicCoefficients T n.natAbs) = 0 := by
    apply ULift.ringEquiv.injective
    rw [map_natCast, map_zero, ZMod.natCast_self]
  rw [hz, zero_smul]
end

section
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D] [Abelian C] [Abelian D]
    {A B : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
    [A.CommShift ℤ] [B.CommShift ℤ] [A.IsTriangulated] [B.IsTriangulated]
    (t : A ⟶ B) [NatTrans.CommShift t ℤ]

abbrev degree (i : ℕ) :=
  Functor.whiskerLeft (singleFunctor C 0) (Functor.whiskerRight t (homologyFunctor D i))

lemma step {X I : C} (f : X ⟶ I) [Mono f] (m : ℕ)
    (hi : IsIso ((degree t m).app I)) (hq : IsIso ((degree t m).app (cokernel f)))
    (hz : IsZero ((homologyFunctor D (↑m + 1)).obj (A.obj (Low.one I)))) :
    let w := (degree t (m+1)).app X
    let k := (homologyFunctor D (↑m + 1)).map (B.map ((singleFunctor C 0).map f))
    Mono w ∧ ∃ z : w ≫ k = 0, Mono (cokernel.desc w k z) := by
  let S := ShortComplex.cokernelSequence f
  have s : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f) (inferInstanceAs (Mono f)) (inferInstanceAs (Epi (cokernel.π f)))
  let T := triangle s
  have hT : T ∈ distTriang _ := (EtaDerived.exactness.{u,u+1} C).1 s
  have hA := A.map_distinguished _ hT
  have hB := B.map_distinguished _ hT
  let H := homologyFunctor D 0
  let φ : A.mapTriangle.obj T ⟶ B.mapTriangle.obj T :=
    { hom₁ := t.app _
      hom₂ := t.app _
      hom₃ := t.app _
      comm₁ := t.naturality _
      comm₂ := t.naturality _
      comm₃ := by
        dsimp
        simp only [Category.assoc, NatTrans.shift_app_comm t (1 : ℤ) T.obj₁,
          NatTrans.naturality_assoc] }
  have ep := (H.homologySequence_exact₁ _ hA m (↑m+1) rfl).epi_f (hz.eq_of_tgt _ _)
  have hi' : IsIso ((H.shift (m : ℤ)).map φ.hom₂) := hi
  have hq' : IsIso ((H.shift (m : ℤ)).map φ.hom₃) := hq
  have e := congrArg (H.shift (m : ℤ)).map φ.comm₂
  rw [Functor.map_comp, Functor.map_comp] at e
  exact compareRows (H.homologySequence_exact₃ _ hA m _ rfl)
    (H.homologySequence_exact₃ _ hB m _ rfl) (H.homologySequence_exact₁ _ hB m _ rfl)
    e (H.homologySequenceδ_naturality φ m _ rfl).symm

lemma obstruction (n : ℤ) (m : ℕ)
    (low : ∀ X : C, n • 𝟙 X = 0 → IsIso ((degree t m).app X))
    (embed : ∀ X : C, n • 𝟙 X = 0 → ∃ (I : C) (f : X ⟶ I), Mono f ∧ n • 𝟙 I = 0 ∧
      IsZero ((homologyFunctor D (↑m + 1)).obj (A.obj (Low.one I)))) :
    let τ := degree t (m+1)
    (∀ F : C, n • 𝟙 F = 0 → Mono (τ.app F)) ∧
    ∀ (F G : C) (j : F ⟶ G) [Mono j], n • 𝟙 F = 0 → n • 𝟙 G = 0 →
      Mono (cokernel.map (τ.app F) (τ.app G) _ _ (τ.naturality j).symm) := by
  let τ := degree t (m+1)
  have quot {X I : C} (f : X ⟶ I) (hi : n • 𝟙 I = 0) : n • 𝟙 (cokernel f) = 0 := by
    rw [← cancel_epi (cokernel.π f), Preadditive.comp_zsmul, Category.comp_id,
      ← Category.id_comp (cokernel.π f), ← Preadditive.zsmul_comp, hi, zero_comp, comp_zero]
  constructor
  · intro F hF
    obtain ⟨I, f, hf, hi, hz⟩ := embed F hF
    exact (step t f m (low I hi) (low _ (quot f hi)) hz).1
  · intro F G j hj _ hG
    obtain ⟨I, f, hf, hi, hz⟩ := embed G hG
    let L := singleFunctor C 0 ⋙ B ⋙ homologyFunctor D ((m+1 : ℕ) : ℤ)
    obtain ⟨z, hm⟩ : ∃ z : τ.app F ≫ L.map (j ≫ f) = 0,
        Mono (cokernel.desc (τ.app F) (L.map (j ≫ f)) z) :=
      (step t (j ≫ f) m (low I hi) (low _ (quot _ hi)) hz).2
    obtain ⟨w, _⟩ : ∃ w : τ.app G ≫ L.map f = 0,
        Mono (cokernel.desc (τ.app G) (L.map f) w) :=
      (step t f m (low I hi) (low _ (quot _ hi)) hz).2
    let r := cokernel.map (τ.app F) (τ.app G) _ _ (τ.naturality j).symm
    have e : r ≫ cokernel.desc (τ.app G) (L.map f) w =
        cokernel.desc (τ.app F) (L.map (j ≫ f)) z := by
      rw [← cancel_epi (cokernel.π (τ.app F)), cokernel.π_desc]
      unfold r cokernel.map
      rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, L.map_comp]
    have : Mono (r ≫ cokernel.desc (τ.app G) (L.map f) w) := by rw [e]; exact hm
    exact mono_of_mono r (cokernel.desc (τ.app G) (L.map f) w)
end

section
variable {c : continuousChange.{u}} (a : System AddCommGrpCat.{u} c)
    {V S U T : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U)

/-- Identify the source of the mate in degree i with the inverse image of Rⁱg*. -/
def sourceIso (i : ℕ) :
    singleFunctor (AbSheaf T) 0 ⋙
      (push AddCommGrpCat.{u} c g ⋙ a.pull (vertical p b)) ⋙
        homologyFunctor (AbSheaf (pullback p b)) i ≅
    Rq (A := AddCommGrpCat.{u}) c g i ⋙ inverseImage AddCommGrpCat.{u} (vertical p b) := by
  have := a.add (vertical p b)
  have := a.exactLeft (vertical p b)
  have := (a.adj (vertical p b)).isLeftAdjoint
  exact Functor.isoWhiskerLeft (singleFunctor (AbSheaf T) 0 ⋙ push AddCommGrpCat.{u} c g)
    (EtaSlice.exactHomology (inverseImage AddCommGrpCat.{u} (vertical p b)) i)

/-- Identify the target with Rⁱh* of the pulled-back sheaf. -/
def targetIso (i : ℕ) :
    singleFunctor (AbSheaf T) 0 ⋙
      (a.pull (pullback.fst g (vertical p b)) ⋙
        push AddCommGrpCat.{u} c (pullback.snd g (vertical p b))) ⋙
        homologyFunctor (AbSheaf (pullback p b)) i ≅
    inverseImage AddCommGrpCat.{u} (pullback.fst g (vertical p b)) ⋙
      Rq (A := AddCommGrpCat.{u}) c (pullback.snd g (vertical p b)) i := by
  let e := pullback.fst g (vertical p b)
  have := a.add e
  have := a.exactLeft e
  have := (a.adj e).isLeftAdjoint
  exact Functor.isoWhiskerRight (EtaSlice.singleExact (inverseImage AddCommGrpCat.{u} e))
    (push AddCommGrpCat.{u} c (pullback.snd g (vertical p b)) ⋙ homologyFunctor _ i)
end

theorem result : Specs.GeoVolumeTwo.EtaObstruction.result.{u} := by
  intro c a V S p n q hq low U T b g _ _
  cases q with
  | zero => exact (Nat.lt_irrefl _ hq).elim
  | succ m =>
    have := EtaDerived.bcShift a (pullback.condition (f := g) (g := vertical p b))
    refine obstruction (a.bc (pullback.condition (f := g) (g := vertical p b))) n m
      (fun X h => low b g X h m (Nat.lt_succ_self _)) ?_
    intro X hX
    obtain ⟨M, rfl⟩ := liftCoefficients X n hX
    let R := cyclicCoefficients T n.natAbs
    let I := Injective.under M
    refine ⟨(drop R T).obj I, (drop R T).map (Injective.ι M),
      inferInstanceAs (Mono ((drop R T).map (Injective.ι M))), dropKilled n I, ?_⟩
    have := a.add (vertical p b)
    exact ((inverseImage AddCommGrpCat.{u} (vertical p b)).map_isZero
      (EtaForget.pushAcyclic R I c g (m+1) (Nat.succ_pos _))).of_iso
        ((sourceIso a p b g (m+1)).app _)

end GeoVolumeTwo.EtaObstruction
