import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaForget
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice
import Mathlib.Algebra.Module.ZMod
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLowEdge
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPrimeCriterion
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity GeoVolumeTwo.Etale.Coefficients
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.EtaPrimeCriterion
open DerivedCategory.Plus Pretriangulated ComposableArrows

section
variable {C : Type*} [Category* C] [Abelian C]
  {T U : Triangle (DerivedCategory.Plus C)} (φ : T ⟶ U)
  (ht : T ∈ distTriang _) (hu : U ∈ distTriang _) (n : ℤ)


include ht hu in
lemma step [IsIso φ.hom₂] (h : IsIso (((homologyFunctor C 0).shift n).map φ.hom₃)) :
    Mono (((homologyFunctor C 0).shift (n+1)).map φ.hom₁) ∧
    (Mono (((homologyFunctor C 0).shift (n+1)).map φ.hom₃) →
      IsIso (((homologyFunctor C 0).shift (n+1)).map φ.hom₁)) := by
  let H := homologyFunctor C 0
  let A := H.shift n
  let B := H.shift (n+1)
  let row (V : Triangle (DerivedCategory.Plus C)) :=
    mk₄ (A.map V.mor₂) (H.homologySequenceδ V n _ rfl) (B.map V.mor₁) (B.map V.mor₂)
  have ex (V : Triangle (DerivedCategory.Plus C)) (hv : V ∈ distTriang _) : (row V).Exact :=
    exact_of_δ₀ (H.homologySequence_exact₃ V hv n _ rfl).exact_toComposableArrows
      (exact_of_δ₀ (H.homologySequence_exact₁ V hv n _ rfl).exact_toComposableArrows
        (H.homologySequence_exact₂ V hv (n+1)).exact_toComposableArrows)
  have nat (F : DerivedCategory.Plus C ⥤ C) {X Y X' Y' : DerivedCategory.Plus C}
      {a : X ⟶ Y} {b : X' ⟶ Y'} {c : X ⟶ X'} {d : Y ⟶ Y'} (w : a ≫ d = c ≫ b) :
      F.map a ≫ F.map d = F.map c ≫ F.map b := by rw [← F.map_comp,w,F.map_comp]
  let ψ : row T ⟶ row U := homMk₄ (A.map φ.hom₂) (A.map φ.hom₃) (B.map φ.hom₁)
    (B.map φ.hom₂) (B.map φ.hom₃)
    (nat A φ.comm₂)
    (H.homologySequenceδ_naturality φ n _ rfl).symm
    (nat B φ.comm₁) (nat B φ.comm₂)
  constructor
  · exact Abelian.mono_of_epi_of_mono_of_mono (δlastFunctor.map ψ)
      ((row T).exact_iff_δlast.1 (ex T ht)).1 ((row U).exact_iff_δlast.1 (ex U hu)).1
      (inferInstanceAs (Epi (A.map φ.hom₂)))
      (inferInstanceAs (Mono (A.map φ.hom₃)))
      (inferInstanceAs (Mono (B.map φ.hom₂)))
  · intro h'
    exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (ex T ht) (ex U hu) ψ
      (inferInstanceAs (Epi (A.map φ.hom₂))) h (inferInstanceAs (IsIso (B.map φ.hom₂))) h'
end

section
variable {C D E : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D] [Category.{u+1} E]
  [Abelian C] [Abelian D] [Abelian E]
  {F G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
  [F.CommShift ℤ] [G.CommShift ℤ] (a : F ⟶ G) [NatTrans.CommShift a ℤ]

def onTriangle (T : Triangle (DerivedCategory.Plus C)) :
    F.mapTriangle.obj T ⟶ G.mapTriangle.obj T where
  hom₁ := a.app _
  hom₂ := a.app _
  hom₃ := a.app _
  comm₁ := a.naturality _
  comm₂ := a.naturality _
  comm₃ := by
    dsimp
    simp only [Category.assoc, NatTrans.shift_app_comm a (1 : ℤ) T.obj₁,
      NatTrans.naturality_assoc]

variable [F.IsTriangulated] [G.IsTriangulated]

lemma extension {S : ShortComplex C} (s : S.ShortExact)
    (h : IsIso (a.app (Low.one S.X₁))) (k : IsIso (a.app (Low.one S.X₃))) :
    IsIso (a.app (Low.one S.X₂)) :=
  isIso₂_of_isIso₁₃ (onTriangle a (triangle s))
    (F.map_distinguished _ ((EtaDerived.exactness.{u,u} C).1 s))
    (G.map_distinguished _ ((EtaDerived.exactness.{u,u} C).1 s)) h k

lemma resolutionStep {S : ShortComplex C} (s : S.ShortExact)
    (h : IsIso (a.app (Low.one S.X₂))) (n : ℤ)
    (k : IsIso ((homologyFunctor D n).map (a.app (Low.one S.X₃)))) :
    Mono ((homologyFunctor D (n+1)).map (a.app (Low.one S.X₁))) ∧
    (Mono ((homologyFunctor D (n+1)).map (a.app (Low.one S.X₃))) →
      IsIso ((homologyFunctor D (n+1)).map (a.app (Low.one S.X₁)))) := by
  let φ := onTriangle a (triangle s)
  have : IsIso φ.hom₂ := h
  exact step φ (F.map_distinguished _ ((EtaDerived.exactness.{u,u} C).1 s))
    (G.map_distinguished _ ((EtaDerived.exactness.{u,u} C).1 s)) n k

/-- Comparison on injectives propagates up the long exact sequences.
At each degree first prove monicity for every object, then use it on the
cokernel of the injective embedding to get the isomorphism. -/
lemma resolve [EnoughInjectives E] (J : E ⥤ C) [J.Additive]
    [PreservesFiniteLimits J] [PreservesFiniteColimits J]
    (neg : ∀ (X : C) (n : ℤ), n < 0 → IsIso ((homologyFunctor D n).map (a.app (Low.one X))))
    (hi : ∀ (I : E) [Injective I], IsIso (a.app (Low.one (J.obj I)))) (M : E) :
    IsIso (a.app (Low.one (J.obj M))) := by
  apply (DerivedCategory.Plus.isIso_iff _).mpr
  intro n
  by_cases hn : n < 0
  · exact neg _ _ hn
  suffices ∀ (i : ℕ) (X : E), IsIso ((homologyFunctor D ((i : ℤ)-1)).map
      (a.app (Low.one (J.obj X)))) by
    convert this (n.toNat+1) M using 2 <;> simp [Int.toNat_of_nonneg (le_of_not_gt hn)]
  intro i
  induction i with
  | zero => exact fun _ => neg _ _ (by decide)
  | succ i ih =>
    have aux (X : E) :=
      resolutionStep a ((show (ShortComplex.mk _ _ (cokernel.condition (Injective.ι X))).ShortExact
        from { exact := ShortComplex.exact_cokernel _ }).map_of_exact J)
        (hi (Injective.under X)) ((i : ℤ)-1) (ih (cokernel (Injective.ι X)))
    intro X
    rw [Nat.cast_succ, show (i : ℤ)+1-1 = (i : ℤ)-1+1 by omega]
    exact (aux X).2 (aux (cokernel (Injective.ι X))).1
end
section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]

lemma leftExact (a : F ⟶ G) (h : ∀ (I : C) [Injective I], IsIso (a.app I)) (X : C) :
    IsIso (a.app X) := by
  have m (Y : C) : Mono (a.app Y) := by
    have := h (Injective.under Y)
    have : Mono (a.app Y ≫ G.map (Injective.ι Y)) := by
      rw [← a.naturality]
      infer_instance
    exact mono_of_mono _ (G.map (Injective.ι Y))
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι X))
  have s : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have := h (Injective.under X)
  have : Epi (a.app X) := ShortComplex.epi_of_mono_of_epi_of_mono (S.mapNatTrans a)
    (s.exact.map_of_mono_of_preservesKernel F s.mono_f inferInstance)
    (inferInstanceAs (Mono (G.map (Injective.ι X))))
    (inferInstanceAs (Epi (a.app (Injective.under X)))) (m S.X₃)
  have := m X
  exact isIso_of_mono_of_epi (a.app X)
end

/-- The annihilator condition gives a compatible module structure on all sections. -/
lemma killedLift {X : Scheme.{u}} (F : AbSheaf X) (n : ℕ) (h : n • 𝟙 F = 0) :
    ∃ M : ModSheaf X (cyclicCoefficients X n), (drop _ X).obj M = F := by
  have hn (U : X.Etaleᵒᵖ) (x : F.obj.obj U) : n • x = 0 := by
    let E := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation _ AddCommGrpCat.{u}).obj U
    have e := congrArg E.map h
    rw [Functor.map_nsmul, E.map_id, E.map_zero] at e
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) x
  let m (U : X.Etaleᵒᵖ) : Module (ZMod n) (F.obj.obj U) :=
    AddCommGroup.zmodModule (hn U)
  let m' (U : X.Etaleᵒᵖ) : Module (cyclicCoefficients X n) (F.obj.obj U) :=
    Module.compHom _ ULift.ringEquiv.toRingHom
  let P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} (cyclicCoefficients X n) :=
    { obj := fun U => ModuleCat.of _ (F.obj.obj U)
      map := fun {U V} f => ModuleCat.ofHom
        { (F.obj.map f).hom with
          map_smul' := fun c x => ZMod.map_smul (F.obj.map f).hom c.down x }
      map_id := by intro U; ext x; exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        (F.obj.map_id U)) x
      map_comp := by intro U V W f g; ext x; exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        (F.obj.map_comp f g)) x }
  have hp : Presheaf.IsSheaf X.smallEtaleTopology P := by
    have : ReflectsLimitsOfSize.{u,u+1} (underlying (cyclicCoefficients X n)) := ModuleCat.forget₂AddCommGroup_reflectsLimitOfSize
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (underlying (cyclicCoefficients X n))
    exact F.property
  exact ⟨⟨P,hp⟩, rfl⟩

section
variable {C : Type*} [Category* C] [Abelian C]

abbrev mulEnd (X : C) (n : ℕ) := n • 𝟙 X

lemma mulNat {X Y : C} (f : X ⟶ Y) (n : ℕ) : f ≫ mulEnd Y n = mulEnd X n ≫ f := by
  simp [mulEnd]

lemma mulComp (X : C) (m n : ℕ) : mulEnd X m ≫ mulEnd X n = mulEnd X (n*m) := by
  simp [mulEnd, mul_smul]

lemma bounded (P : C → Prop)
    (ext : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (prime : ∀ (l : ℕ), l.Prime → ∀ X : C, mulEnd X l = 0 → P X)
    (n : ℕ) (hn : 0 < n) (X : C) (h : mulEnd X n = 0) : P X := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases e : n = 1
    · subst n
      apply prime 2 Nat.prime_two
      simp [mulEnd, show 𝟙 X = 0 by simpa [mulEnd] using h]
    obtain ⟨l,hl,m,hm⟩ := Nat.exists_prime_and_dvd e
    subst n
    let f := mulEnd X l
    let S := ShortComplex.mk _ _ (cokernel.condition (kernel.ι f))
    apply ext (S := S) { exact := ShortComplex.exact_cokernel _ }
    · apply prime l hl
      rw [← cancel_mono (kernel.ι f), ← mulNat, kernel.condition, zero_comp]
    · have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      apply ih m (by exact lt_mul_of_one_lt_left hm hl.one_lt) hm
      have w : mulEnd X m ≫ f = 0 := (mulComp X m l).trans h
      rw [← cancel_epi (cokernel.π (kernel.ι f)), mulNat, comp_zero]
      exact (congrArg (· ≫ cokernel.π (kernel.ι f)) (kernel.lift_ι f _ w).symm).trans
        (by rw [Category.assoc,cokernel.condition,comp_zero])
end

section
variable {X : Scheme.{u}} (F : AbSheaf X)
abbrev towerEnd (i : ULift.{u} ℕ) := mulEnd F i.down.factorial

lemma towerZero {i j : ULift.{u} ℕ} (h : i ⟶ j) :
    kernel.ι (towerEnd F i) ≫ towerEnd F j = 0 := by
  obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial (show i.down ≤ j.down from (show i ≤ j from leOfHom h))
  unfold towerEnd
  rw [hm, mul_comm, ← mulComp, ← Category.assoc, kernel.condition, zero_comp]

/-- Factorials give an increasing sequence cofinal among all torsion bounds. -/
def tower : ULift.{u} ℕ ⥤ AbSheaf X where
  obj i := kernel (towerEnd F i)
  map h := kernel.lift _ _ (towerZero F h)
  map_id i := by rw [← cancel_mono (kernel.ι _), kernel.lift_ι, Category.id_comp]
  map_comp a b := by rw [← cancel_mono (kernel.ι _), kernel.lift_ι, Category.assoc,
    kernel.lift_ι, kernel.lift_ι]

def unionCone : Cocone (tower F) where
  pt := F
  ι := { app := fun i => kernel.ι (towerEnd F i)
         naturality := by
           intro i j h
           exact (kernel.lift_ι _ _ (towerZero F h)).trans (Category.comp_id _).symm }

lemma unionAt (hf : torsionAb F) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω) :
    Nonempty (IsColimit ((stalkAb s).mapCocone (unionCone F))) := by
  let L := stalkAb s
  have : L.Additive := CategoryTheory.Functor.additive_of_preserves_binary_products L
  have := reflectsColimit_of_reflectsIsomorphisms (tower F ⋙ stalkAb s) (forget AddCommGrpCat.{u})
  refine ⟨isColimitOfReflects (forget AddCommGrpCat.{u})
    (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)⟩
  · intro x
    change L.obj F at x
    obtain ⟨n,hn,e⟩ := hf Ω s x
    let i : ULift.{u} ℕ := ⟨n⟩
    have w : L.map (towerEnd F i) x = 0 := by
      unfold towerEnd mulEnd
      rw [L.map_nsmul,L.map_id]
      change n.factorial • (x : L.obj F) = 0
      obtain ⟨m,hm⟩ := Nat.dvd_factorial hn le_rfl
      rw [hm,mul_comm,mul_smul,e,smul_zero]
    obtain ⟨y,hy⟩ := (ShortComplex.ab_exact_iff _).mp
      ((ShortComplex.exact_kernel (towerEnd F i)).map L) x w
    exact ⟨i,y,hy.symm⟩
  · intro i x y h
    have eq := (AddCommGrpCat.mono_iff_injective (L.map (kernel.ι (towerEnd F i)))).mp
      inferInstance h
    exact ⟨i,𝟙 _,congrArg _ eq⟩
end

section
variable {d : continuousChange.{u}} (s : System AddCommGrpCat.{u} d)
    {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : p ≫ f = q ≫ g)

lemma negative (M : AbSheaf X) (n : ℤ) (hn : n < 0) :
    IsIso ((homologyFunctor _ n).map ((s.bc w).app (Low.one M))) := by
  have := s.add g
  have := s.exactLeft g
  have := (s.adj g).isLeftAdjoint
  have h := EtaLowEdge.pushGE s f (Low.one M) 0 (by infer_instance)
  have h' := EtaLowEdge.pushGE s q (Low.one ((inverseImage AddCommGrpCat.{u} p).obj M))
    0 (by infer_instance)
  exact IsZero.isIso
    (((inverseImage AddCommGrpCat.{u} g).map_isZero
      (isZero_homology_of_isGE _ 0 n hn)).of_iso
      ((EtaSlice.exactHomology (inverseImage AddCommGrpCat.{u} g) n).app
        ((push AddCommGrpCat.{u} d f).obj (Low.one M))))
    ((isZero_homology_of_isGE _ 0 n hn).of_iso ((homologyFunctor _ n).mapIso
      ((push AddCommGrpCat.{u} d q).mapIso (Low.pullOne s p M)))) _

lemma passToUnion (hc : Specs.GeoVolumeTwo.ETA01.filtered.{u}) [QuasiCompact f]
    [QuasiSeparated f] [QuasiCompact q] [QuasiSeparated q]
    (M : AbSheaf X) (hm : IsColimit (unionCone M))
    (hb : ∀ i, IsIso ((s.bc w).app (Low.one ((tower M).obj i)))) :
    IsIso ((s.bc w).app (Low.one M)) := by
  apply (DerivedCategory.Plus.isIso_iff _).mpr
  intro n
  by_cases hn : n < 0
  · exact negative s w M n hn
  lift n to ℕ using le_of_not_gt hn
  have := s.add p
  have := s.exactLeft p
  have := (s.adj p).isLeftAdjoint
  have := (s.adj g).isLeftAdjoint
  let H := homologyFunctor (AbSheaf Y) (n : ℤ)
  let A := singleFunctor (AbSheaf X) 0 ⋙ (push AddCommGrpCat.{u} d f ⋙ s.pull g) ⋙ H
  let B := singleFunctor (AbSheaf X) 0 ⋙ (s.pull p ⋙ push AddCommGrpCat.{u} d q) ⋙ H
  let t : A ⟶ B := CategoryTheory.Functor.whiskerLeft _ (CategoryTheory.Functor.whiskerRight (s.bc w) H)
  have := (hc d f n).preserves_filtered_colimits (ULift.{u} ℕ)
  have := (hc d q n).preserves_filtered_colimits (ULift.{u} ℕ)
  have e : Rq (A := AddCommGrpCat.{u}) d f n ⋙ inverseImage AddCommGrpCat.{u} g ≅ A :=
    CategoryTheory.Functor.isoWhiskerLeft (singleFunctor (AbSheaf X) 0 ⋙ push AddCommGrpCat.{u} d f)
      (EtaSlice.pullIso AddCommGrpCat.{u} d s g n).symm
  have e' : B ≅ inverseImage AddCommGrpCat.{u} p ⋙ Rq (A := AddCommGrpCat.{u}) d q n :=
    CategoryTheory.Functor.isoWhiskerRight (EtaSlice.singleExact (inverseImage AddCommGrpCat.{u} p))
      (push AddCommGrpCat.{u} d q ⋙ H)
  have : PreservesColimit (tower M) A := preservesColimit_of_natIso _ e
  have : PreservesColimit (tower M) B := preservesColimit_of_natIso _ e'.symm
  have : ∀ i, IsIso (((tower M).whiskerLeft t).app i) := fun i =>
    inferInstanceAs (IsIso (H.map ((s.bc w).app (Low.one ((tower M).obj i)))))
  have := NatIso.isIso_of_isIso_app ((tower M).whiskerLeft t)
  exact isIso_app_coconePt_of_preservesColimit (tower M) t (unionCone M) hm
end
lemma allTorsion (hc : Specs.GeoVolumeTwo.ETA01.filtered.{u}) :
    Specs.GeoVolumeTwo.EtaPrimeCriterion.criterion.{u} := by
  intro d s W X Y Z p q f g _ _ h hi M hm
  have : QuasiCompact q := MorphismProperty.of_isPullback (P := @QuasiCompact) h inferInstance
  have : QuasiSeparated q := MorphismProperty.of_isPullback (P := @QuasiSeparated) h inferInstance
  have := (EtaDerived.squares AddCommGrpCat.{u} d s).2 h.w
  apply passToUnion s h.w hc M
  · exact (EtaForget.stalks X).jointlyReflectsColimit (fun t => (unionAt M hm t.pt).some)
  · intro i
    apply bounded (fun N : AbSheaf X => IsIso ((s.bc h.w).app (Low.one N)))
      (fun {_} e => extension (s.bc h.w) e) _ i.down.factorial (Nat.factorial_pos _)
    · rw [← cancel_mono (kernel.ι (towerEnd M i)), ← mulNat, zero_comp]
      exact kernel.condition _
    · intro l hl N hn
      obtain ⟨K,rfl⟩ := killedLift N l hn
      exact resolve (s.bc h.w) (drop (cyclicCoefficients X l) X) (negative s h.w) (hi l hl) K

section
variable {d : continuousChange.{u}} (a : Adjoints AddCommGrpCat.{u} d)
    {X Y : Scheme.{u}} (i : Y ⟶ X) (R : Type u) [CommRing R]

def sectionMap : drop R X ⋙ sections AddCommGrpCat.{u} X ⟶
    drop R X ⋙ inverseImage AddCommGrpCat.{u} i ⋙ sections AddCommGrpCat.{u} Y :=
  CategoryTheory.Functor.whiskerLeft (drop R X)
    (CategoryTheory.Functor.whiskerRight (a i).unit (sections AddCommGrpCat.{u} X) ≫
      CategoryTheory.Functor.whiskerLeft (inverseImage AddCommGrpCat.{u} i)
        (sectionsIso AddCommGrpCat.{u} d i).hom)
end

open ETAA08 ETA01

lemma connectingEpi {X : Scheme.{u}} {S : ShortComplex (AbSheaf X)} (s : S.ShortExact)
    (U : X.Etale) (n : ℕ) (h : IsZero (groupAt S.X₂ U (n+1))) :
    Epi (δ s U n) := by
  obtain ⟨_,ex⟩ := ((EtaDerived.exactness.{u,u+1} (AbSheaf X)).2.2 _
    (derive (inclusion AddCommGrpCat.{u} X)) _ ((EtaDerived.exactness.{u,u+1} _).1 s) n).2.2
  exact (ex.map (atObject AddCommGrpCat.{u} U)).epi_f (h.eq_of_tgt _ _)

theorem fibre : Specs.GeoVolumeTwo.EtaPrimeCriterion.fibre.{u} := by
  intro d a P X Y i R _ hi M n
  let L := inverseImage AddCommGrpCat.{u} i
  have := (a i).isLeftAdjoint
  have := (EtaImages.groups.1.2.1 i).1
  have : L.Additive := CategoryTheory.Functor.additive_of_preserves_binary_products L
  let U := identityObject X
  let V := identityObject Y
  let e := (overIdentity i).inv
  induction n generalizing M with
  | zero =>
    have ht : ∀ (I : ModSheaf X R) [Injective I], IsIso ((sectionMap (d := d) a i R).app I) :=
      fun I _ => (hi I).1
    have h := leftExact (sectionMap (d := d) a i R) ht M
    rw [← isIso_comp_right_iff _ (zeroIso P _ V).hom]
    erw [along_zero P e ((a i).unit.app ((drop R X).obj M))]
    change IsIso ((zeroIso P ((drop R X).obj M) U).hom ≫ (sectionMap (d := d) a i R).app M)
    infer_instance
  | succ n ih =>
    let S := (resolution M).map (drop R X)
    let s : S.ShortExact := (ses M).map_of_exact (drop R X)
    let t := s.map_of_exact L
    let φ : S ⟶ (S.map L).map (direct AddCommGrpCat.{u} d i) :=
      ⟨(a i).unit.app _, (a i).unit.app _, (a i).unit.app _,
        ((a i).unit.naturality _).symm, ((a i).unit.naturality _).symm⟩
    have : Epi (δ s U n) := connectingEpi s U n
      (EtaForget.acyclic R X (Injective.under M) U _ (Nat.succ_pos _))
    have : Epi (δ t V n) := connectingEpi t V n
      ((hi (Injective.under M)).2 _ (Nat.succ_pos _))
    obtain ⟨_,ex⟩ := boundary_exact s n
    obtain ⟨_,ex'⟩ := boundary_exact t n
    have : IsIso (along P ((a i).unit.app S.X₂) U e n) := ih (resolution M).X₂
    have : IsIso (along P ((a i).unit.app S.X₃) U e n) := ih (resolution M).X₃
    exact quotient_iso (z := δ s U n) (z' := δ t V n)
      (ex.map (atObject AddCommGrpCat.{u} U)) (ex'.map (atObject AddCommGrpCat.{u} V))
      (along P ((a i).unit.app S.X₂) U e n) (along P ((a i).unit.app S.X₃) U e n) _
      (coeff_nat P S.g (L.map S.g) U e n _ _ ((a i).unit.naturality _)).symm
      (along_delta P e s t φ n)

theorem criterion : Specs.GeoVolumeTwo.EtaPrimeCriterion.criterion.{u} :=
  allTorsion ETA01.filtered

end GeoVolumeTwo.EtaPrimeCriterion
