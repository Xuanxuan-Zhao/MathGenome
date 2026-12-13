import Mathlib.Order.Shrink
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SheafKInjective
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels

/-!
# Unbounded K-injective replacement for module sheaves

We prove the existence part of Stacks 079P in the universe sizes needed for
scheme modules. We use the small object argument on inclusions into a fixed
coproduct of a generator of the category of complexes. The smallness argument
for these inclusions follows Mathlib's GrothendieckCategory.EnoughInjectives.

To see why one coproduct suffices, consider a proper monic quasi-isomorphism
A → Y. Its cokernel Q is acyclic. Starting with a map from the generator to Y
that misses A, enlarge the family of maps countably many times so that the maps
on homology of successive spans in Q vanish. The union spans an acyclic
subobject. The size bounds at each stage depend only on the generator and the
previous bound. Pulling back A along the resulting map from the fixed coproduct
therefore gives one of our tests up to isomorphism. A maximal partial lift
must then be defined on all of Y.
-/
open CategoryTheory ZeroObject CategoryTheory.Limits CategoryTheory.MorphismProperty
open HomologicalComplex CochainComplex AlgebraicGeometry
universe u
noncomputable section
namespace GeoVolumeTwo.SheafKInjective

variable {C : Type (u+1)} [Category.{u} C] [Abelian C]
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

abbrev trivialMono (C : Type (u+1)) [Category.{u} C] [Abelian C] :
    MorphismProperty (CochainComplex C ℤ) :=
  monomorphisms _ ⊓ HomologicalComplex.quasiIso C (ComplexShape.up ℤ)

/-- Extend across the inclusion into the contractible cone of the identity. -/
theorem kInjective_of_rlp {I : CochainComplex C ℤ}
    (h : (trivialMono C).rlp (0 : I ⟶ 0)) : I.IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    let i := mappingCone.inr (𝟙 K)
    have hi : Mono i := mono_of_mono_f _ fun n =>
      mono_of_mono_fac (mappingCone.inr_f_snd_v (𝟙 K) n)
    have hq : QuasiIso i := by
      rw [quasiIso_iff]
      intro n
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have hz := (exactAt_iff_isZero_homology K n).mp (hK n)
      have hw : IsZero ((mappingCone (𝟙 K)).homology n) := by
        rw [IsZero.iff_id_eq_zero]
        simpa using (mappingCone.homotopyToZeroOfId K).homologyMap_eq n
      exact hz.isIso hw _
    have := h i ⟨hi, hq⟩
    let sq : CommSq f i (0 : I ⟶ 0) 0 := ⟨by simp⟩
    refine ⟨(Homotopy.ofEq sq.fac_left.symm).trans ?_⟩
    simpa using
      (((mappingCone.homotopyToZeroOfId K).compLeft i).compRight sq.lift)

lemma quasi_of_shortExact {S : ShortComplex (CochainComplex C ℤ)}
    (h : S.ShortExact) (ha : S.X₃.Acyclic) : QuasiIso S.f := by
  have hz (n : ℤ) := (exactAt_iff_isZero_homology _ _).mp (ha n)
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (homologyMap S.f n) :=
    (h.homology_exact₁ (n-1) n (by simp)).mono_g ((hz _).eq_of_src _ _)
  have : Epi (homologyMap S.f n) :=
    (h.homology_exact₂ n).epi_f ((hz _).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _
lemma monoCoker {A B : CochainComplex C ℤ} (i : A ⟶ B) [Mono i] :
    (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact :=
  { exact := ShortComplex.exact_cokernel i }

instance : (trivialMono C).IsStableUnderCobaseChange where
  of_isPushout {A A' B B' f g f' g'} sq hf := by
    have : Mono f := hf.1
    have : Mono f' := (monomorphisms _).of_isPushout sq hf.1
    refine ⟨this, quasi_of_shortExact (monoCoker f') ?_⟩
    have h : (cokernel f).Acyclic := (monoCoker f).acyclic_X₃ hf.2
    have := isIso_cokernel_map_of_isPushout sq.flip
    intro n
    rw [exactAt_iff_isZero_homology]
    exact ((exactAt_iff_isZero_homology _ _).mp (h n)).of_iso
      (asIso (homologyMap (cokernel.map f f' g g' sq.w.symm) n)).symm

section
variable {D : Type (u+1)} [Category.{u} D] {J : Type u} [Category.{u} J]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
  {K F G : D ⥤ C} (T : J ⥤ D) [HasColimit T]
  [PreservesColimit T F] [PreservesColimit T G]

def arrowComparison (g : F ⟶ G) :
    Arrow.mk (colim.map (Functor.whiskerLeft T g)) ≅ Arrow.mk (g.app (colimit T)) :=
  Arrow.isoMk (preservesColimitIso F T).symm (preservesColimitIso G T).symm (by
    apply colimit.hom_ext
    intro j
    simp)

lemma preservesKernel (i : K ⟶ F) (g : F ⟶ G)
    (w : ∀ X, i.app X ≫ g.app X = 0)
    (h : ∀ X, IsLimit (KernelFork.ofι _ (w X))) :
    PreservesColimit T K := by
  let c := KernelFork.ofι (Functor.whiskerLeft T i)
    (show Functor.whiskerLeft T i ≫ Functor.whiskerLeft T g = 0 by ext; simp [w])
  have hc : IsLimit c := evaluationJointlyReflectsLimits _ fun j =>
    (KernelFork.isLimitMapConeEquiv ..).2 (h (T.obj j))
  let l := KernelFork.mapIsLimit c hc colim
  let e := KernelFork.mapIsoOfIsLimit l (h (colimit T)) (arrowComparison T g)
  apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit T)
  refine IsColimit.ofIsoColimit (colimit.isColimit _) (Cocone.ext e fun j => ?_)
  have : Mono (i.app (colimit T)) := mono_of_isLimit_fork (h _)
  rw [← cancel_mono (i.app (colimit T))]
  dsimp [e, KernelFork.mapIsoOfIsLimit]
  have eq := KernelFork.mapOfIsLimit_ι (c.map colim) (h (colimit T)) (arrowComparison T g).hom
  dsimp [c, arrowComparison] at eq ⊢
  rw [Category.assoc, eq]
  simp

lemma preservesCokernel (g : F ⟶ G) (p : G ⟶ K)
    (w : ∀ X, g.app X ≫ p.app X = 0)
    (h : ∀ X, IsColimit (CokernelCofork.ofπ _ (w X))) :
    PreservesColimit T K := by
  let c := CokernelCofork.ofπ (Functor.whiskerLeft T p)
    (show Functor.whiskerLeft T g ≫ Functor.whiskerLeft T p = 0 by ext; simp [w])
  have hc : IsColimit c := evaluationJointlyReflectsColimits _ fun j =>
    (CokernelCofork.isColimitMapCoconeEquiv ..).2 (h (T.obj j))
  let l := CokernelCofork.mapIsColimit c hc colim
  let e := CokernelCofork.mapIsoOfIsColimit l (h (colimit T)) (arrowComparison T g)
  apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit T)
  refine IsColimit.ofIsoColimit (colimit.isColimit _) (Cocone.ext e fun j => ?_)
  have : Epi (p.app (T.obj j)) := epi_of_isColimit_cofork (h _)
  rw [← cancel_epi (p.app (T.obj j))]
  dsimp [e, CokernelCofork.mapIsoOfIsColimit]
  have eq := CokernelCofork.π_mapOfIsColimit l (CokernelCofork.ofπ _ (w (colimit T))) (arrowComparison T g).hom
  dsimp [c, arrowComparison] at eq ⊢
  rw [← p.naturality]
  change (Functor.whiskerLeft T p).app j ≫ colimit.ι _ j ≫ _ = _
  rw [← ι_colimMap_assoc, eq]
  simp
end

section
variable (J : Type u) [Category.{u} J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

instance cyclesPreserves (n : ℤ) :
    PreservesColimitsOfShape J (cyclesFunctor C (ComplexShape.up ℤ) n) where
  preservesColimit {T} := preservesKernel T (F := eval C _ n) (G := eval C _ (n+1))
    { app X := X.iCycles n
      naturality _ _ f := cyclesMap_i f n }
    (dNatTrans C _ n (n+1)) (fun X => X.iCycles_d _ _) (fun X => X.cyclesIsKernel n (n+1) (by simp))

instance homologyPreserves (n : ℤ) :
    PreservesColimitsOfShape J (homologyFunctor C (ComplexShape.up ℤ) n) where
  preservesColimit {T} := preservesCokernel T
    (G := cyclesFunctor C _ n) (F := eval C _ (n-1))
    { app X := X.toCycles (n-1) n
      naturality X Y f := by
        change f.f _ ≫ Y.toCycles _ _ = X.toCycles _ _ ≫ cyclesMap f _
        rw [← cancel_mono (Y.iCycles n)]
        simp }
    { app X := X.homologyπ n
      naturality _ _ f := (homologyπ_naturality f n).symm }
    (fun X => X.toCycles_comp_homologyπ _ _) (fun X => X.homologyIsCokernel (n-1) n (by simp))
end

instance trivialColimits (J : Type u) [Category.{u} J] [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] : (trivialMono C).IsStableUnderColimitsOfShape J where
  condition X Y c d hc hd f hf p hp := by
    refine ⟨IsStableUnderColimitsOfShape.condition (W := monomorphisms _) X Y c d hc hd f
      (fun j => (hf j).1) p hp, ?_⟩
    change QuasiIso p
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let H := homologyFunctor C (ComplexShape.up ℤ) n
    apply IsStableUnderColimitsOfShape.condition (W := isomorphisms _) _ _
      _ _ (isColimitOfPreserves H hc) (isColimitOfPreserves H hd)
      (Functor.whiskerRight f H) _ (H.map p)
    · intro j
      simpa only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, Functor.map_comp]
        using congrArg H.map (hp j)
    · intro j
      exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp
        ((quasiIso_iff _).mp (hf j).2 n)

variable [IsGrothendieckAbelian.{u} C]

instance : IsStableUnderFilteredColimits.{u,u} (trivialMono C) where
  isStableUnderColimitsOfShape J _ _ := by apply trivialColimits
instance : IsStableUnderCoproducts.{u} (trivialMono C) where

open IsGrothendieckAbelian

/-- The small family of all quasi-isomorphic subobjects of a fixed complex. -/
def tests (G : CochainComplex C ℤ) : MorphismProperty (CochainComplex C ℤ) :=
  ofHoms fun A : { A : Subobject G // QuasiIso A.arrow } => A.val.arrow

omit [IsGrothendieckAbelian.{u} C] in
lemma tests_le (G : CochainComplex C ℤ) : tests G ≤ trivialMono C := by
  rintro _ _ _ ⟨A⟩
  exact ⟨inferInstanceAs (Mono _), A.property⟩

instance (G : CochainComplex C ℤ) : IsSmall.{u} (tests G) := by
  unfold tests
  infer_instance

instance (G : CochainComplex C ℤ) : HasSmallObjectArgument.{u} (tests G) := by
  obtain ⟨κ, hκ', hκ⟩ := HasCardinalLT.exists_regular_cardinal.{u} (Subobject G)
  have : Fact κ.IsRegular := ⟨hκ'⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ'.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  exact ⟨κ, inferInstance, inferInstance,
    { preservesColimit {A B X Y} i hi f hf := by
        let hm : (monomorphisms _).TransfiniteCompositionOfShape κ.ord.ToType f :=
          { toTransfiniteCompositionOfShape := hf.toTransfiniteCompositionOfShape
            map_mem j hj := by
              have := (hf.attachCells j hj).pushouts_coproducts
              simp only [ofHoms_homFamily] at this
              refine (?_ : _ ≤ monomorphisms _) _ this
              rw [pushouts_le_iff, coproducts_le_iff]
              exact (tests_le G).trans inf_le_left }
        have (j j' : κ.ord.ToType) (φ : j ⟶ j') : Mono (hm.F.map φ) := hm.mem_map φ
        apply preservesColimit_coyoneda_obj_of_mono (Y := hm.F) (κ := κ)
        obtain ⟨S⟩ := hi
        exact Subobject.hasCardinalLT_of_mono hκ S.val.arrow }⟩

lemma testCells (G : CochainComplex C ℤ) : (tests G).rlp.llp ≤ trivialMono C := by
  rw [llp_rlp_of_hasSmallObjectArgument.{u}]
  rw [retracts_le_iff, transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
  exact tests_le G

abbrev Ch (C : Type (u+1)) [Category.{u} C] [Abelian C] := CochainComplex C ℤ
variable {G Y Q : Ch C}

def span (q : Y ⟶ Q) (S : Set (G ⟶ Y)) : Subobject Q :=
  ⨆ f : S, imageSubobject (f.val ≫ q)

lemma span_mono (q : Y ⟶ Q) : Monotone (span (G := G) q) := by
  intro S T h
  exact iSup_le fun f => le_iSup_of_le (⟨f.val, h f.property⟩ : T) le_rfl

def sumMap (q : Y ⟶ Q) (S : Set (G ⟶ Y)) :
    (∐ fun _ : S => G) ⟶ Q := Sigma.desc (fun f => f.val ≫ q)

lemma span_eq (q : Y ⟶ Q) (S : Set (G ⟶ Y)) :
    span q S = imageSubobject (sumMap q S) := by
  apply le_antisymm
  · refine iSup_le fun f => ?_
    simpa [sumMap] using imageSubobject_comp_le (Sigma.ι (fun _ : S => G) f) (sumMap q S)
  · let t (f : S) := factorThruImageSubobject (f.val ≫ q) ≫
      Subobject.ofLE _ (span q S) (le_iSup (fun a : S => imageSubobject (a.val ≫ q)) f)
    refine imageSubobject_le _ (Sigma.desc t) ?_
    apply Sigma.hom_ext; intro f
    simp [t, sumMap]

variable {J : Type u} [Preorder J]
def subDiagram (s : J → Subobject Q) (hs : Monotone s) : J ⥤ MonoOver Q where
  obj j := MonoOver.mk (s j).arrow
  map {i j} f := MonoOver.homMk (Subobject.ofLE _ _ (hs (leOfHom f)))

abbrev diagram (s : J → Subobject Q) (hs : Monotone s) :=
  subDiagram s hs ⋙ MonoOver.forget _ ⋙ Over.forget _

def subCone (s : J → Subobject Q) (hs : Monotone s) (B : Subobject Q)
    (h : ∀ j, s j ≤ B) : Cocone (diagram s hs) where
  pt := B
  ι := { app j := Subobject.ofLE _ _ (h j)
         naturality i j f := by
           dsimp [diagram, subDiagram, MonoOver.forget]
           simp }

def subColimit [IsFiltered J] (s : J → Subobject Q) (hs : Monotone s)
    (B : Subobject Q) (h : ∀ j, s j ≤ B) (e : B = ⨆ j, s j) :
    IsColimit (subCone s hs B h) := by
  let c : Cocone (subDiagram s hs ⋙ MonoOver.forget _) :=
    { pt := Over.mk B.arrow
      ι := { app j := Over.homMk (Subobject.ofLE _ _ (h j)) (by simp [subDiagram])
             naturality i j f := by
               ext
               simp [subDiagram, MonoOver.forget] } }
  have : Mono c.pt.hom := by dsimp [c]; infer_instance
  exact isColimitMapCoconeOfSubobjectMkEqISup (subDiagram s hs) c
    (by simpa [c, subDiagram] using e)

lemma span_top (hG : IsSeparator G) (q : Y ⟶ Q) [Epi q] (κ : Cardinal.{u})
    [hκ : Fact κ.IsRegular] :
    (⊤ : Subobject Q) = ⨆ S : HasCardinalLT.Set (G ⟶ Y) κ, span q S.val := by
  let B := ⨆ S : HasCardinalLT.Set (G ⟶ Y) κ, span q S.val
  have h (f : G ⟶ Y) : imageSubobject (f ≫ q) ≤ B := by
    let S : HasCardinalLT.Set (G ⟶ Y) κ :=
      ⟨{f}, hasCardinalLT_of_finite _ κ hκ.out.aleph0_le⟩
    exact le_iSup_of_le S (le_iSup_of_le (⟨f, rfl⟩ : S.val) le_rfl)
  let t (f : G ⟶ Y) := factorThruImageSubobject (f ≫ q) ≫ Subobject.ofLE _ _ (h f)
  have e : Sigma.desc t ≫ B.arrow = (Sigma.desc fun f : G ⟶ Y => f) ≫ q := by
    apply Sigma.hom_ext
    intro f
    simp [t]
  have := (isSeparator_iff_epi G).mp hG Y
  have := epi_of_epi_fac e
  exact ((Subobject.isIso_arrow_iff_eq_top B).mp (isIso_of_mono_of_epi _)).symm

abbrev copies (G : Ch C) (P : Type u) := ∐ fun _ : P => G

lemma span_cover (q : Y ⟶ Q) (S : Set (G ⟶ Y)) (hS : S.Nonempty)
    {P : Type u} (e : S ↪ P) :
    ∃ (f : copies G P ⟶ Y) (p : copies G P ⟶ (span q S : Ch C)),
      Epi p ∧ p ≫ (span q S).arrow = f ≫ q := by
  have : Nonempty S := hS.to_subtype
  let r := Sigma.desc fun a : P => Sigma.ι (fun _ : S => G) (Function.invFun e a)
  have he : (Sigma.desc fun a : S => Sigma.ι (fun _ : P => G) (e a)) ≫ r = 𝟙 _ := by
    apply Sigma.hom_ext
    intro a
    simp [r, Function.leftInverse_invFun e.injective a]
  have := epi_of_epi_fac he
  rw [span_eq]
  refine ⟨r ≫ Sigma.desc (fun a : S => a.val), r ≫ factorThruImageSubobject _, inferInstance, ?_⟩
  simp only [Category.assoc, imageSubobject_arrow_comp]
  congr 1
  apply Sigma.hom_ext
  intro a
  simp [sumMap]

/-- A single index type accounting for the previous generators, all degrees,
and all subobjects of the homology of every quotient of the previous coproduct.
The quotient is indexed by its kernel. -/
def boundData (G : Ch C) (P : Type u) :=
  P ⊕ ℤ ⊕ (Σ A : Subobject (copies G P), Σ n : ℤ,
    Subobject ((cokernel A.arrow).homology n))

instance (G : Ch C) (P : Type u) : Small.{u} (boundData G P) := by
  unfold boundData
  infer_instance

def bound (G : Ch C) (P : Type u) : Cardinal.{u} :=
  (HasCardinalLT.exists_regular_cardinal.{u} (boundData G P)).choose

instance (G : Ch C) (P : Type u) : Fact (bound G P).IsRegular :=
  ⟨(HasCardinalLT.exists_regular_cardinal.{u} (boundData G P)).choose_spec.1⟩

lemma bound_lt (G : Ch C) (P : Type u) : HasCardinalLT (boundData G P) (bound G P) :=
  (HasCardinalLT.exists_regular_cardinal.{u} (boundData G P)).choose_spec.2

lemma homology_bound {P : Type u} (p : copies G P ⟶ Q) [Epi p] (n : ℤ) :
    HasCardinalLT (Subobject (Q.homology n)) (bound G P) := by
  let A := kernelSubobject p
  let e : cokernel A.arrow ≅ Q :=
    cokernel.mapIso _ _ (kernelSubobjectIso p) (Iso.refl _) (by simp [A]) ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel p))
  let d := Subobject.mapIsoToOrderIso ((homologyFunctor _ _ n).mapIso e)
  apply (bound_lt G P).of_injective (fun x => Sum.inr (Sum.inr ⟨A, n, d.symm x⟩))
  intro x y h
  exact d.symm.injective (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)).2)

def killed (q : Y ⟶ Q) (S T : Set (G ⟶ Y)) : Prop :=
  ∃ h : S ≤ T, ∀ n : ℤ, homologyMap (Subobject.ofLE _ _ (span_mono q h)) n = 0

/-- In a sufficiently filtered diagram of spans, each homology map to the
acyclic colimit vanishes at some stage. Regularity gives a common stage. -/
lemma enlarge (hG : IsSeparator G) (q : Y ⟶ Q) [Epi q] (ha : Q.Acyclic)
    (S : Set (G ⟶ Y)) (hS : S.Nonempty) {P : Type u} (e : S ↪ P) :
    ∃ T : Set (G ⟶ Y), killed q S T ∧ Nonempty (T ↪ (bound G P).ord.ToType) := by
  obtain ⟨_, p, hp, _⟩ := span_cover q S hS e
  let κ := bound G P
  let D := HasCardinalLT.Set (G ⟶ Y) κ
  let s : D → Subobject Q := fun d => span q d.val
  have hs : Monotone s := fun _ _ h => span_mono q h
  let c := subCone s hs ⊤ (fun _ => le_top)
  have hc : IsColimit c := subColimit s hs _ _ (span_top hG q κ)
  have hlt : HasCardinalLT S κ := (bound_lt G P).of_injective
    (fun x => Sum.inl (e x)) (fun x y h => e.injective (Sum.inl.inj h))
  let a : D := ⟨S, hlt⟩
  have he (n : ℤ) : ∃ (b : D) (f : a ⟶ b), homologyMap ((diagram s hs).map f) n = 0 := by
    let H := homologyFunctor C (ComplexShape.up ℤ) n
    have hz : IsZero (H.obj c.pt) :=
      ((exactAt_iff_isZero_homology _ n).mp (ha n)).of_iso
        (H.mapIso (asIso (⊤ : Subobject Q).arrow))
    obtain ⟨b, f, hf⟩ := IsPresentable.injectivity₀ (isColimitOfPreserves H hc)
      (homology_bound p n) (j₀ := a) (𝟙 _) (hz.eq_of_tgt _ _)
    exact ⟨b, f, by simpa only [Category.id_comp] using! hf⟩
  choose b f hf using he
  have hn : HasCardinalLT ℤ κ := (bound_lt G P).of_injective
    (fun n => Sum.inr (Sum.inl n)) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
  let t := IsCardinalFiltered.max b hn
  let g := IsCardinalFiltered.toMax b hn
  let m : a ⟶ t := f 0 ≫ g 0
  refine ⟨t.val, ⟨leOfHom m, fun n => ?_⟩, (Cardinal.le_def _ _).mp ?_⟩
  · change homologyMap ((diagram s hs).map m) n = 0
    rw [Subsingleton.elim m (f n ≫ g n), Functor.map_comp, homologyMap_comp, hf n, zero_comp]
  · rw [Cardinal.mk_ord_toType]
    exact ((hasCardinalLT_iff_cardinal_mk_lt _ _).mp t.property).le

def stages (G : Ch C) : ℕ → Type u
  | 0 => PUnit
  | n+1 => (bound G (stages G n)).ord.ToType

abbrev testObject (G : Ch C) := copies G (Σ n, stages G n)

/-- The countable union of the successive enlargements spans an acyclic
subcomplex and still admits a uniform bound on the size of its generating set. -/
lemma smallAcyclic (hG : IsSeparator G) (q : Y ⟶ Q) [Epi q] (ha : Q.Acyclic)
    (a : G ⟶ Y) :
    ∃ S : Set (G ⟶ Y), a ∈ S ∧ Nonempty (S ↪ (Σ n, stages G n)) ∧
      (span q S : Ch C).Acyclic := by
  let D (n : ℕ) := { S : Set (G ⟶ Y) // a ∈ S ∧ Nonempty (S ↪ stages G n) }
  have step (n : ℕ) (S : D n) : ∃ T : D (n+1), killed q S.val T.val := by
    obtain ⟨T, ht, he⟩ := enlarge hG q ha S.val ⟨a, S.property.1⟩ S.property.2.some
    exact ⟨⟨T, ht.choose S.property.1, he⟩, ht⟩
  let init : D 0 := ⟨{a}, rfl, ⟨⟨fun _ => PUnit.unit, fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩
  let d : ∀ n, D n := Nat.rec init (fun n S => (step n S).choose)
  let s (n : ℕ) := (d n).val
  have hstep (n : ℕ) : killed q (s n) (s (n+1)) := (step n (d n)).choose_spec
  have hmono : Monotone s := monotone_nat_of_le_succ (fun n => (hstep n).choose)
  let S := ⋃ n, s n
  refine ⟨S, Set.mem_iUnion.mpr ⟨0, (d 0).property.1⟩, ?_, ?_⟩
  · let f : (Σ n, s n) → S := fun x => ⟨x.2.val, Set.mem_iUnion.mpr ⟨_, x.2.property⟩⟩
    have hf : Function.Surjective f := by
      rintro ⟨x, hx⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨n, x, hn⟩, rfl⟩
    let j : S ↪ (Σ n, s n) := ⟨Function.surjInv hf, (Function.rightInverse_surjInv hf).injective⟩
    exact ⟨j.trans
      (Function.Embedding.sigmaMap (Function.Embedding.refl _) fun n => (d n).property.2.some)⟩
  · let t (n : ULift.{u} ℕ) := span q (s n.down)
    have ht : Monotone t := fun _ _ h => span_mono q (hmono h)
    have hle (n : ULift.{u} ℕ) : t n ≤ span q S := span_mono q (Set.subset_iUnion s n.down)
    have eq : span q S = ⨆ n, t n := by
      refine le_antisymm (iSup_le fun f => ?_) (iSup_le hle)
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp f.property
      exact le_iSup_of_le (ULift.up n) (le_iSup_of_le (⟨f.val, hn⟩ : s n) le_rfl)
    have hc := subColimit t ht _ hle eq
    intro i
    rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
    apply (isColimitOfPreserves (homologyFunctor C _ i) hc).hom_ext
    intro n
    let g : n ⟶ ULift.up (n.down+1) := homOfLE (Nat.le_succ n.down)
    have hg : homologyMap ((diagram t ht).map g) i = 0 := (hstep n.down).choose_spec i
    have hw := (subCone t ht _ hle).w g
    simp only [comp_zero, Functor.mapCocone_ι_app]
    rw [← hw, Functor.map_comp]
    change (homologyMap ((diagram t ht).map g) i ≫ _) ≫ 𝟙 _ = 0
    rw [hg, zero_comp, zero_comp]

lemma smallStep (hG : IsSeparator G) {A : Ch C} (i : A ⟶ Y)
    [Mono i] [QuasiIso i] (hi : ¬ IsIso i) :
    ∃ f : testObject G ⟶ Y, QuasiIso (pullback.snd i f) ∧
      ¬ ∃ g : testObject G ⟶ A, g ≫ i = f := by
  rw [hG.isDetector.isIso_iff_of_mono] at hi
  simp only [ObjectProperty.singleton_iff, Function.Surjective, Functor.flip_obj_map, forall_eq',
    not_forall, not_exists] at hi
  obtain ⟨a, h⟩ := hi
  obtain ⟨S, ha, ⟨e⟩, hS⟩ := smallAcyclic hG (cokernel.π i)
    ((monoCoker i).acyclic_X₃ inferInstance) a
  obtain ⟨f, p, hp, he⟩ := span_cover (cokernel.π i) S ⟨a, ha⟩ e
  refine ⟨f, ?_, ?_⟩
  · have w : pullback.snd i f ≫ p = 0 := by
      rw [← cancel_mono (span (cokernel.π i) S).arrow, Category.assoc, he,
        ← pullback.condition_assoc, cokernel.condition, comp_zero, zero_comp]
    have hk : IsLimit (KernelFork.ofι _ w) := by
      refine KernelFork.IsLimit.ofι _ _ ?_ ?_ ?_
      · intro W g hg
        exact pullback.lift (Abelian.monoLift i (g ≫ f)
          (by rw [Category.assoc, ← he, ← Category.assoc, hg, zero_comp])) g (by simp)
      · intros; simp
      · intros; apply (cancel_mono (pullback.snd i f)).mp; simp_all
    have hx : (ShortComplex.mk _ _ w).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ hk }
    exact quasi_of_shortExact hx hS
  · rintro ⟨g, hg⟩
    have hz : (span (cokernel.π i) S).arrow = 0 := by
      rw [← cancel_epi p, he, ← hg, Category.assoc, cokernel.condition, comp_zero, comp_zero]
    have hl : imageSubobject (a ≫ cokernel.π i) ≤ span (cokernel.π i) S :=
      le_iSup_of_le (⟨a, ha⟩ : S) le_rfl
    have hw : a ≫ cokernel.π i = 0 := by
      rw [← imageSubobject_arrow_comp (a ≫ cokernel.π i),
        ← Subobject.ofLE_arrow hl, hz, comp_zero, comp_zero]
    exact h (Abelian.monoLift i a hw) (by simp)

structure PartialLift (Y I : Ch C) where
  A : Subobject Y
  t : (A : Ch C) ⟶ I
  quasi : QuasiIso A.arrow

variable {I : Ch C}

instance : Preorder (PartialLift Y I) where
  le L M := ∃ h : L.A ≤ M.A, Subobject.ofLE _ _ h ≫ M.t = L.t
  le_refl L := ⟨le_rfl, by simp⟩
  le_trans L M N h k := by
    obtain ⟨h, he⟩ := h
    obtain ⟨k, ke⟩ := k
    exact ⟨h.trans k, by rw [← Subobject.ofLE_comp_ofLE _ _ _ h k, Category.assoc, ke, he]⟩

instance : Small.{u} (PartialLift Y I) := by
  apply small_of_injective (f := fun L : PartialLift Y I =>
    (⟨L.A, L.t⟩ : Σ A : Subobject Y, (A : Ch C) ⟶ I))
  rintro ⟨A, t, ht⟩ ⟨B, s, hs⟩ h
  cases h
  rfl

lemma chainBound (c : Set (PartialLift Y I)) (hc : IsChain (· ≤ ·) c) (y : PartialLift Y I)
    (hy : y ∈ c) : ∃ ub, ∀ z ∈ c, z ≤ ub := by
  let J := Shrink.{u} c
  let e := (orderIsoShrink.{u} c).symm
  have : Nonempty J := ⟨e.symm ⟨y, hy⟩⟩
  have : IsDirectedOrder J := ⟨fun i j => by
    obtain ⟨z, hz, hi, hj⟩ := hc.directedOn _ (e i).property _ (e j).property
    exact ⟨e.symm ⟨z,hz⟩, e.le_symm_apply.mpr hi, e.le_symm_apply.mpr hj⟩⟩
  let s (j : J) := (e j).val.A
  have hs : Monotone s := fun _ _ h => (show (e _).val ≤ (e _).val from e.monotone h).choose
  let B := ⨆ j, s j
  let cB := subCone s hs B (le_iSup s)
  have hB : IsColimit cB := subColimit s hs _ _ rfl
  let d : Cocone (diagram s hs) :=
    { pt := I
      ι := { app j := (e j).val.t
             naturality i j f := by
               dsimp only [Functor.const_obj_map, Functor.const_obj_obj]
               rw [Category.comp_id]
               exact (show (e i).val ≤ (e j).val from e.monotone (leOfHom f)).choose_spec } }
  have hq : QuasiIso B.arrow := by
    let a : diagram s hs ⟶ (Functor.const J).obj Y :=
      { app j := (s j).arrow
        naturality _ _ _ := by simp [diagram, subDiagram, MonoOver.forget] }
    have := IsFiltered.isConnected (C := J)
    exact (IsStableUnderColimitsOfShape.condition (W := trivialMono C) _ _ _ _ hB
      (isColimitConstCocone J Y) a (fun j => ⟨inferInstanceAs (Mono (s j).arrow),
        (e j).val.quasi⟩) B.arrow (fun j => by simp [cB, subCone, a])).2
  refine ⟨⟨B, hB.desc d, hq⟩, fun z hz => ?_⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨z, hz⟩
  have H : (e j).val = z := congrArg Subtype.val hj
  rw [← H]
  exact ⟨le_iSup s j, hB.fac d j⟩

def liftOfMono {A : Ch C} (i : A ⟶ Y) [Mono i] [QuasiIso i] (t : A ⟶ I) :
    PartialLift Y I where
  A := Subobject.mk i
  t := (Subobject.underlyingIso i).hom ≫ t
  quasi := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk]
    infer_instance

omit [IsGrothendieckAbelian.{u} C] in
lemma extend_test (hI : (tests G).rlp (0 : I ⟶ 0))
    {A : Ch C} (i : A ⟶ G) [Mono i] [QuasiIso i] (t : A ⟶ I) :
    ∃ u : G ⟶ I, i ≫ u = t := by
  let L := liftOfMono i t
  have : HasLiftingProperty L.A.arrow (0 : I ⟶ 0) := hI _ (show tests G L.A.arrow from
    MorphismProperty.ofHoms.mk (⟨L.A, L.quasi⟩ : { A : Subobject G // QuasiIso A.arrow }))
  let sq : CommSq L.t L.A.arrow (0 : I ⟶ 0) 0 := ⟨by simp⟩
  refine ⟨sq.lift, ?_⟩
  rw [← cancel_epi (Subobject.underlyingIso i).hom, ← Category.assoc,
    Subobject.underlyingIso_hom_comp_eq_mk]
  exact sq.fac_left

/-- A test lift extends a partial lift across the pushout of the pullback
square. If the domain was proper, this contradicts maximality. -/
lemma maximal_top (hG : IsSeparator G) (hI : (tests (testObject G)).rlp (0 : I ⟶ 0))
    (L : PartialLift Y I) (hm : IsMax L) : IsIso L.A.arrow := by
  by_contra hn
  have := L.quasi
  obtain ⟨f, hq, hf⟩ := smallStep hG L.A.arrow hn
  let i := pullback.fst L.A.arrow f
  let j := pullback.snd L.A.arrow f
  obtain ⟨g, hg⟩ := extend_test hI j (i ≫ L.t)
  let p := pushout.desc L.A.arrow f (pullback.condition (f := L.A.arrow) (g := f))
  have hp : Mono p := (IsPushout.of_hasPushout i j).mono_of_isPullback_of_mono
      (IsPullback.of_hasPullback L.A.arrow f) p (by simp [p,i,j]) (by simp [p,i,j])
  have htr : trivialMono C (pushout.inl i j) :=
    (trivialMono C).of_isPushout (IsPushout.of_hasPushout i j) ⟨inferInstanceAs (Mono j), hq⟩
  have hq' : QuasiIso (pushout.inl i j) := htr.2
  have hpq : QuasiIso p := by
    rw [← quasiIso_iff_comp_left (pushout.inl i j) p]
    simpa [p, i, j] using L.quasi
  let M := liftOfMono p (pushout.desc L.t g hg.symm)
  let l := pushout.inl i j ≫ (Subobject.underlyingIso p).inv
  have hl : l ≫ M.A.arrow = L.A.arrow := by simp [l, M, liftOfMono, p, i, j]
  have hle : L.A ≤ M.A := Subobject.le_of_comm l hl
  have hl' : Subobject.ofLE _ _ hle = l := by rw [← cancel_mono M.A.arrow, hl]; simp
  have hLM : L ≤ M := ⟨hle, by rw [hl']; simp [l, M, liftOfMono, i, j]⟩
  obtain ⟨hle', _⟩ := hm hLM
  refine hf ⟨pushout.inr i j ≫ (Subobject.underlyingIso p).inv ≫ Subobject.ofLE _ _ hle', ?_⟩
  simp [M, p, i, j]

theorem kInjective_of_tests (hG : IsSeparator G)
    (hI : (tests (testObject G)).rlp (0 : I ⟶ 0)) : I.IsKInjective := by
  apply kInjective_of_rlp
  intro A B i hi
  have : Mono i := hi.1
  have : QuasiIso i := hi.2
  constructor
  intro t b sq
  let L := liftOfMono i t
  obtain ⟨M, ⟨hle, he⟩, hm⟩ := zorn_le_nonempty_Ici₀ L
    (fun c _ hc y hy => chainBound c hc y hy) L le_rfl
  have := maximal_top hG hI M hm
  refine ⟨⟨{ l := inv M.A.arrow ≫ M.t,
              fac_left := ?_,
              fac_right := (isZero_zero _).eq_of_tgt _ _ }⟩⟩
  rw [← cancel_epi (Subobject.underlyingIso i).hom, ← Category.assoc,
    Subobject.underlyingIso_hom_comp_eq_mk]
  change L.A.arrow ≫ _ = L.t
  rw [← Subobject.ofLE_arrow hle, Category.assoc, IsIso.hom_inv_id_assoc, he]

theorem replacement (K : Ch C) : ∃ (I : Ch C) (f : K ⟶ I), QuasiIso f ∧ I.IsKInjective := by
  let G := separator (Ch C)
  let T := tests (testObject G)
  let fac := (functorialFactorizationData T.rlp.llp T.rlp).factorizationData (0 : K ⟶ 0)
  refine ⟨fac.Z, fac.i, (testCells _ fac.i fac.hi).2, kInjective_of_tests (isSeparator_separator _) ?_⟩
  rw [← (isZero_zero _).eq_of_tgt fac.p 0]
  exact fac.hp

/-- Unbounded replacement in the category of all module sheaves on a scheme. -/
theorem existsReplacement (X : Scheme.{u}) (K : CochainComplex X.Modules ℤ) :
    ∃ (I : CochainComplex X.Modules ℤ) (f : K ⟶ I), QuasiIso f ∧ I.IsKInjective :=
  replacement K

end GeoVolumeTwo.SheafKInjective
