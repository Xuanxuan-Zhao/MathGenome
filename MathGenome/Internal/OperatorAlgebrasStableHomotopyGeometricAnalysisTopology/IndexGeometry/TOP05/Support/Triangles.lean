import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Triangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_7
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_A1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableCones

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.Triangles
open IndexGeometry.TOP05.Sequential Spaces TriangleSpec
set_option maxHeartbeats 800000

theorem additive : TriangleSpec.additive.{u} :=
  JointGeometry.StableExact.Additivity.stablePreadditive

theorem suspensionEquivalence : TriangleSpec.suspensionEquivalence.{u} := by
  obtain ⟨_, _, _, e, _, _, hf, hs, _⟩ := forwardShiftSuspension.{u}
  exact ⟨e,hs,hf⟩

theorem adjunction : TriangleSpec.adjunction.{u} := by
  intro X C
  obtain ⟨D, ⟨h,_⟩, _⟩ := cwComparison X C
  let A := BasedCW.mk X C.val.hausdorff D h
  exact ⟨basedCW_isCGWH A, fun F hf =>
    JointGeometry.StableModels.suspensionSpectrumAdjunctionOmega A F hf⟩

lemma free_ext {X : BasedSpace.{u}} {E : Spectrum.{u}}
    {f g : suspensionSpectrum X ⟶ E} (h : ∀ x, f.level 0 x = g.level 0 x) : f = g := by
  apply SpectrumMap.ext
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro z
    induction z using Cofiber.susInd ((suspensionSpectrum X).stage n) with | h t x =>
      exact (f.commute n t x).trans ((congrArg (fun z => E.structureMap n (suspMk _ t z))
        (ih x)).trans (g.commute n t x).symm)

def invertible {A B : BasedSpace.{u}} (f : BasedMap A B) : Prop :=
  ∃ g : BasedMap B A, Function.LeftInverse g.hom f.hom ∧ Function.RightInverse g.hom f.hom

lemma invertible_susp {A B : BasedSpace.{u}} {f : BasedMap A B} (h : invertible f) :
    invertible (suspMap f) := by
  obtain ⟨g,l,r⟩ := h
  refine ⟨suspMap g, ?_, ?_⟩
  · intro z
    exact Cofiber.susInd A (P := fun x => suspMap g (suspMap f x) = x)
      (fun t x => congrArg (suspMk A t) (l x)) z
  · intro z
    exact Cofiber.susInd B (P := fun x => suspMap f (suspMap g x) = x)
      (fun t x => congrArg (suspMk B t) (r x)) z

lemma free_iso {X : BasedSpace.{u}} {E : Spectrum.{u}} (a : BasedMap X (E.stage 0))
    (ha : invertible a) (hs : ∀ n, invertible (E.structureMap n)) :
    IsIso (suspensionSpectrumExtension a) := by
  let f := suspensionSpectrumExtension a
  have h : ∀ n, invertible (f.level n) := by
    intro n
    induction n with
    | zero => exact ha
    | succ n ih =>
      obtain ⟨b,l,r⟩ := invertible_susp ih
      obtain ⟨c,u,v⟩ := hs n
      exact ⟨b.comp c,fun x => (congrArg b.hom (u (suspMap (f.level n) x))).trans (l x),
        fun x => (congrArg (E.structureMap n).hom (r (c x))).trans (v x)⟩
  choose g l r using h
  let b : E ⟶ suspensionSpectrum X := {
    level := g
    commute := by
      intro n t x
      apply (l (n+1)).injective
      refine (r (n+1) _).trans ((f.commute n t (g n x)).trans ?_).symm
      exact congrArg (fun z => E.structureMap n (suspMk _ t z)) (r n x) }
  exact ⟨⟨b, SpectrumMap.ext l, SpectrumMap.ext r⟩⟩

def liftIso {A B : ConvenientSpectrum.{u}} (f : A.obj ⟶ B.obj) (h : IsIso f) : A ≅ B where
  hom := ⟨f⟩
  inv := ⟨inv f⟩
  hom_inv_id := ObjectProperty.hom_ext _ (IsIso.hom_inv_id f)
  inv_hom_id := ObjectProperty.hom_ext _ (IsIso.inv_hom_id f)

lemma swap_iso (X : BasedSpace.{u}) (n : ℕ) :
    invertible ((suspendedSpectrum (suspensionSpectrum X)).structureMap n) := by
  let b := (suspendedSpectrum (suspensionSpectrum X)).structureMap n
  have h : Function.LeftInverse b.hom b.hom := by
    intro z
    induction z using Quot.ind with
    | mk p =>
      obtain ⟨t,y⟩ := p
      induction y using Quot.ind with
      | mk q => rfl
  exact ⟨b,h,h⟩

lemma cone_iso {X Y : Objects.{u}} (f : BasedMap X.val Y.val) (n : ℕ) :
    invertible ((mappingCofiber (freeMap (X := X) (Y := Y) f).hom).structureMap n) := by
  let g := (freeMap (X := X) (Y := Y) f).hom
  let b := (mappingCofiber g).structureMap n
  obtain ⟨e,hp,hl,hr⟩ := Cofiber.commute (g.level n)
  have he : ∀ x, e x = b x := by
    intro z
    refine Cofiber.susInd _ (P := fun z => e z = b z) ?_ z
    intro t w
    refine Cofiber.coneInd (g.level n) (P := fun w => e (suspMk _ t w) = b (suspMk _ t w)) ?_ ?_ w
    · exact hl t
    · exact hr t
  refine ⟨⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr hp.symm⟩,?_,?_⟩
  · intro x
    exact e.symm_apply_eq.mpr (he x).symm
  · intro x
    exact (he (e.symm x)).symm.trans (e.apply_symm_apply x)

lemma invId (X : BasedSpace.{u}) : invertible (BasedMap.id X) :=
  ⟨.id _,fun _ => rfl, fun _ => rfl⟩

theorem freeCofiber : TriangleSpec.freeCofiber.{u} := by
  intro X Y f
  let A : Objects := ⟨suspension X.val, suspension_isCGWH _ X.property⟩
  let C : Objects := ⟨mappingCone f,Cofiber.convenient f X.property Y.property⟩
  let g := freeMap (X := X) (Y := Y) f
  let a := suspensionSpectrumExtension (E := suspendedSpectrum (suspensionSpectrum X.val))
    (BasedMap.id A.val)
  let b := suspensionSpectrumExtension (E := mappingCofiber g.hom) (BasedMap.id C.val)
  have ha : IsIso a := free_iso _ (invId _) (swap_iso X.val)
  have hb : IsIso b := free_iso _ (invId _) (cone_iso (X := X) (Y := Y) f)
  have hr := StableCones.reflectionIso g
  refine ⟨C.property,Cofiber.boundary f,⟨fun _ => rfl,fun _ _ => rfl⟩,
    liftIso a ha, liftIso (b ≫ StableConesSpec.reflection g) (IsIso.comp_isIso' hb hr),
    fun _ => rfl,?_,?_⟩
  · apply ObjectProperty.hom_ext _
    exact free_ext (fun _ => rfl)
  · apply ObjectProperty.hom_ext _
    apply free_ext
    intro z
    induction z using Quot.ind with
    | mk w => rcases w with y|⟨t,x⟩ <;> rfl

open JointGeometry.CWReplacement.Specs JointGeometry.StableExact
open JointGeometry.StableExact.Biproducts
open JointGeometry.StableExact
variable [Preadditive (stableCategory.{u})]

def out {A B C : stableCategory.{u}} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  ∀ T : stableCategory.{u}, Function.Exact (fun a : C ⟶ T => g ≫ a) (fun b : B ⟶ T => f ≫ b)

theorem cwOut {E F : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (hE : HasCWStructure E.obj) (hF : HasCWStructure F.obj) :
    out (L.map f) (L.map (convenientCofiberInclusion f)) ∧
    out (L.map (convenientCofiberInclusion f)) (L.map (convenientBoundary f)) ∧
    out (L.map (convenientBoundary f)) (L.map (convenientSuspendedMap f)) := by
  obtain ⟨Q, η, h⟩ := spectrification.{u}
  have H (T : ConvenientSpectrum.{u}) := cofiberOmegaMaps f (Q.obj T) hE hF (h T).1
  refine ⟨fun T => ?_, fun T => ?_, fun T => ?_⟩
  all_goals obtain ⟨T,rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective T
  · exact firstCohomologyExact_of_cwOmegaMaps JointGeometry.StableModels.cwOmegaMaps f
      hE hF (h T).1 (η.app T) (h T).2
  · exact cofiberTermExact_of_strictRepresentatives JointGeometry.StableModels.cwOmegaMaps f
      hF (h T).1 (H T).1 (η.app T) (h T).2
  · refine suspensionTermExact_of_strictRepresentatives f
      (suspensionOmegaMaps E _ hE (h T).1).1 ?_ (η.app T) (h T).2
    intro a ha
    apply ((H T).2 a (constantConvenientMap _ _)).mp
    rw [localizationMap_constant, ha]

section
variable {D : Type*} [Category* D] [Preadditive D]
  {A B C A' B' C' : D} {f : A ⟶ B} {g : B ⟶ C} {f' : A' ⟶ B'} {g' : B' ⟶ C'}

lemma transportOut (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (u : f ≫ b.hom = a.hom ≫ f') (v : g ≫ c.hom = b.hom ≫ g') (T : D)
    (h : Function.Exact (fun z : C ⟶ T => g ≫ z) (fun y : B ⟶ T => f ≫ y)) :
    Function.Exact (fun z : C' ⟶ T => g' ≫ z) (fun y : B' ⟶ T => f' ≫ y) := by
  intro y
  change f' ≫ y = 0 ↔ ∃ z, g' ≫ z = y
  constructor
  · intro hy
    obtain ⟨z,hz⟩ := (h (b.hom ≫ y)).mp (by
      change f ≫ b.hom ≫ y = 0
      rw [← Category.assoc,u,Category.assoc,hy,comp_zero])
    refine ⟨c.inv ≫ z, (cancel_epi b.hom).mp ?_⟩
    rw [← Category.assoc, ← v, Category.assoc, Iso.hom_inv_id_assoc]
    exact hz
  · rintro ⟨z,rfl⟩
    apply (cancel_epi a.hom).mp
    rw [← Category.assoc, ← u, Category.assoc, ← Category.assoc b.hom, ← v,
      Category.assoc g, comp_zero]
    exact (h _).mpr ⟨_,rfl⟩
end

open JointGeometry.StableExcision JointGeometry.StableExcision.Specs
open private cofiberInclusion_natural cofiberBoundary_natural suspendedMap_square
  suspension_preserves_stableEquivalence from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

variable {E F E' F' : ConvenientSpectrum.{u}} {f : E ⟶ F} {f' : E' ⟶ F'}

lemma coneEquivalence (a : E ⟶ E') (b : F ⟶ F') (w : f.hom ≫ b.hom = a.hom ≫ f'.hom)
    (ha : convenientStableEquivalence a) (hb : convenientStableEquivalence b) :
    stableEquivalence (cofiberMap a.hom b.hom w) := by
  intro j
  let P := stablePiFunctor j
  have sq {X Y Z U : Spectrum.{u}} {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ U} {s : U ⟶ Z}
      (h : p ≫ q = r ≫ s) :
      (P.map q).hom.comp (P.map p).hom = (P.map s).hom.comp (P.map r).hom :=
    congrArg AddCommGrpCat.Hom.hom
      (show P.map p ≫ P.map q = P.map r ≫ P.map s by rw [← P.map_comp, ← P.map_comp,h])
  change IsIso (P.map (cofiberMap a.hom b.hom w))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (P.map f.hom).hom (P.map (cofiberInclusion f.hom)).hom
    (P.map (cofiberBoundary f.hom)).hom (P.map (suspendedMap f.hom)).hom
    (P.map f'.hom).hom (P.map (cofiberInclusion f'.hom)).hom
    (P.map (cofiberBoundary f'.hom)).hom (P.map (suspendedMap f'.hom)).hom
    (P.map a.hom).hom (P.map b.hom).hom (P.map (cofiberMap a.hom b.hom w)).hom
    (P.map (suspendedMap a.hom)).hom (P.map (suspendedMap b.hom)).hom
    (sq w.symm) (sq (cofiberInclusion_natural _ _ w))
    (sq (cofiberBoundary_natural _ _ w).symm) (sq (suspendedMap_square _ _ w).symm)
    (stableCofiber_exact_at_target _ _) (stableCofiber_exact_at_cone _ _)
    (stableCofiber_exact_at_suspension _ _) (stableCofiber_exact_at_target _ _)
    (stableCofiber_exact_at_cone _ _) (stableCofiber_exact_at_suspension _ _)
    ((ConcreteCategory.isIso_iff_bijective _).mp (ha j)).2
    ((ConcreteCategory.isIso_iff_bijective _).mp (hb j))
    ((ConcreteCategory.isIso_iff_bijective _).mp (suspension_preserves_stableEquivalence a ha j))
    ((ConcreteCategory.isIso_iff_bijective _).mp (suspension_preserves_stableEquivalence b hb j)).1

lemma out_iff {A B C A' B' C' : stableCategory.{u}}
    {p : A ⟶ B} {q : B ⟶ C} {p' : A' ⟶ B'} {q' : B' ⟶ C'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    (ha : IsIso a) (hb : IsIso b) (hc : IsIso c)
    (u : p ≫ b = a ≫ p') (v : q ≫ c = b ≫ q') :
    out p q ↔ out p' q' := by
  constructor
  · exact fun h T => transportOut (asIso a) (asIso b) (asIso c) u v T (h T)
  · intro h T
    refine transportOut (asIso a).symm (asIso b).symm (asIso c).symm ?_ ?_ T (h T)
    · change p' ≫ inv b = inv a ≫ p
      apply (cancel_epi a).mp
      rw [IsIso.hom_inv_id_assoc, ← Category.assoc, ← u, Category.assoc,
        IsIso.hom_inv_id,Category.comp_id]
    · change q' ≫ inv c = inv b ≫ q
      apply (cancel_epi b).mp
      rw [IsIso.hom_inv_id_assoc, ← Category.assoc, ← v, Category.assoc,
        IsIso.hom_inv_id,Category.comp_id]

def sequenceOut (f : E ⟶ F) : Prop :=
  out (L.map f) (L.map (convenientCofiberInclusion f)) ∧
  out (L.map (convenientCofiberInclusion f)) (L.map (convenientBoundary f)) ∧
  out (L.map (convenientBoundary f)) (L.map (convenientSuspendedMap f))

open StableConesSpec
lemma coneMapExists (a : E ⟶ E') (b : F ⟶ F') (w : f ≫ b = a ≫ f')
    : ∃ c : convenientMappingCofiber f ⟶ convenientMappingCofiber f',
      (convenientStableEquivalence a → convenientStableEquivalence b → convenientStableEquivalence c) ∧ convenientCofiberInclusion f ≫ c =
        b ≫ convenientCofiberInclusion f' ∧
      convenientBoundary f ≫ convenientSuspendedMap a = c ≫ convenientBoundary f' := by
  have h : f.hom ≫ b.hom = a.hom ≫ f'.hom := congrArg (fun k => k.hom) w
  have hr := StableCones.reflectionIso f
  have ht := StableCones.reflectionIso f'
  let m := cofiberMap a.hom b.hom h
  let r := inv (reflection f)
  let c : convenientMappingCofiber f ⟶ convenientMappingCofiber f' :=
    ⟨r ≫ m ≫ reflection f'⟩
  have fac : reflection f ≫ c.hom = m ≫ reflection f' := IsIso.hom_inv_id_assoc (reflection f) (m ≫ reflection f')
  refine ⟨c,?_,?_,?_⟩
  · intro ha hb j
    let P := stablePiFunctor j
    have hm : IsIso (P.map m) := coneEquivalence a b h ha hb j
    change IsIso (P.map (inv (reflection f) ≫ m ≫ reflection f'))
    rw [P.map_comp,P.map_comp]
    infer_instance
  · apply ObjectProperty.hom_ext _
    change (cofiberInclusion f.hom ≫ reflection f) ≫ c.hom =
      b.hom ≫ cofiberInclusion f'.hom ≫ reflection f'
    exact congrArg (fun k => cofiberInclusion f.hom ≫ k) fac
  · apply ObjectProperty.hom_ext _
    apply (cancel_epi (reflection f)).mp
    have bd {U V : ConvenientSpectrum.{u}} (k : U ⟶ V) :
        reflection k ≫ (convenientBoundary k).hom = cofiberBoundary k.hom :=
      spectrumReflectionDesc_fac _ (F := convenientSuspension U) _
    change reflection f ≫ (convenientBoundary f).hom ≫ suspendedMap a.hom =
      reflection f ≫ c.hom ≫ (convenientBoundary f').hom
    exact (cofiberBoundary_natural _ _ h).trans (congrArg (fun k => m ≫ k) (bd f').symm) |>.trans
      (congrArg (fun k => k ≫ (convenientBoundary f').hom) fac.symm)

lemma compareOut (a : E ⟶ E') (b : F ⟶ F') (w : f ≫ b = a ≫ f')
    (ha : convenientStableEquivalence a) (hb : convenientStableEquivalence b) :
    sequenceOut f ↔ sequenceOut f' := by
  obtain ⟨c,hw,i,d⟩ := coneMapExists a b w
  have hc := hw ha hb
  have sw : convenientSuspendedMap f ≫ convenientSuspendedMap b =
      convenientSuspendedMap a ≫ convenientSuspendedMap f' :=
    ObjectProperty.hom_ext _ (suspendedMap_square _ _ (congrArg (fun k => k.hom) w))
  have iso {U V : ConvenientSpectrum.{u}} {k : U ⟶ V} (hk : convenientStableEquivalence k) :
      IsIso (L.map k) := convenientStableEquivalence.Q_inverts _ hk
  have sa : IsIso (L.map (convenientSuspendedMap a)) :=
    iso (k := convenientSuspendedMap a) (suspension_preserves_stableEquivalence a ha)
  have sb : IsIso (L.map (convenientSuspendedMap b)) :=
    iso (k := convenientSuspendedMap b) (suspension_preserves_stableEquivalence b hb)
  have W := congrArg L.map w
  have I' := congrArg L.map i
  have D := congrArg L.map d
  have S := congrArg L.map sw
  simp only [Functor.map_comp] at W I' D S
  exact and_congr (out_iff (iso ha) (iso hb) (iso hc) W I')
    (and_congr (out_iff (iso hb) (iso hc) sa I' D) (out_iff (iso hc) sa sb D S))

open private cylinderEndpoint cylinderProjection cylinderProjection_stable
  cylinderEndpoint_projection homotopyFromCylinder cwAdmitsSpectrumLifts mappingPathLiftMap
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

lemma homotopicOut {g : E ⟶ F} (h : SpectrumHomotopy f.hom g.hom) :
    sequenceOut f ↔ sequenceOut g := by
  let k := homotopyFromCylinder (f := f) (g := g) h
  have w (t : I) : convenientStableEquivalence (cylinderEndpoint E t) := by
    intro j
    let P := stablePiFunctor j
    have hp : IsIso (P.map (cylinderProjection E).hom) := cylinderProjection_stable E j
    have he : (cylinderEndpoint E t).hom ≫ (cylinderProjection E).hom = 𝟙 E.obj :=
      congrArg (fun r => r.hom) (cylinderEndpoint_projection E t)
    have hc : IsIso (P.map (cylinderEndpoint E t).hom ≫ P.map (cylinderProjection E).hom) := by
      rw [← P.map_comp,he,P.map_id]
      infer_instance
    exact IsIso.of_isIso_comp_right (P.map (cylinderEndpoint E t).hom) (P.map (cylinderProjection E).hom)
  have hi : convenientStableEquivalence (𝟙 F) := by
    intro j
    exact (stablePiFunctor j).map_isIso (𝟙 F.obj)
  have h₀ : f ≫ 𝟙 F = cylinderEndpoint E 0 ≫ k :=
    ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x => ((h.level n).apply_zero x).symm)
  have h₁ : g ≫ 𝟙 F = cylinderEndpoint E 1 ≫ k :=
    ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x => ((h.level n).apply_one x).symm)
  exact (compareOut _ _ h₀ (w 0) hi).trans (compareOut _ _ h₁ (w 1) hi).symm

theorem mappingOut (f : E ⟶ F) : sequenceOut f := by
  obtain ⟨A,a,hA,_,ha⟩ := JointGeometry.CWReplacement.cwReplacement E
  obtain ⟨B,b,hB,hb',hb⟩ := JointGeometry.CWReplacement.cwReplacement F
  obtain ⟨k,⟨H⟩⟩ := mappingPathLiftMap b.hom (cwAdmitsSpectrumLifts hA) hb' (a ≫ f).hom
  let g : A ⟶ B := ⟨k⟩
  have hi (U : ConvenientSpectrum.{u}) : convenientStableEquivalence (𝟙 U) :=
    fun j => (stablePiFunctor j).map_isIso (𝟙 U.obj)
  have h₁ : sequenceOut (g ≫ b) :=
    (compareOut (𝟙 A) b (Category.id_comp (g ≫ b)).symm (hi A) hb).mp (cwOut g hA hB)
  have h₂ := (homotopicOut (f := g ≫ b) (g := a ≫ f) H).mp h₁
  exact (compareOut a (𝟙 F) (Category.comp_id (a ≫ f)) ha (hi F)).mp h₂

lemma splitBoundary (f : E ⟶ F) (hf : L.map f = 0) :
    ∃ s, s ≫ L.map (convenientBoundary f) = 𝟙 _ := by
  obtain ⟨e,⟨α⟩,_⟩ := suspensionEquivalence.{u}
  have hs : L.map (convenientSuspendedMap f) = 0 := by
    apply (cancel_mono (α.hom.app F)).mp
    change (suspensionFunctor ⋙ L).map f ≫ α.hom.app F = _
    rw [α.hom.naturality,Functor.comp_map,hf]
    have hz : e.functor.PreservesZeroMorphisms := by infer_instance
    exact (congrArg (fun k => α.hom.app E ≫ k) (e.functor.map_zero _ _)).trans (comp_zero.trans zero_comp.symm)
  let i := L.map (convenientCofiberInclusion f)
  let d := L.map (convenientBoundary f)
  obtain ⟨h,k,l⟩ := mappingOut f
  obtain ⟨r,hr⟩ := (h _ (𝟙 _)).mp (by simpa using hf)
  change i ≫ r = 𝟙 _ at hr
  obtain ⟨s,hs'⟩ := (k _ (𝟙 _ - r ≫ i)).mp (by
    change i ≫ (𝟙 _ - r ≫ i) = 0
    rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,hr,Category.id_comp,sub_self])
  change d ≫ s = 𝟙 _ - r ≫ i at hs'
  have h0 : i ≫ d = 0 := localizedCofiberBoundary_comp f
  obtain ⟨t,ht⟩ := (l _ (s ≫ d - 𝟙 _)).mp (by
    change d ≫ (s ≫ d - 𝟙 _) = 0
    rw [Preadditive.comp_sub,← Category.assoc,hs',Preadditive.sub_comp,Category.assoc,
      h0,comp_zero,sub_zero,Category.id_comp,Category.comp_id,sub_self])
  change L.map (convenientSuspendedMap f) ≫ t = s ≫ d - 𝟙 _ at ht
  rw [hs,zero_comp] at ht
  exact ⟨s,sub_eq_zero.mp ht.symm⟩

lemma strictLift {W : ConvenientSpectrum.{u}} (f : E ⟶ F) (x : W ⟶ E)
    (h : L.map x ≫ L.map f = 0) :
    ∃ y, y ≫ L.map (convenientBoundary f) = L.map (convenientSuspendedMap x) := by
  obtain ⟨s,hs⟩ := splitBoundary (x ≫ f) (by rw [L.map_comp,h])
  obtain ⟨c,_,_,d⟩ := coneMapExists x (𝟙 F) (Category.comp_id (x ≫ f))
  refine ⟨s ≫ L.map c,?_⟩
  rw [Category.assoc,← L.map_comp,← d,L.map_comp,← Category.assoc,hs,Category.id_comp]

section Shift
variable (e : stableCategory.{u} ≌ stableCategory.{u})
  (α : suspensionFunctor ⋙ L ≅ L ⋙ e.functor)

lemma liftCW {W : ConvenientSpectrum.{u}} (hw : HasCWStructure W.obj)
    (f : E ⟶ F) (x : L.obj W ⟶ L.obj E) (h : x ≫ L.map f = 0) :
    ∃ y, y ≫ L.map (convenientBoundary f) ≫ α.hom.app E = e.functor.map x := by
  obtain ⟨Q,η,H⟩ := spectrification.{u}
  obtain ⟨a,ha⟩ := (JointGeometry.StableModels.cwOmegaMaps W _ hw (H E).1).1
    (x ≫ L.map (η.app E))
  change L.map a = x ≫ L.map (η.app E) at ha
  obtain ⟨y,hy⟩ := strictLift (Q.map f) a (by
    rw [ha,Category.assoc,← L.map_comp,← η.naturality,Functor.id_map,L.map_comp,
      ← Category.assoc,h,zero_comp])
  obtain ⟨c,hc,_,d⟩ := coneMapExists (η.app E) (η.app F) (show f ≫ _ = _ from η.naturality f)
  have ic : IsIso (L.map c) := convenientStableEquivalence.Q_inverts _ (hc (H E).2 (H F).2)
  have ie : IsIso (L.map (η.app E)) := convenientStableEquivalence.Q_inverts _ (H E).2
  refine ⟨α.inv.app W ≫ y ≫ inv (L.map c),?_⟩
  apply (cancel_mono (e.functor.map (L.map (η.app E)))).mp
  have nat {A B : ConvenientSpectrum.{u}} (k : A ⟶ B) :
      α.hom.app A ≫ e.functor.map (L.map k) =
      L.map (convenientSuspendedMap k) ≫ α.hom.app B := (α.hom.naturality k).symm
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc (L.map (convenientBoundary f)), nat,← Category.assoc (L.map (convenientBoundary f)),← L.map_comp,d,L.map_comp,
    Category.assoc (L.map c),IsIso.inv_hom_id_assoc,← Category.assoc y,hy,
    ← nat,Iso.inv_hom_id_assoc (α.app W),ha,Functor.map_comp]

lemma boundaryLift (f : E ⟶ F) {T : stableCategory.{u}} (x : T ⟶ L.obj (convenientSuspension E))
    (hx : x ≫ L.map (convenientSuspendedMap f) = 0) :
    ∃ y, y ≫ L.map (convenientBoundary f) = x := by
  obtain ⟨e,⟨α⟩,_⟩ := suspensionEquivalence.{u}
  obtain ⟨A,hA⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective
    (e.inverse.obj T)
  obtain ⟨W,w,hw,_,hs⟩ := JointGeometry.CWReplacement.cwReplacement A
  have wi : IsIso (L.map w) := convenientStableEquivalence.Q_inverts _ hs
  let b : e.functor.obj (L.obj W) ≅ T :=
    e.functor.mapIso (asIso (L.map w) ≪≫ eqToIso hA) ≪≫ e.counitIso.app T
  obtain ⟨a,ha⟩ := e.functor.map_surjective (b.hom ≫ x ≫ α.hom.app E)
  have hz : a ≫ L.map f = 0 := by
    apply e.functor.map_injective
    have hn : α.hom.app E ≫ e.functor.map (L.map f) =
        L.map (convenientSuspendedMap f) ≫ α.hom.app F := (α.hom.naturality f).symm
    erw [Functor.map_comp,ha,Category.assoc b.hom,Category.assoc x,hn,← Category.assoc x,hx,
      zero_comp,comp_zero,Functor.map_zero]
  obtain ⟨y,hy⟩ := liftCW e α hw f a hz
  refine ⟨b.inv ≫ y,(cancel_mono (α.hom.app E)).mp ?_⟩
  erw [Category.assoc b.inv y,Category.assoc b.inv (y ≫ _),Category.assoc y,hy,ha,Iso.inv_hom_id_assoc b]; rfl
end Shift

def raw (f : E ⟶ F) : ConvenientSpectrum.{u} := ⟨mappingCofiber f.hom, fun n =>
  StableCones.coneCGWH _ (E.property n) (F.property n)⟩
def inc (f : E ⟶ F) : F ⟶ raw f := ⟨cofiberInclusion f.hom⟩
def bd (f : E ⟶ F) : raw f ⟶ convenientSuspension E := ⟨cofiberBoundary f.hom⟩
def reflCone (f : E ⟶ F) : raw f ≅ convenientMappingCofiber f :=
  liftIso (reflection f) (StableCones.reflectionIso f)

open private clamp continuous_clamp clamp_coe from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
open private clamp_eq_zero_of_nonpos clamp_eq_one_of_one_le reverseSuspendedSpectrum from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision
open Cofiber (susPt susZero susOne)

def rotated {X Y : BasedSpace.{u}} (a : BasedMap X Y) :
    C(I × mappingCone (coneInclusion a), suspension Y) := by
  let A : C(I × Y,suspension Y) := ⟨_,continuous_suspMk Y⟩
  let B : C(I × I × X,suspension Y) :=
    ⟨fun z => suspMk Y (clamp ((z.1 : ℝ) - z.2.1)) (a z.2.2),
      (continuous_suspMk Y).comp ((continuous_clamp.comp (by fun_prop)).prodMk
        (a.hom.continuous.comp continuous_snd.snd))⟩
  let G := Cofiber.family a A B (by
    intro s x
    exact congrArg (fun t => suspMk Y t (a x))
      ((congrArg clamp (sub_zero (s : ℝ))).trans (clamp_coe s))) (by
    intro s x
    change suspMk Y (clamp ((s : ℝ) - 1)) (a x) = suspMk Y s Y.point
    rw [clamp_eq_zero_of_nonpos (sub_nonpos.mpr s.property.2),susZero,susPt]) (by
    intro s t
    change suspMk Y _ (a X.point) = suspMk Y s Y.point
    rw [a.point_eq,susPt,susPt])
  let D : C(I × I × Y,suspension Y) :=
    ⟨fun z => suspMk Y (clamp ((z.1 : ℝ) + z.2.1)) z.2.2,
      (continuous_suspMk Y).comp ((continuous_clamp.comp (by fun_prop)).prodMk continuous_snd.snd)⟩
  exact Cofiber.family (coneInclusion a) G D (by
    intro s y
    exact congrArg (fun t => suspMk Y t y)
      ((congrArg clamp (add_zero (s : ℝ))).trans (clamp_coe s))) (by
    intro s y
    change suspMk Y (clamp ((s : ℝ) + 1)) y = suspMk Y s Y.point
    rw [clamp_eq_one_of_one_le (le_add_of_nonneg_left s.property.1),susOne,susPt]) (by
    intro s t
    exact (susPt Y _).trans (susPt Y s).symm)

def collapse (f : E ⟶ F) : raw (inc f) ⟶ convenientSuspension E :=
  ⟨cofiberOfInclusion f.hom⟩
def reverse (E : ConvenientSpectrum.{u}) : convenientSuspension E ⟶ convenientSuspension E :=
  ⟨reverseSuspendedSpectrum E.obj⟩

def rotation (f : E ⟶ F) :
    SpectrumHomotopy (bd (inc f)).hom
      (collapse f ≫ reverse E ≫ convenientSuspendedMap f).hom where
  level n := {
    toContinuousMap := rotated (f.hom.level n)
    map_zero_left := by
      intro z
      let Y := F.obj.stage n
      induction z using Quot.ind with
      | mk p =>
        rcases p with y|⟨t,y⟩
        · induction y using Quot.ind with
          | mk q =>
            rcases q with y|⟨t,x⟩
            · exact susZero Y y
            · change suspMk Y (clamp (0 - (t : ℝ))) _ = (suspension Y).point
              rw [clamp_eq_zero_of_nonpos (sub_nonpos.mpr t.property.1),susZero]
        · exact congrArg (fun s => suspMk Y s y)
            ((congrArg clamp (zero_add (t : ℝ))).trans (clamp_coe t))
    map_one_left := by
      intro z
      let Y := F.obj.stage n
      have hp := ((reverse E ≫ convenientSuspendedMap f).hom.level n).point_eq
      induction z using Quot.ind with
      | mk p =>
        rcases p with y|⟨t,y⟩
        · induction y using Quot.ind with
          | mk q =>
            rcases q with y|⟨t,x⟩
            · exact (susOne Y y).trans hp.symm
            · exact congrArg (fun s => suspMk Y s (f.hom.level n x)) (clamp_coe (unitInterval.symm t))
        · change suspMk Y (clamp (1 + (t : ℝ))) y = _
          rw [clamp_eq_one_of_one_le (le_add_of_nonneg_right t.property.1)]
          exact (susOne Y y).trans hp.symm
    prop' := by
      rintro s _ (rfl : _ = _)
      exact susPt (F.obj.stage n) s }
  commute n s t z := by
    induction z using Quot.ind with
    | mk p =>
      rcases p with y|⟨u,y⟩
      · induction y using Quot.ind with
        | mk q =>
          rcases q with y|⟨u,x⟩
          · rfl
          · exact congrArg (suspMk _ (clamp ((s : ℝ) - u))) (f.hom.commute n t x)
      · rfl

lemma rawLift (f : E ⟶ F) {T : stableCategory.{u}} (x : T ⟶ L.obj (convenientSuspension E))
    (hx : x ≫ L.map (convenientSuspendedMap f) = 0) :
    ∃ y, y ≫ L.map (bd f) = x := by
  obtain ⟨y,hy⟩ := boundaryLift f x hx
  have h : (reflCone f).hom ≫ convenientBoundary f = bd f :=
    ObjectProperty.hom_ext _ (spectrumReflectionDesc_fac _ (F := convenientSuspension E) _)
  refine ⟨y ≫ L.map (reflCone f).inv,?_⟩
  rw [← h,L.map_comp,Category.assoc,← Category.assoc (L.map _),← L.map_comp,
    Iso.inv_hom_id,L.map_id,Category.id_comp,hy]

lemma firstLift (f : E ⟶ F) {T : stableCategory.{u}} (x : T ⟶ L.obj F)
    (hx : x ≫ L.map (inc f) = 0) : ∃ y, y ≫ L.map f = x := by
  obtain ⟨e,⟨α⟩,_⟩ := suspensionEquivalence.{u}
  have nat {A B : ConvenientSpectrum.{u}} (k : A ⟶ B) :
      α.hom.app A ≫ e.functor.map (L.map k) =
      L.map (convenientSuspendedMap k) ≫ α.hom.app B := (α.hom.naturality k).symm
  have hz : (e.functor.map x ≫ α.inv.app F) ≫ L.map (convenientSuspendedMap (inc f)) = 0 := by
    apply (cancel_mono (α.hom.app (raw f))).mp
    erw [Category.assoc (e.functor.map x ≫ _), ← nat,Category.assoc (e.functor.map x),
      Iso.inv_hom_id_assoc (α.app F),← Functor.map_comp,hx,Functor.map_zero,zero_comp]
  obtain ⟨z,hz'⟩ := rawLift (inc f) _ hz
  have rot : L.map (bd (inc f)) =
      L.map (collapse f) ≫ L.map (reverse E) ≫ L.map (convenientSuspendedMap f) := by
    rw [← L.map_comp, ← L.map_comp]
    exact JointGeometry.StableModels.localized_maps_eq_of_homotopy (rotation f)
  rw [rot] at hz'
  obtain ⟨y,hy⟩ := e.functor.map_surjective (z ≫ L.map (collapse f) ≫ L.map (reverse E) ≫ α.hom.app E)
  refine ⟨y,e.functor.map_injective ?_⟩
  erw [Functor.map_comp,hy,Category.assoc z,Category.assoc (L.map (collapse f)),
    Category.assoc (L.map (reverse E)),nat,← Category.assoc (L.map (reverse E)),
    ← Category.assoc (L.map (collapse f)) _ (α.hom.app F),← Category.assoc z _ (α.hom.app F),
    hz',Category.assoc (e.functor.map x),Iso.inv_hom_id (α.app F),Category.comp_id]

lemma firstReflected (f : E ⟶ F) {T : stableCategory.{u}} (x : T ⟶ L.obj F)
    (hx : x ≫ L.map (convenientCofiberInclusion f) = 0) : ∃ y, y ≫ L.map f = x := by
  apply firstLift f
  apply (cancel_mono (L.mapIso (reflCone f)).hom).mp
  change (x ≫ L.map (inc f)) ≫ L.map (reflCone f).hom = _
  rw [Category.assoc,← L.map_comp,zero_comp]
  exact hx

lemma secondLift (f : E ⟶ F) {T : stableCategory.{u}}
    (x : T ⟶ L.obj (convenientMappingCofiber f))
    (hx : x ≫ L.map (convenientBoundary f) = 0) :
    ∃ y, y ≫ L.map (convenientCofiberInclusion f) = x := by
  let r := reflCone f
  have h : r.hom ≫ convenientBoundary f = bd f :=
    ObjectProperty.hom_ext _ (spectrumReflectionDesc_fac _ (F := convenientSuspension E) _)
  have hc : IsIso (L.map (collapse f)) :=
    convenientStableEquivalence.Q_inverts _ (cofiberOfInclusion_stableEquivalence f.hom)
  have hi : inc (inc f) ≫ collapse f = bd f := ObjectProperty.hom_ext _ (SpectrumMap.ext fun _ _ => rfl)
  have hz : (x ≫ L.map r.inv) ≫ L.map (inc (inc f)) = 0 := by
    apply (cancel_mono (L.map (collapse f))).mp
    rw [Category.assoc,← L.map_comp,hi,← h,Category.assoc,← L.map_comp,← Category.assoc,
      r.inv_hom_id,Category.id_comp,hx,zero_comp]
  obtain ⟨y,hy⟩ := firstLift (inc f) _ hz
  refine ⟨y,?_⟩
  change y ≫ L.map (inc f ≫ r.hom) = x
  rw [L.map_comp,← Category.assoc,hy,Category.assoc,← L.map_comp,r.inv_hom_id,L.map_id,Category.comp_id]

lemma makePair {A B C : stableCategory.{u}} {a : A ⟶ B} {b : B ⟶ C}
    (h : out a b) (l : ∀ {T : stableCategory.{u}} (x : T ⟶ B), x ≫ b = 0 → ∃ y, y ≫ a = x) :
    pair a b := by
  intro T
  refine ⟨h T,fun x => ⟨l x,?_⟩⟩
  rintro ⟨y,rfl⟩
  have hz : a ≫ b = 0 := (h C b).mpr ⟨𝟙 _,Category.comp_id b⟩
  change (y ≫ a) ≫ b = 0
  rw [Category.assoc,hz,comp_zero]

omit [Preadditive (stableCategory.{u})] in
theorem exactness : TriangleSpec.exactness.{u} := by
  intro p E F f
  letI := p
  obtain ⟨h,k,l⟩ := mappingOut f
  exact ⟨makePair h (firstReflected f),makePair k (secondLift f),makePair l (boundaryLift f)⟩

omit [Preadditive (stableCategory.{u})] in
/-- A localized arrow can be completed using a strict cone after changing the
endpoints by isomorphisms. This also covers arrows given as zigzags. -/
theorem strictRepresentative {A B : stableCategory.{u}} (a : A ⟶ B) :
    ∃ (X Y : ConvenientSpectrum.{u}) (f : X ⟶ Y)
      (s : L.obj X ≅ A) (t : B ≅ L.obj Y), L.map f = s.hom ≫ a ≫ t.hom := by
  obtain ⟨E,rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective A
  obtain ⟨F,rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective B
  obtain ⟨X,q,hX,_,hq⟩ := JointGeometry.CWReplacement.cwReplacement E
  obtain ⟨Q,η,h⟩ := spectrification.{u}
  have iq : IsIso (L.map q) := convenientStableEquivalence.Q_inverts _ hq
  have it : IsIso (L.map (η.app F)) := convenientStableEquivalence.Q_inverts _ (h F).2
  obtain ⟨f,hf⟩ := (JointGeometry.StableModels.cwOmegaMaps X _ hX (h F).1).1
    (L.map q ≫ a ≫ L.map (η.app F))
  let s := asIso (L.map q)
  let t := asIso (L.map (η.app F))
  exact ⟨X,Q.obj F,f,s,t,hf⟩

end IndexGeometry.TOP05.Triangles

namespace IndexGeometry.TOP05.Triangles
open IndexGeometry.TOP05.Sequential Spaces TriangleSpec
set_option maxHeartbeats 800000
section
variable {D : Type*} [Category* D] (P : D ⥤ AddCommGrpCat.{u}) (A : D)

def represents : Prop :=
  ∃ x : P.obj A, ∀ B : D, Function.Bijective (fun f : A ⟶ B => P.map f x)

lemma atIso (x : P.obj A) {B C : D} (i : B ≅ C)
    (h : Function.Bijective (fun f : A ⟶ B => P.map f x)) :
    Function.Bijective (fun f : A ⟶ C => P.map f x) := by
  have he : (fun f : A ⟶ C => P.map f x) =
      (P.map i.hom) ∘ (fun f : A ⟶ B => P.map f x) ∘ ((Iso.refl A).homCongr i.symm) := by
    funext f
    change P.map f x = P.map i.hom (P.map (𝟙 _ ≫ f ≫ i.inv) x)
    rw [Category.id_comp, ← ConcreteCategory.comp_apply, ← P.map_comp,Category.assoc,
      i.inv_hom_id,Category.comp_id]
  rw [he]
  exact ((ConcreteCategory.isIso_iff_bijective _).mp (P.map_isIso i.hom)).comp
    (h.comp (Equiv.bijective _))

lemma addEval [Preadditive D] [HasBinaryBiproducts D] (x : P.obj A)
    (h : ∀ B : D, Function.Bijective (fun f : A ⟶ B => P.map f x))
    (B : D) (a b : A ⟶ B) : P.map (a+b) x = P.map a x + P.map b x := by
  have zero (T : D) : P.map (0 : A ⟶ T) x = 0 := by
    obtain ⟨f,hf⟩ := (h T).2 0
    change P.map f x = 0 at hf
    rw [← show f ≫ 0 = (0 : A ⟶ T) from comp_zero,P.map_comp,ConcreteCategory.comp_apply,hf,
      map_zero]
  obtain ⟨d,hd⟩ := (h (A ⊞ A)).2 (P.map biprod.inl x + P.map biprod.inr x)
  change P.map d x = _ at hd
  have he : d = biprod.lift (𝟙 A) (𝟙 A) := by
    apply biprod.hom_ext
    · apply (h A).1
      simp only [P.map_comp,ConcreteCategory.comp_apply,hd,map_add,biprod.lift_fst]
      simp only [← ConcreteCategory.comp_apply,
        ← P.map_comp,biprod.inl_fst,biprod.inr_fst,zero,add_zero]
    · apply (h A).1
      simp only [P.map_comp,ConcreteCategory.comp_apply,hd,map_add,biprod.lift_snd]
      simp only [← ConcreteCategory.comp_apply,
        ← P.map_comp,biprod.inl_snd,biprod.inr_snd,zero,zero_add]
  have hab : d ≫ biprod.desc a b = a+b := by rw [he,biprod.lift_desc,Category.id_comp,Category.id_comp]
  rw [← hab,P.map_comp,ConcreteCategory.comp_apply,hd,map_add,← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply,← P.map_comp,← P.map_comp,biprod.inl_desc,biprod.inr_desc]
end

section
variable {D : Type*} [Category* D] {P Q : D ⥤ AddCommGrpCat.{u}} {A A' : D}
lemma repShift (e : D ≌ D) (s : e.functor.obj A ≅ A') (t : P ≅ e.functor ⋙ Q) :
    represents P A ↔ represents Q A' := by
  let m := t.app A ≪≫ Q.mapIso s
  have H (x : P.obj A) (B : D) :
      Function.Bijective (fun f : A ⟶ B => P.map f x) ↔
      Function.Bijective (fun f : A' ⟶ e.functor.obj B => Q.map f (m.hom x)) := by
    let b : (A ⟶ B) ≃ (A' ⟶ e.functor.obj B) :=
      e.fullyFaithfulFunctor.homEquiv.trans (s.homCongr (Iso.refl _))
    have he : (t.app B).hom ∘ (fun f : A ⟶ B => P.map f x) =
        (fun f : A' ⟶ e.functor.obj B => Q.map f (m.hom x)) ∘ b := by
      funext f
      change t.hom.app B (P.map f x) =
        Q.map (s.inv ≫ e.functor.map f ≫ 𝟙 _) (Q.map s.hom (t.hom.app A x))
      rw [Category.comp_id,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
        ← Q.map_comp,Iso.hom_inv_id_assoc,t.hom.naturality]
      rfl
    rw [← ((ConcreteCategory.isIso_iff_bijective _).mp (t.app B).isIso_hom).of_comp_iff',
      he,b.bijective.of_comp_iff]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨m.hom x,fun B => atIso Q A' _ (e.counitIso.app B) ((H x _).mp (hx _))⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp m.isIso_hom).2 y
    exact ⟨x,fun B => (H x B).mpr (hy _)⟩
end

local instance : L.{u}.IsLocalization convenientStableEquivalence :=
  inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)

theorem piInverts (j : ℤ) : convenientStableEquivalence.{u}.IsInvertedBy (stableGroupFunctor j) :=
  fun _ _ _ h => h j

def P (j : ℤ) := Localization.lift (stableGroupFunctor.{u} j) (piInverts j) L
def πfac (j : ℤ) : L ⋙ P.{u} j ≅ stableGroupFunctor j :=
  Localization.fac _ (piInverts j) L

open private forwardShift_convenientShift sphereZeroCW from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

lemma repSucc (S : ConvenientSpectrum.{u}) (j : ℤ) :
    represents (P j) (L.obj (convenientShift j S)) ↔
    represents (P (j+1)) (L.obj (convenientShift (j+1) S)) := by
  let e := JointGeometry.StableModels.stableShiftEquivalence.{u}
  let α := Classical.choice JointGeometry.StableModels.stableShiftEquivalence_forward.{u}
  let β := Classical.choice
    JointGeometry.StableModels.SuspensionStableComparison.suspensionLocalizationIso.{u} ≪≫ α
  let s := (α.app (convenientShift j S)).symm ≪≫
    L.mapIso (eqToIso (forwardShift_convenientShift S j))
  obtain ⟨h,_⟩ := JointGeometry.StableExact.homotopyCofiberExact.{u}
  obtain ⟨d,nat,_⟩ := h
  apply repShift e s
  let t : stableGroupFunctor j ≅ suspensionFunctor ⋙ stableGroupFunctor (j+1) :=
    NatIso.ofComponents (fun E => d E.obj j) (fun f => nat f.hom j)
  exact Localization.liftNatIso L convenientStableEquivalence (L ⋙ P j)
    (L ⋙ e.functor ⋙ P (j+1)) _ _
    (πfac j ≪≫ t ≪≫ Functor.isoWhiskerLeft suspensionFunctor (πfac (j+1)).symm ≪≫
      Functor.isoWhiskerRight β (P (j+1)))

abbrev S0 := sphereZeroCW.{u}.toBasedSpace
abbrev sphereSeq := convenientSuspensionSpectrum sphereZeroCW.{u}
def evalPoint (X : BasedSpace.{u}) : Classes S0 X → ZerothHomotopy X :=
  Quotient.lift (fun a => ZerothHomotopy.mk (a (ULift.up true))) (by
    intro a b h
    obtain ⟨H⟩ := (show a.hom.HomotopicRel b.hom {S0.point} from h)
    exact ZerothHomotopy.sound ⟨⟨fun t => H (t,ULift.up true),
      H.continuous.comp (continuous_id.prodMk continuous_const)⟩, H.apply_zero _,H.apply_one _⟩)

lemma evalPoint_bij (X : BasedSpace.{u}) : Function.Bijective (evalPoint X) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro h
        obtain ⟨p⟩ := (show Joined (a (ULift.up true)) (b (ULift.up true)) from Quotient.exact h)
        let H : C(I × ULift.{u} Bool,X) :=
          ⟨fun z => if z.2.down then p z.1 else X.point, continuous_prod_of_discrete_right.mpr
            (by rintro ⟨_|_⟩; exact continuous_const; exact p.continuous)⟩
        apply Quotient.sound
        refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
        · rintro ⟨_|_⟩
          · exact a.point_eq.symm
          · exact p.source
        · rintro ⟨_|_⟩
          · exact b.point_eq.symm
          · exact p.target
        · rintro t _ (rfl : _ = S0.point)
          exact a.point_eq.symm
  · intro y
    obtain ⟨z,rfl⟩ := ZerothHomotopy.mk_surjective y
    let : DiscreteTopology S0 := inferInstanceAs (DiscreteTopology (ULift.{u} Bool))
    let a : BasedMap S0 X :=
      ⟨⟨fun x : ULift.{u} Bool => if x.down then z else X.point, continuous_of_discreteTopology⟩,rfl⟩
    exact ⟨Quotient.mk _ a,rfl⟩

open JointGeometry.StableModels JointGeometry.CWReplacement
open private omegaWindow_ι_isIso basedPiMap_bijective_of_weakEquivalence from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

def advance (E : Spectrum.{u}) (n : ℕ) : pi n (E.stage n) → pi (n+1) (E.stage (n+1)) :=
  loopPiEquiv (E.stage (n+1)) n ∘ basedPiMap (JointGeometry.CWReplacement.Specs.adjoint (E.structureMap n)) n

lemma advanceBij (E : ConvenientSpectrum.{u}) (h : isOmegaSpectrum E) (n : ℕ) :
    Function.Bijective (advance E.obj n) :=
  (loopPiEquiv _ n).bijective.comp (basedPiMap_bijective_of_weakEquivalence _ (h n) n)

lemma omegaUnit (E : ConvenientSpectrum.{u}) (h : isOmegaSpectrum E) :
    Function.Bijective (fun a : Classes S0 (E.obj.stage 0) =>
      stablePiMap (suspensionSpectrumExtension (E := E.obj)
        (Quotient.out a)) 0 sphereUnit) := by
  let X := E.obj.stage 0
  let v := HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := X.point)
  let c := colimit.ι (stablePiDiagram E.obj 0) 0
  have hc : IsIso c := omegaWindow_ι_isIso E.obj h 2 0 0
  let k : Classes S0 X → stablePi E.obj 0 := (fun x : pi 2 (E.obj.stage 2) => c (Additive.ofMul x)) ∘
    advance E.obj 1 ∘ advance E.obj 0 ∘ v.symm ∘ evalPoint X
  have hk : Function.Bijective k :=
    ((ConcreteCategory.isIso_iff_bijective c).mp hc).comp
      ((Additive.ofMul.bijective).comp ((advanceBij E h 1).comp
        ((advanceBij E h 0).comp (v.symm.bijective.comp (evalPoint_bij X)))))
  convert hk using 1
  funext a
  let b := Quotient.out a
  let f := suspensionSpectrumExtension (E := E.obj) b
  change stablePiMap f 0 sphereUnit = k a
  conv => rhs; rw [← Quotient.out_eq a]
  exact ConcreteCategory.congr_hom (ι_colimMap (stablePiNatTrans f 0) 0)
    (Quotient.mk' (sphereIdentityLoop 2))

def unitClass : (P.{u} 0).obj (L.obj sphereSeq) := (πfac 0).inv.app sphereSeq sphereUnit

lemma evalStrict (E : ConvenientSpectrum.{u}) (a : sphereSeq ⟶ E) :
    (πfac 0).hom.app E ((P 0).map (L.map a) unitClass) =
      stablePiMap a.hom 0 sphereUnit := by
  let b := πfac.{u} 0
  change b.hom.app E ((L ⋙ P 0).map a (b.inv.app sphereSeq sphereUnit)) = _
  erw [← ConcreteCategory.comp_apply,b.hom.naturality,← ConcreteCategory.comp_apply,
    Iso.inv_hom_id_assoc (b.app sphereSeq)]
  rfl

lemma evalOmega (E : ConvenientSpectrum.{u}) (h : isOmegaSpectrum E) :
    Function.Bijective (fun a : L.obj sphereSeq ⟶ L.obj E => (P 0).map a unitClass) := by
  obtain ⟨e,he⟩ := suspensionSpectrumAdjunctionOmega sphereZeroCW E h
  let t := (πfac 0).app E
  have ht := (ConcreteCategory.isIso_iff_bijective _).mp t.isIso_hom
  apply (ht.of_comp_iff' _).mp
  apply (e.bijective.of_comp_iff _).mp
  change Function.Bijective (fun a : Classes S0 (E.obj.stage 0) => (show stablePi E.obj 0 from (πfac 0).hom.app E ((P 0).map (e a) unitClass)))
  convert omegaUnit E h using 1
  funext a
  have ha := he (Quotient.out a)
  have hb := (congrArg e (Quotient.out_eq a)).symm.trans ha
  change (πfac 0).hom.app E ((P 0).map (e a) unitClass) = _
  erw [hb]
  exact evalStrict E ⟨suspensionSpectrumExtension (Quotient.out a)⟩

lemma repZero : represents (P.{u} 0) (L.obj sphereSeq) := by
  obtain ⟨Q,η,h⟩ := telescopeSpectrification.{u}
  refine ⟨unitClass, fun T => ?_⟩
  obtain ⟨E,rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective T
  obtain ⟨_,_,_,_,ho,hw⟩ := h E
  have hi : IsIso (L.map (η.app E)) := convenientStableEquivalence.Q_inverts _ hw
  exact atIso (P 0) _ _ (asIso (L.map (η.app E))).symm (evalOmega _ ho)

lemma repAll (j : ℤ) : represents (P.{u} j) (L.obj (convenientShift j sphereSeq)) := by
  induction j using Int.induction_on with
  | zero => exact repZero
  | succ n ih => exact (repSucc _ _).mp ih
  | pred n ih =>
    apply (repSucc _ _).mpr
    rw [sub_add_cancel]
    exact ih

theorem spheres : TriangleSpec.spheres.{u} := by
  obtain ⟨p,_⟩ := JointGeometry.StableExact.Additivity.stablePreadditive.{u}
  let := p
  let : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  have : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  refine ⟨sphereSeq,rfl,p,fun j => ?_⟩
  obtain ⟨x,hx⟩ := repAll.{u} j
  let A := L.obj (convenientShift j sphereSeq.{u})
  let e (E : ConvenientSpectrum.{u}) : (A ⟶ L.obj E) ≃+ (P j).obj (L.obj E) :=
    { toEquiv := Equiv.ofBijective _ (hx (L.obj E))
      map_add' := addEval (P j) A x hx (L.obj E) }
  refine ⟨fun E => (e E).trans ((πfac j).app E).addCommGroupIsoToAddEquiv,?_⟩
  intro E F f a
  change (πfac j).hom.app F ((P j).map (a ≫ L.map f) x) =
    (stableGroupFunctor j).map f ((πfac j).hom.app E ((P j).map a x))
  rw [Functor.map_comp,ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom ((πfac j).hom.naturality f) _
end IndexGeometry.TOP05.Triangles
