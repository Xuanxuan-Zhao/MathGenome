import Mathlib.CategoryTheory.Localization.StructuredArrow
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberControl
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomFiberEdges
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration Filtration.Reedy
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExcision.Specs StableConesSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {B : BU} {M : Realization B} {E : Exhaustion B}
def ControlTests (D : DayModel) (a : Operation M E) [Preadditive H]
    (S : H ≌ H) (z : ControlFamily M E S) : Prop :=
  ControlTestsFor S z (value D a)

namespace Controlled
variable [p : Preadditive H] (S : H ≌ H)
  (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)

abbrev cone {X Y : ConvenientSpectrum.{0}} (f : X ⟶ Y) :=
  L.obj (convenientMappingCofiber f)

abbrev incl {X Y : ConvenientSpectrum.{0}} (f : X ⟶ Y) :=
  L.map (convenientCofiberInclusion f)

abbrev bd {X Y : ConvenientSpectrum.{0}} (f : X ⟶ Y) :
    cone f ⟶ S.functor.obj (L.obj X) :=
  L.map (convenientBoundary f) ≫ α.hom.app X

section
variable {X Y X' Y' X'' Y'' : ConvenientSpectrum.{0}}
  {f : X ⟶ Y} {g : X' ⟶ Y'} {k : X'' ⟶ Y''}
  (s : X ⟶ X') (t : Y ⟶ Y') (h : f ≫ t = s ≫ g)

abbrev mapCone : cone f ⟶ cone g := L.map (induced s t h)

lemma map_bd : mapCone s t h ≫ bd S α g =
    bd S α f ≫ S.functor.map (L.map s) := by
  unfold mapCone bd
  rw [← Category.assoc,← L.map_comp,induced_bd,L.map_comp,Category.assoc,Category.assoc]
  exact congrArg (L.map (convenientBoundary f) ≫ ·) (α.hom.naturality s)

lemma map_incl : incl f ≫ mapCone s t h = L.map t ≫ incl g := by
  unfold incl mapCone
  rw [← L.map_comp,induced_leg,L.map_comp]

lemma map_comp (s' : X' ⟶ X'') (t' : Y' ⟶ Y'') (h' : g ≫ t' = s' ≫ k) :
    mapCone s t h ≫ mapCone s' t' h' =
      mapCone (s ≫ s') (t ≫ t') (by rw [← Category.assoc,h,Category.assoc,h',Category.assoc]) := by
  unfold mapCone
  rw [← L.map_comp,induced_comp]

lemma splitting (hf : L.map f = 0) :
    ∃ u, u ≫ bd S α f = 𝟙 _ := by
  have := Telescope.additiveEquiv S
  have z : α.inv.app X ≫ L.map (convenientSuspendedMap f) = 0 := by
    rw [← show S.functor.map (L.map f) ≫ α.inv.app Y = α.inv.app X ≫ L.map (convenientSuspendedMap f) from α.inv.naturality f,
      hf,Functor.map_zero,zero_comp]
  obtain ⟨u,hu⟩ := (((Triangles.exactness p f).2.2 _).2 _).mp z
  change u ≫ L.map (convenientBoundary f) = α.inv.app X at hu
  exact ⟨u,by unfold bd; rw [← Category.assoc,hu,Iso.inv_hom_id_app]; rfl⟩

lemma lift_diff {U : H} (x y : U ⟶ cone f)
    (he : x ≫ bd S α f = y ≫ bd S α f) :
    ∃ z, z ≫ incl f = x - y := by
  apply (((Triangles.exactness p f).2.1 U).2 _).mp
  change (x-y) ≫ L.map (convenientBoundary f) = 0
  rw [← cancel_mono (α.hom.app X),Category.assoc,zero_comp]
  change (x-y) ≫ bd S α f = 0
  rw [Preadditive.sub_comp,he,sub_self]

lemma incl_bd (f : X ⟶ Y) : incl f ≫ bd S α f = 0 := by
  have e : incl f ≫ L.map (convenientBoundary f) = 0 :=
    (((Triangles.exactness p f).2.1 _).2 _).mpr ⟨𝟙 _,Category.id_comp _⟩
  unfold bd
  rw [← Category.assoc,e,zero_comp]

lemma zero_of_split (f : X ⟶ Y) [Epi (bd S α f)] : L.map f = 0 := by
  have := Telescope.additiveEquiv S
  have e : L.map (convenientBoundary f) ≫ L.map (convenientSuspendedMap f) = 0 :=
    (((Triangles.exactness p f).2.2 _).2 _).mpr ⟨𝟙 _,Category.id_comp _⟩
  apply S.functor.map_injective
  rw [Functor.map_zero,← cancel_epi (bd S α f),comp_zero]
  unfold bd
  rw [Category.assoc,← show L.map (convenientSuspendedMap f) ≫ α.hom.app Y =
    α.hom.app X ≫ S.functor.map (L.map f) from α.hom.naturality f,← Category.assoc,e,zero_comp]
end

lemma factor_suspended {A : Index ⥤ H} {c : Cocone A} (hc : TelescopeSpec.Tel A c)
    {Z : H} (x : ∀ i, S.functor.obj (A.obj i) ⟶ Z)
    (hx : ∀ i, x i = S.functor.map (A.map (TelescopeSpec.step i)) ≫ x (TelescopeSpec.next i)) :
    ∃ u : S.functor.obj c.pt ⟶ Z, ∀ i, S.functor.map (c.ι.app i) ≫ u = x i := by
  let e := S.counitIso.app Z
  let v := fun i => S.functor.preimage (x i ≫ e.inv)
  have hv (i) : S.functor.map (v i) = x i ≫ e.inv := S.functor.map_preimage _
  obtain ⟨y,hy⟩ := Telescope.factor hc v (by
    intro i
    apply S.functor.map_injective
    rw [Functor.map_comp,hv,hv,hx i,Category.assoc])
  exact ⟨S.functor.map y ≫ e.hom,fun i => by
    rw [← Category.assoc,← Functor.map_comp,hy,hv,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩

lemma detect_suspended {A : Index ⥤ H} {c : Cocone A} (hc : TelescopeSpec.Tel A c)
    (u : S.functor.obj c.pt ⟶ S.functor.obj c.pt)
    (hu : ∀ i, S.functor.map (c.ι.app i) ≫ u = S.functor.map (c.ι.app i)) : IsIso u := by
  let v := S.functor.preimage u
  have hv : S.functor.map v = u := S.functor.map_preimage _
  have h : IsIso v := by
    apply compact_detect
    intro U hU
    have e : (fun r : U ⟶ c.pt => r ≫ v) = id := by
      funext r
      obtain ⟨i,t,rfl⟩ := (Telescope.compactMaps _ _ hc U hU).1 r
      apply S.functor.map_injective
      simp only [id_eq,Functor.map_comp,hv,Category.assoc,hu]
    rw [e]
    exact Function.bijective_id
  rw [← hv]
  infer_instance

section
variable {X Y X' Y' X'' Y'' : ConvenientSpectrum.{0}}
  {f : X ⟶ Y} {g : X' ⟶ Y'} {k : X'' ⟶ Y''}

structure Bridge (f : X ⟶ Y) (g : X' ⟶ Y') where
  src : L.obj X ≅ L.obj X'
  tgt : L.obj Y ⟶ L.obj Y'
  mid : cone f ⟶ cone g
  sq : L.map f ≫ tgt = src.hom ≫ L.map g
  left : incl f ≫ mid = tgt ≫ incl g
  right : mid ≫ bd S α g = bd S α f ≫ S.functor.map src.hom

def Bridge.comp (a : Bridge S α f g) (b : Bridge S α g k) : Bridge S α f k where
  src := a.src ≪≫ b.src
  tgt := a.tgt ≫ b.tgt
  mid := a.mid ≫ b.mid
  sq := by rw [← Category.assoc,a.sq,Category.assoc,b.sq,← Category.assoc]; rfl
  left := by rw [← Category.assoc,a.left,Category.assoc,b.left,← Category.assoc]
  right := by rw [Category.assoc,b.right,← Category.assoc,a.right,Category.assoc,
      Iso.trans_hom,Functor.map_comp]

lemma bridge (s : X ⟶ X') (t : Y ⟶ Y') (h : f ≫ t = s ≫ g)
    (hs : convenientStableEquivalence s) :
    ∃ a : Bridge S α f g, a.tgt = L.map t ∧
      (convenientStableEquivalence t → IsIso a.mid) := by
  obtain ⟨c,hc,i,d⟩ := Triangles.coneMapExists s t h
  have : IsIso (L.map s) := convenientStableEquivalence.Q_inverts _ hs
  refine ⟨⟨asIso (L.map s),L.map t,L.map c,?_,?_,?_⟩,rfl,fun ht =>
    convenientStableEquivalence.Q_inverts _ (hc hs ht)⟩
  · rw [← L.map_comp,h,L.map_comp]; rfl
  · unfold incl
    rw [← L.map_comp,i,L.map_comp]
  · unfold bd
    rw [← Category.assoc,← L.map_comp,← d,L.map_comp,Category.assoc,Category.assoc]
    exact congrArg (L.map (convenientBoundary f) ≫ ·) (α.hom.naturality s)

def Bridge.rev (a : Bridge S α f g) [IsIso a.tgt] [IsIso a.mid] : Bridge S α g f where
  src := a.src.symm
  tgt := inv a.tgt
  mid := inv a.mid
  sq := by
    rw [← cancel_epi a.src.hom,← Category.assoc,← a.sq,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id,Iso.symm_hom,Iso.hom_inv_id_assoc]
  left := by
    rw [← cancel_epi a.tgt,← Category.assoc,← a.left,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id,IsIso.hom_inv_id_assoc]
  right := by
    rw [← cancel_epi a.mid,IsIso.hom_inv_id_assoc,← Category.assoc,a.right,
      Category.assoc,← Functor.map_comp,Iso.symm_hom,Iso.hom_inv_id,S.functor.map_id,Category.comp_id]

lemma back (s : X ⟶ X') (t : Y ⟶ Y') (h : f ≫ t = s ≫ g)
    (hs : convenientStableEquivalence s) (ht : convenientStableEquivalence t) :
    ∃ a : Bridge S α g f, L.map t ≫ a.tgt = 𝟙 _ := by
  obtain ⟨a,e,k⟩ := bridge S α s t h hs
  have : IsIso a.tgt := e.symm ▸ (show IsIso (L.map t) from convenientStableEquivalence.Q_inverts _ ht)
  have := k ht
  exact ⟨a.rev S α, by rw [← e]; exact IsIso.hom_inv_id _⟩

open private cylinderEndpoint cylinderProjection cylinderProjection_stable
  cylinderEndpoint_projection homotopyFromCylinder cwAdmitsSpectrumLifts mappingPathLiftMap
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
open scoped unitInterval

omit p in
lemma wid (U : ConvenientSpectrum.{0}) : convenientStableEquivalence (𝟙 U) :=
  fun j => (stablePiFunctor j).map_isIso (𝟙 U.obj)

lemma homBridge {E F : ConvenientSpectrum.{0}} {f g : E ⟶ F}
    (h : SpectrumHomotopy f.hom g.hom) : ∃ a : Bridge S α g f, a.tgt = 𝟙 _ := by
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
  have h₀ : f ≫ 𝟙 F = cylinderEndpoint E 0 ≫ k :=
    ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x => ((h.level n).apply_zero x).symm)
  have h₁ : g ≫ 𝟙 F = cylinderEndpoint E 1 ≫ k :=
    ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x => ((h.level n).apply_one x).symm)
  obtain ⟨a,ha,_⟩ := bridge S α _ _ h₁ (w 1)
  obtain ⟨b,hb⟩ := back S α _ _ h₀ (w 0) (wid F)
  exact ⟨a.comp S α b,by change a.tgt ≫ b.tgt = _; rw [ha,hb]⟩

lemma postBridge (f : X ⟶ Y) (Z : H) (v : L.obj Y ⟶ Z) :
    ∃ (U V : ConvenientSpectrum.{0}) (g : U ⟶ V) (a : Bridge S α f g)
      (e : Z ≅ L.obj V), a.tgt = v ≫ e.hom := by
  obtain ⟨T,rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective Z
  obtain ⟨A,a,hA,_,ha⟩ := JointGeometry.CWReplacement.cwReplacement X
  obtain ⟨B,b,hB,hb',hb⟩ := JointGeometry.CWReplacement.cwReplacement Y
  obtain ⟨k,⟨H⟩⟩ := mappingPathLiftMap b.hom (cwAdmitsSpectrumLifts hA) hb' (a ≫ f).hom
  let g : A ⟶ B := ⟨k⟩
  obtain ⟨r,hr⟩ := back S α a (𝟙 Y) (Category.comp_id (a ≫ f)) ha (wid Y)
  obtain ⟨s,hs⟩ := homBridge S α (f := g ≫ b) (g := a ≫ f) H
  obtain ⟨t,ht⟩ := back S α (𝟙 A) b (Category.id_comp (g ≫ b)).symm (wid A) hb
  obtain ⟨Q,η,h⟩ := spectrification.{0}
  have it : IsIso (L.map (η.app T)) := convenientStableEquivalence.Q_inverts _ (h T).2
  obtain ⟨l,hl⟩ := (JointGeometry.StableModels.cwOmegaMaps B _ hB (h T).1).1
    (L.map b ≫ v ≫ L.map (η.app T))
  obtain ⟨u,hu,_⟩ := bridge S α (𝟙 A) l (Category.id_comp (g ≫ l)).symm (wid A)
  refine ⟨A,_,g ≫ l, r.comp S α (s.comp S α (t.comp S α u)),asIso (L.map (η.app T)),?_⟩
  change r.tgt ≫ s.tgt ≫ t.tgt ≫ u.tgt = v ≫ L.map (η.app T)
  rw [L.map_id,Category.id_comp] at hr
  have : IsIso (L.map b) := convenientStableEquivalence.Q_inverts _ hb
  rw [hr,hs,Category.id_comp,Category.id_comp,hu,show L.map l = _ from hl,
    ← cancel_epi (L.map b),← Category.assoc,ht,Category.id_comp]
end
include α in
/-- For a map of strict cocones which vanishes at each node after localization,
failure of vanishing at the tip is witnessed by terms landing one step ahead. -/
lemma obstruction {A : SystemDiagram} {c : Cocone A}
    {B : Index → ConvenientSpectrum.{0}} {T : ConvenientSpectrum.{0}}
    (stepB : ∀ i, B i ⟶ B (TelescopeSpec.next i))
    (leg : ∀ i, B i ⟶ T)
    (compat : ∀ i, stepB i ≫ leg (TelescopeSpec.next i) = leg i)
    (hc : TelescopeSpec.Tel (A ⋙ L) (L.mapCocone c))
    (f : ∀ i, A.obj i ⟶ B i)
    (nat : ∀ i, f i ≫ stepB i = A.map (TelescopeSpec.step i) ≫ f (TelescopeSpec.next i)) (q : c.pt ⟶ T)
    (sq : ∀ i, f i ≫ leg i = c.ι.app i ≫ q)
    (hf : ∀ i, L.map (f i) = 0) :
    ∃ y : ∀ i, S.functor.obj (L.obj (A.obj i)) ⟶ L.obj (B (TelescopeSpec.next i)),
      ∀ (Z : H) (v : L.obj T ⟶ Z), L.map q ≫ v = 0 ↔
        ∃ x, TelescopeSpec.delta (A ⋙ L ⋙ S.functor) Z x =
          fun i => y i ≫ L.map (leg (TelescopeSpec.next i)) ≫ v := by
  choose l hl using fun i => splitting S α (hf i)
  let r (i : Index) := mapCone (A.map (TelescopeSpec.step i)) (stepB i)
    (nat i)
  let t (i : Index) := mapCone (c.ι.app i) (leg i) (sq i)
  have rt (i) : r i ≫ t (TelescopeSpec.next i) = t i := by
    unfold r t
    rw [map_comp]
    simp only [c.w,compat]
  let u (i : Index) := S.functor.map (L.map (A.map (TelescopeSpec.step i)))
  have h (i) : ∃ z, z ≫ incl (f (TelescopeSpec.next i)) =
      l i ≫ r i - u i ≫ l (TelescopeSpec.next i) := by
    apply lift_diff S α
    unfold r u
    rw [Category.assoc,map_bd,← Category.assoc,hl,Category.id_comp,
      Category.assoc,hl,Category.comp_id]
  choose y hy using h
  refine ⟨y,?_⟩
  let m (i : Index) := l i ≫ t i
  have dif (i) : m i - u i ≫ m (TelescopeSpec.next i) =
      y i ≫ L.map (leg (TelescopeSpec.next i)) ≫ incl q := by
    unfold m
    rw [← map_incl _ _ (sq _),← Category.assoc (y i),hy,Preadditive.sub_comp,
      Category.assoc (l i),Category.assoc (u i)]
    change _ = l i ≫ r i ≫ t _ - _
    rw [rt]
  intro Z v
  constructor
  · intro e
    obtain ⟨w,hw⟩ := (((Triangles.exactness p q).1 Z).1 v).mp e
    change incl q ≫ w = v at hw
    refine ⟨fun i => m i ≫ w,?_⟩
    funext i
    change m i ≫ w - u i ≫ m _ ≫ w = _
    rw [← Category.assoc,← Preadditive.sub_comp,dif,Category.assoc,Category.assoc,hw]
  rintro ⟨x,hx⟩
  obtain ⟨U,V,g,a,e,he⟩ := postBridge S α q Z v
  change ∀ i, S.functor.obj (L.obj (A.obj i)) ⟶ Z at x
  let b (i : Index) := m i ≫ a.mid - x i ≫ e.hom ≫ incl g
  have hb (i) : b i = u i ≫ b (TelescopeSpec.next i) := by
    have j := congrFun hx i
    change x i - u i ≫ x (TelescopeSpec.next i) = y i ≫ L.map (leg (TelescopeSpec.next i)) ≫ v at j
    unfold b
    rw [Preadditive.comp_sub,sub_eq_sub_iff_sub_eq_sub,← Category.assoc (u i),
      ← Preadditive.sub_comp,dif,Category.assoc,Category.assoc,a.left,he,
      ← Category.assoc (u i),← Preadditive.sub_comp,j]
    simp only [Category.assoc]
  obtain ⟨w,hw⟩ := factor_suspended S (Z := cone g) hc b hb
  have iso : IsIso (w ≫ bd S α g ≫ S.functor.map a.src.inv) := by
    apply detect_suspended S hc
    intro i
    rw [← Category.assoc,hw]
    unfold b m t
    rw [Preadditive.sub_comp,Category.assoc (l i ≫ _),← Category.assoc a.mid,a.right,Category.assoc (bd S α q),
      ← Functor.map_comp,Iso.hom_inv_id,S.functor.map_id,Category.comp_id,
      Category.assoc,map_bd,← Category.assoc,hl,Category.id_comp,
      Category.assoc,Category.assoc,← Category.assoc (incl g),incl_bd,
      zero_comp,comp_zero,comp_zero,sub_zero]
    rfl
  have : IsIso ((w ≫ bd S α g) ≫ S.functor.map a.src.inv) := by rw [Category.assoc]; exact iso
  have iw : IsIso (w ≫ bd S α g) := IsIso.of_isIso_comp_right _ (S.functor.map a.src.inv)
  have : Epi (bd S α g) := epi_of_epi w _
  rw [← cancel_mono e.hom,Category.assoc,← he,a.sq,zero_of_split S α g,comp_zero,zero_comp]

open JointGeometry.StableWedges JointGeometry.StableWedges.Specs
section Product
abbrev dup (X : ConvenientSpectrum.{0}) := fun _ : Bool => X
abbrev doubleObj (X : ConvenientSpectrum.{0}) := productSpectrum (dup X)
variable {X Y Z : ConvenientSpectrum.{0}}
abbrev pr (X : ConvenientSpectrum.{0}) := productProjection (dup X)
def pair (a : Bool → (X ⟶ Y)) : X ⟶ doubleObj Y :=
  Fan.IsLimit.lift (strictSpectrumProduct (dup Y)) a

omit p in
lemma pair_pr (a : Bool → (X ⟶ Y)) (i : Bool) : pair a ≫ pr Y i = a i :=
  Fan.IsLimit.fac (strictSpectrumProduct (dup Y)) a i

omit p in
lemma pr_ext {f g : X ⟶ doubleObj Y} (h : ∀ i, f ≫ pr Y i = g ≫ pr Y i) : f = g :=
  Fan.IsLimit.hom_ext (strictSpectrumProduct (dup Y)) f g h

abbrev diagonal (X : ConvenientSpectrum.{0}) := pair (fun _ => 𝟙 X)
def doubleMap (f : X ⟶ Y) := pair (fun i => pr X i ≫ f)

omit p in
lemma diag_sq (f : X ⟶ Y) : diagonal X ≫ doubleMap f = f ≫ diagonal Y := by
  apply pr_ext
  intro i
  unfold diagonal doubleMap
  rw [Category.assoc,pair_pr,← Category.assoc,pair_pr,Category.id_comp,
    Category.assoc,pair_pr,Category.comp_id]

def diffMap (f : X ⟶ Y) := induced f (doubleMap f) (diag_sq f)
lemma diff_comp (f : X ⟶ Y) (g : Y ⟶ Z) : diffMap f ≫ diffMap g = diffMap (f ≫ g) := by
  have h : doubleMap f ≫ doubleMap g = doubleMap (f ≫ g) := by
    apply pr_ext
    intro i
    unfold doubleMap
    rw [Category.assoc,pair_pr,← Category.assoc,pair_pr,pair_pr,Category.assoc]
  unfold diffMap
  rw [induced_comp]
  simp only [h]

abbrev diff (a : Bool → (X ⟶ Y)) := pair a ≫ convenientCofiberInclusion (diagonal Y)

lemma diff_sq {V : ConvenientSpectrum.{0}} (a : Bool → (X ⟶ Y)) (b : Bool → (Z ⟶ V))
    (s : X ⟶ Z) (t : Y ⟶ V) (h : ∀ i, a i ≫ t = s ≫ b i) :
    diff a ≫ diffMap t = s ≫ diff b := by
  have e : pair a ≫ doubleMap t = s ≫ pair b := by
    apply pr_ext
    intro i
    unfold doubleMap
    rw [Category.assoc,pair_pr,← Category.assoc,pair_pr,Category.assoc,pair_pr,h]
  unfold diff diffMap
  rw [Category.assoc,induced_leg,← Category.assoc,e,Category.assoc]

lemma diff_zero (a : Bool → (X ⟶ Y)) (hY : Sequential.isOmegaSpectrum Y)
    (e : L.map (a true) = L.map (a false)) : L.map (diff a) = 0 := by
  obtain ⟨h⟩ := JointGeometry.StableWedges.omegaProduct (dup Y) (fun _ => hY)
  have eq : L.map (pair a) = L.map (a false) ≫ L.map (diagonal Y) := by
    apply Fan.IsLimit.hom_ext h
    intro i
    change _ ≫ L.map (pr Y i) = _ ≫ L.map (pr Y i)
    unfold diagonal
    rw [← L.map_comp,pair_pr,Category.assoc,← L.map_comp,pair_pr,L.map_id,Category.comp_id]
    cases i
    · rfl
    · exact e
  have z : L.map (diagonal Y) ≫ incl (diagonal Y) = 0 :=
    (((Triangles.exactness p (diagonal Y)).1 _).2 _).mpr ⟨𝟙 _,Category.id_comp _⟩
  unfold diff
  rw [L.map_comp,eq,Category.assoc,z,comp_zero]

lemma sub_exists (X : ConvenientSpectrum.{0}) :
    ∃ r, incl (diagonal X) ≫ r = L.map (pr X true) - L.map (pr X false) := by
  apply (((Triangles.exactness p (diagonal X)).1 _).1 _).mp
  change L.map (diagonal X) ≫ _ = 0
  unfold diagonal
  rw [Preadditive.comp_sub,← L.map_comp,← L.map_comp,pair_pr,pair_pr,sub_self]

def subMap (X : ConvenientSpectrum.{0}) := (sub_exists X).choose
lemma sub_fac (X : ConvenientSpectrum.{0}) :
    incl (diagonal X) ≫ subMap X = L.map (pr X true) - L.map (pr X false) :=
  (sub_exists X).choose_spec

lemma diff_sub (a : Bool → (X ⟶ Y)) :
    L.map (diff a) ≫ subMap Y = L.map (a true) - L.map (a false) := by
  unfold diff
  rw [L.map_comp,Category.assoc,sub_fac,Preadditive.comp_sub,← L.map_comp,← L.map_comp,
    pair_pr,pair_pr]

lemma epi_diag (X : ConvenientSpectrum.{0}) : Epi (incl (diagonal X)) := by
  let f := diagonal X
  have h : L.map (convenientBoundary f) ≫ L.map (convenientSuspendedMap f) = 0 :=
    (((Triangles.exactness p f).2.2 _).2 _).mpr ⟨𝟙 _,Category.id_comp _⟩
  have e : L.map (convenientSuspendedMap f) ≫ L.map (convenientSuspendedMap (pr X true)) = 𝟙 _ := by
    change (suspensionFunctor ⋙ L).map f ≫ (suspensionFunctor ⋙ L).map (pr X true) = _
    unfold f diagonal
    rw [← Functor.map_comp,pair_pr,CategoryTheory.Functor.map_id]
    rfl
  have z : 𝟙 _ ≫ L.map (convenientBoundary f) = 0 := by
    rw [Category.id_comp,← Category.comp_id (L.map (convenientBoundary f)),← e,
      ← Category.assoc,h,zero_comp]
  obtain ⟨r,hr⟩ := (((Triangles.exactness p f).2.1 _).2 _).mp z
  change r ≫ incl (diagonal X) = 𝟙 _ at hr
  have : Epi (r ≫ incl (diagonal X)) := by rw [hr]; infer_instance
  exact epi_of_epi r _

lemma sub_nat (f : X ⟶ Y) : L.map (diffMap f) ≫ subMap Y = subMap X ≫ L.map f := by
  have := epi_diag X
  rw [← cancel_epi (incl (diagonal X)),← Category.assoc,← Category.assoc,sub_fac]
  unfold incl diffMap
  rw [← L.map_comp,induced_leg,L.map_comp,Category.assoc,sub_fac,
    Preadditive.comp_sub,Preadditive.sub_comp,← L.map_comp,← L.map_comp]
  unfold doubleMap
  rw [pair_pr,pair_pr,L.map_comp,L.map_comp]
end Product

include α in
lemma pair_obstruction {A B : SystemDiagram} {c : Cocone A} {d : Cocone B}
    (hc : TelescopeSpec.Tel (A ⋙ L) (L.mapCocone c))
    (f : Bool → (A ⟶ B)) (q : Bool → (c.pt ⟶ d.pt))
    (sq : ∀ j i, (f j).app i ≫ d.ι.app i = c.ι.app i ≫ q j)
    (hf : ∀ i, L.map ((f true).app i) = L.map ((f false).app i)) :
    ∃ y : ∀ i, S.functor.obj (L.obj (A.obj i)) ⟶ L.obj (B.obj (TelescopeSpec.next i)),
      ∀ (Z : H) (v : L.obj d.pt ⟶ Z), L.map (q true) ≫ v = L.map (q false) ≫ v ↔
        ∃ x, TelescopeSpec.delta (A ⋙ L ⋙ S.functor) Z x =
          fun i => y i ≫ L.map (d.ι.app (TelescopeSpec.next i)) ≫ v := by
  obtain ⟨Q,η,h⟩ := spectrification.{0}
  have hi (X) : IsIso (L.map (η.app X)) := convenientStableEquivalence.Q_inverts _ (h X).2
  let R (X) := subMap (Q.obj X) ≫ inv (L.map (η.app X))
  have rn {X Y} (u : X ⟶ Y) : L.map (diffMap (Q.map u)) ≫ R Y = R X ≫ L.map u := by
    unfold R
    rw [← Category.assoc,sub_nat,Category.assoc,Category.assoc]
    congr 1
    rw [← cancel_epi (L.map (η.app X)),IsIso.hom_inv_id_assoc,← Category.assoc,
      ← L.map_comp,← η.naturality,Functor.id_map,L.map_comp,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id]
  let t (i : Index) (j : Bool) := (f j).app i ≫ η.app (B.obj i)
  let l (j : Bool) := q j ≫ η.app d.pt
  obtain ⟨y,hy⟩ := obstruction S α (A := A) (c := c)
    (B := fun i => convenientMappingCofiber (diagonal (Q.obj (B.obj i))))
    (fun i => diffMap (Q.map (B.map (TelescopeSpec.step i))))
    (fun i => diffMap (Q.map (d.ι.app i)))
    (fun i => by rw [diff_comp,← Q.map_comp,d.w]) hc (fun i => diff (t i))
    (fun i => diff_sq _ _ _ _ (by
      intro j
      unfold t
      rw [Category.assoc,← η.naturality,Functor.id_map,← Category.assoc,
        ← NatTrans.naturality,Category.assoc]))
    (diff l) (fun i => diff_sq _ _ _ _ (by
      intro j
      unfold t l
      rw [Category.assoc,← η.naturality,Functor.id_map,← Category.assoc,sq,Category.assoc]))
    (fun i => diff_zero _ (h _).1 (by unfold t; rw [L.map_comp,L.map_comp,hf]))
  refine ⟨fun i => y i ≫ R _,fun Z v => ?_⟩
  have e := hy Z (R d.pt ≫ v)
  have eq : L.map (diff l) ≫ R d.pt = L.map (q true) - L.map (q false) := by
    unfold R
    rw [← Category.assoc,diff_sub]
    unfold l
    rw [Preadditive.sub_comp,L.map_comp,L.map_comp,Category.assoc,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id,Category.comp_id]
  rw [← Category.assoc,eq,Preadditive.sub_comp,sub_eq_zero] at e
  simp only [← Category.assoc _ (R _) v,rn] at e
  simpa only [Category.assoc] using e

open HomotopicalAlgebra OrthogonalComparison ConvolutionSpec LevelSpec

section Roof
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits
local instance : HasLimitsOfSize.{0,0} Sp.{0} := LevelModel.orthLimits
local instance : orthWeak.{0}.HasTwoOutOfThreeProperty := StableModel.stableTwo restriction
abbrev TC := (cof orth.{0} ⊓ orthWeak).functorCategory Index
abbrev TF := (fib orth.{0} ⊓ LevelSpec.weak orth).functorCategory Index

local instance : TF.IsStableUnderBaseChange := by
  obtain ⟨G,_,h,_⟩ := LevelModel.both.{0}.2.2.2.2.1
  unfold TF
  rw [← h.1]
  infer_instance

omit p in
lemma weakTF {X Y : Reedy.Diagram} {f : X ⟶ Y} (h : TF f) : W f := fun i =>
  JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
    (restriction.map (f.app i)).hom (h i).2

omit p in
lemma roof (D : DayModel) {X Y : Reedy.Diagram} (a : W.Q.obj X ⟶ W.Q.obj Y) :
    ∃ (U V : Reedy.Diagram) (p : U ⟶ X) (j : Y ⟶ V) (f : U ⟶ V),
      W p ∧ TC j ∧ W.Q.map p ≫ a ≫ W.Q.map j = W.Q.map f := by
  let := D.mc
  have : TC.IsStableUnderCobaseChange := by
    unfold TC
    rw [← D.hc,← D.hw]
    change ((trivialCofibrations Sp.{0}).functorCategory Index).IsStableUnderCobaseChange
    infer_instance
  let P : StructuredArrow (W.Q.obj X) W.Q → Prop := fun b =>
    ∃ (U V : Reedy.Diagram) (p : U ⟶ X) (j : b.right ⟶ V) (f : U ⟶ V),
      W p ∧ TC j ∧ W.Q.map p ≫ b.hom ≫ W.Q.map j = W.Q.map f
  refine Localization.induction_structuredArrow W.Q W P ?_ ?_ ?_ (StructuredArrow.mk a)
  have : orthWeak.{0}.ContainsIdentities := by rw [← D.hw]; infer_instance
  · refine ⟨X,X,𝟙 _,𝟙 X,𝟙 _,fun i => orthWeak.id_mem _,fun i => ⟨?_,orthWeak.id_mem _⟩,?_⟩
    · rw [← D.hc]
      exact (cofibrations _).id_mem _
    · change W.Q.map (𝟙 X) ≫ 𝟙 _ ≫ W.Q.map (𝟙 X) = _
      rw [W.Q.map_id,Category.id_comp,Category.id_comp]
  · intro A B u b h
    obtain ⟨U,V,r,j,f,hr,hj,e⟩ := h
    change A ⟶ V at j
    change W.Q.map r ≫ b ≫ W.Q.map j = W.Q.map f at e
    refine ⟨U,_,r,pushout.inr j u,f ≫ pushout.inl j u,hr,
      MorphismProperty.pushout_inr j u hj,?_⟩
    change W.Q.map r ≫ (b ≫ W.Q.map u) ≫ W.Q.map (pushout.inr j u) = _
    rw [Category.assoc,← W.Q.map_comp,← pushout.condition,W.Q.map_comp,
      ← Category.assoc b,← Category.assoc,e,W.Q.map_comp]
  · intro A B u hu b h
    obtain ⟨U,V,r,j,f,hr,hj,e⟩ := h
    change B ⟶ V at j
    change W.Q.map r ≫ b ≫ W.Q.map j = W.Q.map f at e
    let k := (Generator.factorData.functorCategory Index).factorizationData (u ≫ j)
    have hk : W k.p := weakTF k.hp
    have hi : TC k.i := by
      intro i
      refine ⟨k.hi i,orthWeak.of_postcomp _ (k.p.app i) (hk i) ?_⟩
      change orthWeak ((k.i ≫ k.p).app i)
      rw [k.fac]
      exact orthWeak.comp_mem _ _ (hu i) (hj i).2
    have hl := weakTF (MorphismProperty.pullback_fst f k.p (show TF k.p from k.hp))
    let l := pullback.fst f k.p
    let m := pullback.snd f k.p
    refine ⟨_,_,l ≫ r,k.i,m,fun i => orthWeak.comp_mem _ _ (hl i) (hr i),hi,?_⟩
    have : IsIso (W.Q.map k.p) := W.Q_inverts _ hk
    let t := Localization.isoOfHom W.Q W u hu
    change W.Q.map (l ≫ r) ≫ (b ≫ t.inv) ≫ W.Q.map k.i = W.Q.map m
    rw [← cancel_mono (W.Q.map k.p),Category.assoc,Category.assoc,← W.Q.map_comp,
      k.fac,W.Q.map_comp u j,Category.assoc b,show W.Q.map u = t.hom from rfl,
      Iso.inv_hom_id_assoc,W.Q.map_comp,Category.assoc,e,← W.Q.map_comp,← W.Q.map_comp]
    exact congrArg W.Q.map pullback.condition
end Roof

open Enriched
local notation "Jd" => post derived Interchange.canonical.weak
open Localization.Construction

omit p in
lemma eval_node {X : SystemDiagram} (a : SW.Q.obj X ⟶ SW.Q.obj X) (i : Index)
    (ha : (Spans.evalD OrderedSmash.W i.down).map a = 𝟙 _) :
    (Reedy.evaluate i).map ((Jd).map a) = 𝟙 _ := by
  let G := lift (derived ⋙ orthQ) (W := OrderedSmash.W)
    (fun _ _ f h => orthWeak.Q_inverts _ (Interchange.canonical.weak f h))
  let e : (Jd) ⋙ Reedy.evaluate i ≅ Spans.evalD OrderedSmash.W i.down ⋙ G := by
    refine Spans.extendIso SW _ _ (fun X => Iso.refl _) ?_
    intro X Y f
    rw [CategoryTheory.Functor.comp_map,post_map,CategoryTheory.Functor.comp_map,eval_map i,
      Iso.refl_hom,Iso.refl_hom]
    erw [Category.id_comp,Category.comp_id,evaluate_map]
  have t := e.hom.naturality a
  rw [CategoryTheory.Functor.comp_map,CategoryTheory.Functor.comp_map,ha,G.map_id] at t
  exact (cancel_mono (e.hom.app _)).mp (t.trans ((Category.comp_id _).trans (Category.id_comp _).symm))

local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits
abbrev nodes (X : Reedy.Diagram) := replace.obj X ⋙ restriction
abbrev vertex (X : Reedy.Diagram) := restriction.obj (total.obj X)
abbrev nodeMap {X Y : Reedy.Diagram} (u : X ⟶ Y) :=
  Functor.whiskerRight (replace.map u) restriction
abbrev vertexMap {X Y : Reedy.Diagram} (u : X ⟶ Y) := restriction.map (total.map u)
abbrev inclusion (X : Reedy.Diagram) (i : Index) := restriction.map (includeAt X i)
abbrev summit (X : Reedy.Diagram) : Cocone (nodes X) :=
  restriction.mapCocone (colimit.cocone (replace.obj X))

omit p in
lemma equal_nodes (D : DayModel) {X Y : Reedy.Diagram} (u v : X ⟶ Y)
    (h : ∀ i, orthQ.map (u.app i) = orthQ.map (v.app i)) (i : Index) :
    L.map ((nodeMap u).app i) = L.map ((nodeMap v).app i) := by
  have := projection_iso Y i
  have eq : orthQ.map ((replace.map u).app i) = orthQ.map ((replace.map v).app i) := by
    rw [← cancel_mono (orthQ.map ((project Y).app i)),← orthQ.map_comp,← orthQ.map_comp,
      show (replace.map u).app i ≫ _ = _ from NatTrans.congr_app (project_natural u) i,
      show (replace.map v).app i ≫ _ = _ from NatTrans.congr_app (project_natural v) i]
    change orthQ.map ((project X).app i ≫ u.app i) = orthQ.map ((project X).app i ≫ v.app i)
    rw [orthQ.map_comp,orthQ.map_comp,h]
  apply D.e.functor.map_injective
  rw [← cancel_epi (D.compare _).hom]
  unfold nodeMap
  simp only [Functor.whiskerRight_app,← compareNatural,eq]

include α in
lemma strict_tests (D : DayModel) {X Y : Reedy.Diagram} (u v : X ⟶ Y)
    (h : ∀ i, orthQ.map (u.app i) = orthQ.map (v.app i)) :
    ∃ y : ∀ i, S.functor.obj (L.obj ((nodes X).obj i)) ⟶ L.obj ((nodes Y).obj (TelescopeSpec.next i)),
      ∀ (Z : H) (w : L.obj (vertex Y) ⟶ Z),
        L.map (vertexMap u) ≫ w = L.map (vertexMap v) ≫ w ↔
        ∃ x, TelescopeSpec.delta (nodes X ⋙ L ⋙ S.functor) Z x =
          fun i => y i ≫ L.map (inclusion Y (TelescopeSpec.next i)) ≫ w := by
  have ht : TelescopeSpec.Tel _ (L.mapCocone (summit X)) :=
    Telescope.preserve _ _ D.loc.symm (colimit.cocone (replace.obj X)) (colimitTel D X)
  let g : Bool → (X ⟶ Y) := fun b => if b then u else v
  refine pair_obstruction S α (d := summit Y) ht (fun b => nodeMap (g b))
    (fun b => vertexMap (g b)) ?_ (equal_nodes D u v h)
  intro b i
  change restriction.map ((replace.map (g b)).app i) ≫ restriction.map (includeAt Y i) =
    restriction.map (includeAt X i) ≫ restriction.map (total.map (g b))
  rw [← restriction.map_comp,← restriction.map_comp,include_natural]

omit p in
lemma vertex_iso {X Y : Reedy.Diagram} (u : X ⟶ Y) (hu : W u) :
    IsIso (L.map (vertexMap u)) := by
  have : IsIso (orthQ.map (total.map u)) := total_inverts _ hu
  exact convenientStableEquivalence.Q_inverts _ (reflectsOrthWeak (total.map u))

omit p in
lemma node_iso (_D : DayModel) {X Y : Reedy.Diagram} (u : X ⟶ Y) (hu : W u) (i : Index) :
    IsIso (L.map ((nodeMap u).app i)) := by
  have h : orthWeak ((replace.map u).app i) := by
    let := StableModel.stableTwo restriction.{0}
    apply orthWeak.of_postcomp _ _ (project_weak Y i)
    change orthWeak ((replace.map u ≫ project Y).app i)
    rw [project_natural]
    exact orthWeak.comp_mem _ _ (project_weak X i) (hu i)
  exact convenientStableEquivalence.Q_inverts _ h

omit p in
lemma vertex_nat {X Y : Reedy.Diagram} (u : X ⟶ Y) (i : Index) :
    L.map ((nodeMap u).app i) ≫ L.map (inclusion Y i) =
      L.map (inclusion X i) ≫ L.map (vertexMap u) := by
  unfold inclusion vertexMap nodeMap
  rw [← L.map_comp,← L.map_comp,Functor.whiskerRight_app,← restriction.map_comp,
    ← restriction.map_comp,include_natural]

abbrev sourceIso (D : DayModel) {X Y : Reedy.Diagram} (u : X ⟶ Y) (hu : W u) :
    nodes X ⋙ L ≅ nodes Y ⋙ L :=
  NatIso.ofComponents (fun i => @asIso _ _ _ _ _ (node_iso D u hu i))
    (fun f => (Functor.whiskerRight (nodeMap u) L).naturality f)

abbrev Xof (M : Realization B) (E : Exhaustion B) (P : Base B) := (stages M E P).diagram

def stageIso (M : Realization B) (E : Exhaustion B) (P : Base B) :
    nodes (Xof M E P) ⋙ L ≅ filtered M E P ⋙ L := by
  let X := Xof M E P
  let t := Functor.whiskerRight (project X) (restriction ⋙ L)
  have h (i) : IsIso (t.app i) := convenientStableEquivalence.Q_inverts _ (project_weak X i)
  exact (NatIso.ofComponents (fun i => asIso (t.app i)) (fun f => t.naturality f)) ≪≫
    Functor.isoWhiskerLeft (filtered M E P) roundTrip

def tipIso (M : Realization B) (E : Exhaustion B) (P : Base B) :
    L.obj (vertex (Xof M E P)) ≅ M.T P := by
  let X := stages M E P
  have := X.iso
  have : IsIso (L.map (restriction.map (augment X.cone))) :=
    convenientStableEquivalence.Q_inverts _ (reflectsOrthWeak (augment X.cone))
  exact asIso (L.map (restriction.map (augment X.cone))) ≪≫ roundTrip.app (M.obj P).E

omit p in
lemma tip_leg (M : Realization B) (E : Exhaustion B) (P : Base B) (i : Index) :
    L.map (inclusion (Xof M E P) i) ≫ (tipIso M E P).hom =
      (stageIso M E P).hom.app i ≫ M.arrow (inc E P i) := by
  let X := stages M E P
  change L.map (restriction.map (includeAt X.diagram i)) ≫
    L.map (restriction.map (augment X.cone)) ≫ roundTrip.hom.app (M.obj P).E =
    (L.map (restriction.map ((project X.diagram).app i)) ≫ roundTrip.hom.app _) ≫ _
  rw [← Category.assoc,← L.map_comp,← restriction.map_comp,include_augment,
    restriction.map_comp,L.map_comp,Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (roundTrip.hom.naturality (M.map (inc E P i)))

omit p in
lemma tip_formula (D : DayModel) (M : Realization B) (E : Exhaustion B) (P : Base B) :
    (D.compare (total.obj (Xof M E P))).hom ≫ D.e.functor.map (tipIso M E P).hom =
    orthQ.map (augment (stages M E P).cone) ≫ (resolved M D P).iso.hom := by
  let X := stages M E P
  change _ ≫ D.e.functor.map (L.map (restriction.map (augment X.cone)) ≫
    roundTrip.hom.app (M.obj P).E) = _
  rw [D.e.functor.map_comp,← Category.assoc,← compareNatural,Category.assoc]
  rfl

omit p in
lemma tip_roof (D : DayModel) (a : Operation M E) (P : Base B)
    {U V : Reedy.Diagram} (r : U ⟶ Xof M E P) (j : Xof M E P ⟶ V) (f : U ⟶ V)
    (hj : W j) [IsIso (L.map (vertexMap j))]
    (e : W.Q.map r ≫ (Jd).map (a.iso P).hom ≫ W.Q.map j = W.Q.map f) :
    L.map (vertexMap f) ≫ inv (L.map (vertexMap j)) ≫ (tipIso M E P).hom =
    L.map (vertexMap r) ≫ (tipIso M E P).hom ≫ value D a P := by
  let X := stages M E P
  have := X.iso
  have := vertex_iso j hj
  have hj' : IsIso (orthQ.map (total.map j)) := total_inverts _ hj
  have h := congrArg realize.map e
  rw [realize.map_comp,realize.map_comp,realize_map,realize_map,realize_map] at h
  have t : (D.compare (total.obj V)).hom ≫ D.e.functor.map (inv (L.map (vertexMap j))) =
      inv (orthQ.map (total.map j)) ≫ (D.compare (total.obj X.diagram)).hom := by
    rw [← cancel_epi (orthQ.map (total.map j)),← Category.assoc,compareNatural,
      Category.assoc,← D.e.functor.map_comp,IsIso.hom_inv_id_assoc]
    change _ ≫ D.e.functor.map (L.map (vertexMap j) ≫ inv (L.map (vertexMap j))) = _
    rw [IsIso.hom_inv_id,D.e.functor.map_id,Category.comp_id]
  apply D.e.functor.map_injective
  rw [← cancel_epi (D.compare (total.obj U)).hom]
  simp only [D.e.functor.map_comp,← Category.assoc]
  unfold vertexMap
  rw [← compareNatural,← compareNatural,Category.assoc (orthQ.map (total.map f)),t,
    Category.assoc (orthQ.map (total.map r)),tip_formula,Category.assoc,
    Category.assoc (inv (orthQ.map (total.map j))),tip_formula,value,D.e.functor.map_preimage]
  unfold Augmented.descend
  rw [← h]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,IsIso.hom_inv_id_assoc]

lemma delta_transport {A B : Index ⥤ H} (e : A ≅ B) (Z : H)
    (y : ∀ i, A.obj i ⟶ Z) :
    (∃ x, TelescopeSpec.delta A Z x = y) ↔
    ∃ x, TelescopeSpec.delta B Z x = fun i => e.inv.app i ≫ y i := by
  have go {C D : Index ⥤ H} (r : C ⟶ D) (v : ∀ i, D.obj i ⟶ Z) :
      (∃ x, TelescopeSpec.delta D Z x = v) →
      ∃ x, TelescopeSpec.delta C Z x = fun i => r.app i ≫ v i := by
    rintro ⟨x,rfl⟩
    refine ⟨fun i => r.app i ≫ x i,?_⟩
    funext i
    change r.app i ≫ x i - C.map (TelescopeSpec.step i) ≫ r.app _ ≫ x _ =
      r.app i ≫ (x i - D.map (TelescopeSpec.step i) ≫ x _)
    rw [Preadditive.comp_sub,← Category.assoc,r.naturality,Category.assoc]
  refine ⟨go e.inv y,fun h => ?_⟩
  simpa only [Iso.hom_inv_id_app_assoc] using go e.hom _ h

omit p in
lemma target_leg (D : DayModel) (P : Base B)
    {V : Reedy.Diagram} (j : Xof M E P ⟶ V) (hj : W j)
    [IsIso (L.map (vertexMap j))] (i : Index) :
    L.map (inclusion V i) ≫ inv (L.map (vertexMap j)) ≫ (tipIso M E P).hom =
    ((sourceIso D j hj).symm ≪≫ stageIso M E P).hom.app i ≫ M.arrow (inc E P i) := by
  rw [← cancel_epi ((sourceIso D j hj).hom.app i)]
  change L.map ((nodeMap j).app i) ≫ _ =
    (sourceIso D j hj).hom.app i ≫
      ((sourceIso D j hj).inv.app i ≫ (stageIso M E P).hom.app i) ≫ _
  rw [← Category.assoc,vertex_nat,Category.assoc,IsIso.hom_inv_id_assoc,tip_leg,
    Category.assoc,Iso.hom_inv_id_app_assoc]

include α in
lemma test_at (D : DayModel) (a : Operation M E) (P : Base B) :
    ∃ z : ∀ i, (filtered M E P ⋙ L ⋙ S.functor).obj i ⟶ M.T (part E P (TelescopeSpec.next i)),
      ∀ (Z : H) (v : M.T P ⟶ Z), value D a P ≫ v = v ↔
        ∃ x, TelescopeSpec.delta (filtered M E P ⋙ L ⋙ S.functor) Z x =
          fun i => z i ≫ M.arrow (inc E P (TelescopeSpec.next i)) ≫ v := by
  obtain ⟨U,V,r,j,f,hr,hj,e⟩ := roof D (X := Xof M E P) (Y := Xof M E P)
    ((Jd).map (a.iso P).hom)
  have wj : W j := fun i => (hj i).2
  have ir := vertex_iso r hr
  have ij := vertex_iso j wj
  have hn (i) : orthQ.map (f.app i) = orthQ.map ((r ≫ j).app i) := by
    have eq := congrArg (Reedy.evaluate i).map e
    rw [Functor.map_comp,Functor.map_comp,eval_node _ i (a.node P i.down)] at eq
    erw [Category.id_comp,
      ← Functor.map_comp,← W.Q.map_comp,evaluate_map,evaluate_map] at eq
    exact eq.symm
  obtain ⟨y,hy⟩ := strict_tests S α D f (r ≫ j) hn
  let A : nodes U ⋙ L ⋙ S.functor ≅ filtered M E P ⋙ L ⋙ S.functor :=
    Functor.isoWhiskerRight (sourceIso D r hr ≪≫ stageIso M E P) S.functor
  let T := (sourceIso D j wj).symm ≪≫ stageIso M E P
  let t := inv (L.map (vertexMap j)) ≫ (tipIso M E P).hom
  have tl (i) : L.map (inclusion V i) ≫ t = T.hom.app i ≫ M.arrow (inc E P i) :=
    target_leg D P j wj i
  have ef : L.map (vertexMap f) ≫ t =
      L.map (vertexMap r) ≫ (tipIso M E P).hom ≫ value D a P := tip_roof D a P r j f wj e
  have ej : L.map (vertexMap (r ≫ j)) ≫ t = L.map (vertexMap r) ≫ (tipIso M E P).hom := by
    have k : vertexMap (r ≫ j) = vertexMap r ≫ vertexMap j := by
      unfold vertexMap
      rw [total.map_comp,restriction.map_comp]
    unfold t
    rw [k,L.map_comp,Category.assoc,IsIso.hom_inv_id_assoc]
  refine ⟨fun i => A.inv.app i ≫ y i ≫ T.hom.app (TelescopeSpec.next i),?_⟩
  intro Z v
  have h := hy Z (t ≫ v)
  rw [← Category.assoc,ef,← Category.assoc (L.map (vertexMap (r ≫ j))),ej,
    Category.assoc,Category.assoc,Category.assoc,cancel_epi,cancel_epi] at h
  refine h.trans ((delta_transport A Z _).trans ?_)
  simp only [← Category.assoc (L.map (inclusion V _)) t,tl]
  simp only [Category.assoc]

end Controlled

theorem controlledTests (D : DayModel) (a : Operation M E) [Preadditive H]
    (S : H ≌ H) (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor) :
    ∃ z, ControlTests D a S z := by
  choose z hz using Controlled.test_at S α D a
  exact ⟨z,hz⟩

theorem controlledValue : controlledValueSpec := by
  intro B M E D a p S α
  obtain ⟨z,hz⟩ := controlledTests D a S α
  exact ⟨value D a,z,value_iff D a,fun u => value_natural D a u,hz⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
