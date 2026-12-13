import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZariskiTorsors
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MarkedLines
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06Units
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06Compare
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06Frames
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06Autos
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06Ratio
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06RatioPull
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open GeoVolumeTwo.Zariski GeoVolumeTwo.ZariskiTorsors GeoVolumeTwo.LineLifting
open private transportIsCohomological from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections

universe u
noncomputable section
namespace GeoVolumeTwo.MOD06
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

variable {X W : Scheme.{u}}

def classes (X : Scheme.{u}) : ClassMap X := fun F P => boundary F (model P).q

theorem classified (X : Scheme.{u}) : Classifies (classes X) ∧ Normalized (classes X) := by
  constructor
  · refine ⟨model_surjective, ?_, @change_boundary X, @product_boundary X⟩
    intro F P R
    have h := change_boundary (𝟙 F) P R
    rw [CategoryTheory.Functor.map_id, change_id_iff] at h
    exact h
  · intro F P
    exact ⟨(model P).q, (model P).coord, rfl, (model P).project,
      fun i t => (model P).res i t, (model P).translate⟩

theorem cohomological (X : Scheme.{u}) : IsCohomological (system X) :=
  transportIsCohomological _ (rightDelta _ _ (global X)) _ _

theorem vanishing {S : ShortComplex (Ab X)} (s : S.ShortExact)
    (c : ClassMap X) (hc : Classifies c) (P : Torsor S.X₃) :
    (system X).δ s 1 (c _ P) = 0 ↔ ∃ R : Torsor S.X₂, Change S.g R P := by
  have h := (cohomological X).exact₃ s 1
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := (ShortComplex.ab_exact_iff _).mp h.exact (c _ P) hz
    obtain ⟨R,rfl⟩ := hc.1 S.X₂ y
    exact ⟨R, (hc.2.2.1 _ _ _ _ _).mp hy⟩
  · rintro ⟨R,hR⟩
    rw [← (hc.2.2.1 _ _ _ _ _).mpr hR]
    exact ConcreteCategory.congr_hom h.zero (c _ R)

section
variable (F : Ab X ⥤ Ab W) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def composed : CohomologicalSystem (Ab X) AddCommGrpCat.{u} where
  value n := F ⋙ (system W).value n
  δ h n := (system W).δ (h.map_of_exact F) n

theorem composed_exact : IsCohomological (composed F) where
  additive n := by
    have := (cohomological W).additive n
    exact inferInstanceAs (F ⋙ (system W).value n).Additive
  naturality s t a n := (cohomological W).naturality (s.map_of_exact F) (t.map_of_exact F)
    (F.mapShortComplex.map a) n
  exact₁ s n := (cohomological W).exact₁ (s.map_of_exact F) n
  exact₂ s n := (cohomological W).exact₂ (s.map_of_exact F) n
  exact₃ s n := (cohomological W).exact₃ (s.map_of_exact F) n
  mono_zero s := (cohomological W).mono_zero (s.map_of_exact F)

variable (f : W ⟶ X) (adj : F ⊣ direct f)

include adj in
theorem pull_of_adjunction : Nonempty (Pull f) := by
  let z : (system X).value 0 ⟶ (composed F).value 0 :=
    { app := fun M => (adj.unit.app M).hom.app (op ⊤)
      naturality := fun {M N} u =>
        congrArg (fun v : M ⟶ (direct f).obj (F.obj N) => v.hom.app (op ⊤))
          (adj.unit.naturality u) }
  have univ : IsUniversalCohomological (system X) :=
    universal_of_injective_vanishing _ (cohomological X)
      (fun J _ n => (global X).isZero_rightDerived_obj_injective_succ n J)
  obtain ⟨φ,hφ,-⟩ := univ _ (composed_exact F) z
  let tr := fun {M N} (a : M ⟶ (direct f).obj N) => (adj.homEquiv M N).symm a
  refine ⟨⟨fun n M N a => (φ.component n).app M ≫ ((system W).value n).map (tr a),
    ?_, ?_⟩⟩
  · intro M N a
    rw [hφ]
    exact congrArg (fun v : M ⟶ (direct f).obj N => v.hom.app (op ⊤))
      ((adj.homEquiv M N).apply_symm_apply a)
  · intro S T s t a b c n _ h₁ h₂
    let k : S.map F ⟶ T :=
      { τ₁ := tr a
        τ₂ := tr b
        τ₃ := tr c
        comm₁₂ := by
          change tr a ≫ T.f = F.map S.f ≫ tr b
          rw [← adj.homEquiv_naturality_left_symm, h₁, adj.homEquiv_naturality_right_symm]
        comm₂₃ := by
          change tr b ≫ T.g = F.map S.g ≫ tr c
          rw [← adj.homEquiv_naturality_left_symm, h₂, adj.homEquiv_naturality_right_symm] }
    have h := (cohomological W).naturality (s.map_of_exact F) t k n
    rw [← Category.assoc, φ.comm, Category.assoc, Category.assoc]
    exact congrArg (fun r => (φ.component n).app S.X₃ ≫ r) h.symm
end

attribute [local instance] reflectsLimits_of_reflectsIsomorphisms in
private theorem finite {A B : TopCat.{u}} (g : A ⟶ B) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} g) := by
  unfold TopCat.Sheaf.pullback
  have : RepresentablyFlat (TopologicalSpace.Opens.map g) := by infer_instance
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

theorem pull_exists (f : W ⟶ X) : Nonempty (Pull f) := by
  let F := TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base
  have : PreservesFiniteLimits F := finite f.base
  have : F.IsLeftAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction _ f.base).isLeftAdjoint
  have : PreservesColimits F := by infer_instance
  let := preservesBinaryBiproducts_of_preservesBinaryProducts F
  let := Functor.additive_of_preservesBinaryBiproducts F
  exact pull_of_adjunction F f (TopCat.Sheaf.pullbackPushforwardAdjunction _ _)

variable {F : Ab X} {G : Ab W} {f : W ⟶ X}

/-- An arrow to a direct image extends to a comparison of injective presentations.
Exactness of inverse image ensures that direct image preserves injectives. -/
theorem compare_presentations (a : F ⟶ (direct f).obj G) :
    ∃ (b : I F ⟶ (direct f).obj (I G)) (c : Q F ⟶ (direct f).obj (Q G)),
      inc F ≫ b = a ≫ (direct f).map (inc G) ∧
      proj F ≫ c = b ≫ (direct f).map (proj G) := by
  have := finite f.base
  have : Injective ((direct f).obj (I G)) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f.base).map_injective
      (I G) inferInstance
  let j := (direct f).map (inc G)
  let k := (direct f).map (proj G)
  let b := Injective.factorThru (a ≫ j) (inc F)
  have hb : inc F ≫ b = a ≫ j := Injective.comp_factorThru _ _
  have hk : j ≫ k = 0 := by
    unfold j k
    rw [← Functor.map_comp, show inc G ≫ proj G = 0 from (injectiveSequence G).zero]
    rfl
  let c := cokernel.desc (inc F) (b ≫ k) (by rw [← Category.assoc, hb, Category.assoc, hk, comp_zero])
  have hc : proj F ≫ c = b ≫ k := cokernel.π_desc _ _ _
  exact ⟨b,c,hb,hc⟩

/-- Ordinary pullback on sections and compatibility with boundaries force
the maps on H¹ and H², regardless of the chosen construction of pullback. -/
theorem pull_unique (p q : Pull f) (n : ℕ) (hn : n ≤ 2) (a : F ⟶ (direct f).obj G) :
    p.map n F G a = q.map n F G a := by
  induction n generalizing F G with
  | zero => rw [p.zero, q.zero]
  | succ n ih =>
    obtain ⟨b,c,hb,hc⟩ := compare_presentations a
    have := dimensionShift_epi _ (cohomological X)
      (fun J _ i => (global X).isZero_rightDerived_obj_injective_succ i J) F n
    apply (cancel_epi ((system X).δ (injectiveSequence_shortExact F) n)).mp
    have eq (r : Pull f) := r.boundary _ _ (injectiveSequence_shortExact F)
      (injectiveSequence_shortExact G) a b c n hn hb hc
    exact (eq p).trans ((congrArg (· ≫ (system W).δ (injectiveSequence_shortExact G) n)
      (ih (Nat.le_of_succ_le hn) c)).trans (eq q).symm)

/-- Equivariant maps of local sections along f induce the usual H¹ pullback. -/
theorem pull_class (p : Pull f) (a : F ⟶ (direct f).obj G)
    (P : Torsor F) (R : Torsor G)
    (e : ∀ U, P.S U → R.S (f ⁻¹ᵁ U))
    (hn : ∀ {U V} (i : V ⟶ U) t,
      e V (P.res i t) = R.res ((TopologicalSpace.Opens.map f.base).map i) (e U t))
    (ha : ∀ U x t, e U (P.act U x t) = R.act _ (app a U x) (e U t)) :
    p.map 1 _ _ a (classes X F P) = classes W G R := by
  obtain ⟨b,c,hb,hc⟩ := compare_presentations a
  let j := (direct f).map (inc G)
  let k := (direct f).map (proj G)
  have h := p.boundary _ _ (injectiveSequence_shortExact F) (injectiveSequence_shortExact G)
    a b c 0 (by decide) hb hc
  rw [p.zero] at h
  refine (ConcreteCategory.congr_hom h (model P).q).trans ?_
  change boundary G (app c ⊤ (model P).q) = boundary G (model R).q
  rw [boundary_eq]
  let y : ∀ U, P.S U → Sec ((direct f).obj (I G)) U := fun U t => (model R).coord _ (e U t)
  have yn {U V} (i : V ⟶ U) (t : P.S U) : y V (P.res i t) =
      restrict ((direct f).obj (I G)) i (y U t) := by
    unfold y
    rw [hn]
    exact (model R).res _ _
  have ya U x t : y U (P.act U x t) = app j U (app a U x) + y U t := by
    unfold y
    rw [ha]
    exact (model R).translate _ _ _
  obtain ⟨z,hz⟩ := (single P).descend (F := (direct f).obj (I G))
    (fun U t => app b U ((model P).coord U t) - y U t) (by
      intro U V i t
      change app b V ((model P).coord V (P.res i t)) - y V (P.res i t) =
        restrict ((direct f).obj (I G)) i _
      rw [Model.res, app_res, yn, map_sub]) (by
      intro U s t
      obtain ⟨x,rfl⟩ := (P.regular U s).2 t
      have hh : app b U (app (inc F) U x) = app j U (app a U x) :=
        ConcreteCategory.congr_hom (congrArg (fun v : F ⟶ (direct f).obj (I G) =>
          v.hom.app (op U)) hb) x
      dsimp only
      rw [Model.translate, map_add, hh, ya, add_sub_add_left_eq_sub])
  refine ⟨z, ?_⟩
  change app k ⊤ z = app c ⊤ (model P).q - (show Sec ((direct f).obj (Q G)) ⊤ from (model R).q)
  apply (single P).ext (F := (direct f).obj (Q G))
  intro U t
  have hh : app k U (app b U ((model P).coord U t)) =
      app c U (app (proj F) U ((model P).coord U t)) :=
    ConcreteCategory.congr_hom (congrArg (fun v : I F ⟶ (direct f).obj (Q G) =>
      v.hom.app (op U)) hc.symm) _
  rw [← app_top, hz U t, map_sub, hh, Model.project, app_top, map_sub]
  exact congrArg (_ - ·) ((model R).project _ (e U t))

open LineLifting.Thickening

def Along (f : W ⟶ X) {F : Ab X} {G : Ab W} (a : F ⟶ (direct f).obj G)
    (P : Torsor F) (R : Torsor G) : Prop :=
  ∃ e : ∀ U, P.S U → R.S (f ⁻¹ᵁ U),
    (∀ {U V} (i : V ⟶ U) t,
      e V (P.res i t) = R.res ((TopologicalSpace.Opens.map f.base).map i) (e U t)) ∧
    ∀ U x t, e U (P.act U x t) = R.act _ (app a U x) (e U t)

theorem Along.eq (p : Pull f) {a : F ⟶ (direct f).obj G} {P : Torsor F} {R : Torsor G}
    (h : Along f a P R) :
    p.map 1 _ _ a (classes X F P) = classes W G R := by
  obtain ⟨e,hn,ha⟩ := h
  exact pull_class p a P R e hn ha

abbrev Seq (D : Thickening.{u}) := D.Sequence (unitSheaf D.Y) (unitSheaf D.X)
abbrev framesOf (L : LineBundle X) := frameTorsor (unitSheaf X) L

def obstruction {D : Thickening.{u}} (s : Seq D) : D.Ob :=
  fun L => (system D.X).δ s.exactness 1 (classes D.X _ (framesOf L))

theorem obstruction_iff {D : Thickening.{u}} (s : Seq D)
    (h : ∀ L : LineBundle D.X, (∃ P, Change s.red P (framesOf L)) ↔ Nonempty (D.Lift L)) :
    D.Obstruction (classes D.X) (obstruction s) := by
  refine ⟨_,_,s,fun L => ⟨⟨_,frameTorsor_frames _ L,rfl⟩,?_⟩⟩
  exact (vanishing s.exactness _ (classified D.X).1 (framesOf L)).trans (h L)

variable {D E : Thickening.{u}}

theorem obstruction_pull (m : Thickening.Map E D) (p : Pull m.f) (s : Seq D) (t : Seq E)
    (a : D.ideal ⟶ (direct m.f).obj E.ideal)
    (b : D.push.obj (unitSheaf D.Y).group ⟶ (direct m.f).obj (E.push.obj (unitSheaf E.Y).group))
    (c : (unitSheaf D.X).group ⟶ (direct m.f).obj (unitSheaf E.X).group)
    (h₁ : s.inc ≫ b = a ≫ (direct m.f).map t.inc)
    (h₂ : s.red ≫ c = b ≫ (direct m.f).map t.red)
    (L : LineBundle D.X) (K : LineBundle E.X)
    (h : Along m.f c (framesOf L) (framesOf K)) :
    p.map 2 _ _ a (obstruction s L) = obstruction t K := by
  have hn := p.boundary _ _ s.exactness t.exactness a b c 1 (by decide) h₁ h₂
  exact (ConcreteCategory.congr_hom hn (classes D.X _ (framesOf L))).trans
    (congrArg (fun x => (system E.X).δ t.exactness 1 x) (h.eq p))

theorem difference_pull (m : Thickening.Map E D) (p : Pull m.f)
    (a : D.ideal ⟶ (direct m.f).obj E.ideal)
    {d : D.Diff} {d' : E.Diff} (hd : D.Principal (classes D.X) d)
    (hd' : E.Principal (classes E.X) d')
    {L : LineBundle D.X} {K : LineBundle E.X}
    (A C : D.Lift L) (B J : E.Lift K)
    (h : ∀ P R, Ratio A C P → Ratio B J R → Along m.f a P R) :
    p.map 1 _ _ a (d L A C) = d' K B J := by
  obtain ⟨P,hP⟩ := (classified D.X).1.1 D.ideal (d L A C)
  obtain ⟨R,hR⟩ := (classified E.X).1.1 E.ideal (d' K B J)
  rw [← hP, ← hR]
  exact (h P R (((hd L A C).1 P).mp hP.symm) (((hd' K B J).1 R).mp hR.symm)).eq p

open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open private pullSection_frame pullSection_smul pullSection_map pullSection_restrict from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

theorem frames_along (f : W ⟶ X)
    (c : (unitSheaf X).group ⟶ (direct f).obj (unitSheaf W).group)
    (hc : ∀ U a, ((unitSheaf W).units _ (app c U a)).toMul.val =
      f.app U ((unitSheaf X).units U a).toMul.val)
    {L : LineBundle X} {K : LineBundle W} (l : (modulePullback f).obj L.val ≅ K.val) :
    Along f c (framesOf L) (framesOf K) := by
  let e (U : X.Opens) (s : Frame L.val U) : Frame K.val (f ⁻¹ᵁ U) :=
    ⟨_, map_frame l ⟨_, pullSection_frame f (M := L.val) s.val s.property⟩⟩
  refine ⟨e, ?_, ?_⟩
  · intro U V i s
    apply Subtype.ext
    let t : Frame L.val U := s
    let j := (TopologicalSpace.Opens.map f.base).map i
    have h : pullSection f (M := L.val) (V := V) (L.val.presheaf.map i.op t.val) =
        ((modulePullback f).obj L.val).presheaf.map j.op (pullSection f (M := L.val) t.val) :=
      pullSection_restrict f (M := L.val) i.le t.val
    exact (congrArg (l.hom.app _) h).trans
      (ConcreteCategory.congr_hom (l.hom.mapPresheaf.naturality j.op) _)
  · intro U a s
    apply Subtype.ext
    let t : Frame L.val U := s
    let r := ((unitSheaf X).units U a).toMul.val
    change l.hom.app _ (pullSection f (M := L.val) (r • t.val)) =
      ((unitSheaf W).units _ (app c U a)).toMul.val •
        l.hom.app _ (pullSection f (M := L.val) t.val)
    rw [pullSection_smul, l.hom.app_smul, hc]

theorem pulled_exists (m : Thickening.Map E D)
    {L : LineBundle D.X} {K : LineBundle E.X} (l : (modulePullback m.f).obj L.val ≅ K.val)
    (A : D.Lift L) : ∃ B b, Pulled m l A B b := by
  let N := SchemeFoundations.LineBundles.pullbackLineBundle m.g A.line
  let k : (modulePullback E.i).obj N.val ≅ K.val :=
    (Scheme.Modules.pullbackComp E.i m.g).app A.line.val ≪≫
    eqToIso (congrArg (fun p => (modulePullback p).obj A.line.val) m.comm) ≪≫
    ((Scheme.Modules.pullbackComp m.f D.i).app A.line.val).symm ≪≫
    (modulePullback m.f).mapIso A.marking ≪≫ l
  refine ⟨⟨N,k⟩, Iso.refl _, ?_⟩
  unfold Pulled Specs.GeoVolumeTwo.MOD06RatioPull.Compatible
  rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

open GeoVolumeTwo.MOD06Autos (res)

def globalVal (D : Thickening.{u}) (x : Sec D.ideal ⊤) : Γ(D.Y,⊤) := D.val ⊤ x

theorem scalar_on_opens {e : D.Autos} (he : D.Scalars e)
    {L : LineBundle D.X} (A : D.Lift L) (x : Multiplicative (Sec D.ideal ⊤))
    (V : D.Y.Opens) (s : Γ(A.line.val,V)) :
    (e L A x).asIso.hom.val.hom.app V s =
      res D.Y V (1 + globalVal D x.toAdd) • s := by
  have hv : D.up (D.i ⁻¹ᵁ V) = V := by
    ext y
    let h := thickeningHomeomorph D.i D.sq
    change h (h.symm y) ∈ V ↔ y ∈ V
    rw [h.apply_symm_apply]
  generalize hu : D.i ⁻¹ᵁ V = U at hv
  subst V
  rw [he, map_add (res D.Y (D.up U)).hom, map_one (res D.Y (D.up U)).hom]
  have hn := MOD06Compare.val_res D.i D.sq (homOfLE (show U ≤ ⊤ from le_top)) x.toAdd
  exact congrArg (fun a : Γ(D.Y,D.up U) => (1 + a) • s) hn

theorem scalar_pull (m : Thickening.Map E D) (a : D.ideal ⟶ (direct m.f).obj E.ideal)
    (ha : ∀ U x, E.val _ (a.hom.app (op U) x) =
      m.g.appLE _ _ (inverseOpen m U) (D.val U x))
    {e : D.Autos} {e' : E.Autos} (he : D.Scalars e) (he' : E.Scalars e')
    {L : LineBundle D.X} {K : LineBundle E.X} (A : D.Lift L) (B : E.Lift K)
    (b : (modulePullback m.g).obj A.line.val ≅ B.line.val)
    (x : Multiplicative (Sec D.ideal ⊤)) :
    (modulePullback m.g).map (e L A x).asIso.hom.val.hom ≫ b.hom =
      b.hom ≫ (e' K B (Multiplicative.ofAdd (a.hom.app (op ⊤) x.toAdd))).asIso.hom.val.hom := by
  let y : Multiplicative (Sec E.ideal ⊤) := Multiplicative.ofAdd (a.hom.app (op ⊤) x.toAdd)
  have hy : globalVal E y.toAdd = m.g.app ⊤ (globalVal D x.toAdd) := by
    rw [Scheme.Hom.app_eq_appLE]
    exact ha ⊤ x.toAdd
  apply ((Scheme.Modules.pullbackPushforwardAdjunction m.g).homEquiv _ _).injective
  apply Scheme.Modules.hom_ext
  intro V
  ext s
  change b.hom.app _ (((Scheme.Modules.pullback m.g).map (e L A x).asIso.hom.val.hom).app
      (m.g ⁻¹ᵁ V) (pullSection m.g (M := A.line.val) s)) =
    (e' K B y).asIso.hom.val.hom.app _ (b.hom.app _ (pullSection m.g (M := A.line.val) s))
  have hn (r : Γ(D.Y,⊤)) : m.g.app V (res D.Y V r) =
      res E.Y (m.g ⁻¹ᵁ V) (m.g.app ⊤ r) :=
    ConcreteCategory.congr_hom (m.g.naturality (homOfLE (show V ≤ ⊤ from le_top)).op) r
  rw [pullSection_map, scalar_on_opens he, pullSection_smul, b.hom.app_smul,
    scalar_on_opens he', hn, map_add (m.g.app ⊤).hom, map_one (m.g.app ⊤).hom, hy]

/-- Translation in a coordinate system on a nonempty set. -/
@[instance_reducible] private def torsorOfCoordinates {G P : Type*} [AddCommGroup G] (q : P ≃ G) :
    AddTorsor G P where
  vadd x a := q.symm (x + q a)
  vsub b a := q b - q a
  nonempty := ⟨q.symm 0⟩
  zero_vadd a := by
    change q.symm (0 + q a) = a
    rw [zero_add, q.symm_apply_apply]
  add_vadd x y a := by
    change q.symm (x + y + q a) = q.symm (x + q (q.symm (y + q a)))
    rw [q.apply_symm_apply, add_assoc]
  vsub_vadd' b a := by
    change q.symm (q b - q a + q a) = b
    rw [sub_add_cancel, q.symm_apply_apply]
  vadd_vsub' x a := by
    change q (q.symm (x + q a)) - q a = x
    rw [q.apply_symm_apply, add_sub_cancel_right]

/-- Use a single lift as origin. The cocycle identity makes the resulting
subtraction independent of the origin and identifies it with the marked ratio. -/
theorem classTorsor {c : ClassMap D.X} {o : D.Ob} {d : D.Diff}
    (ho : D.Obstruction c o) (hd : D.Principal c d) : D.ClassTorsor o d := by
  intro L hz
  obtain ⟨_,_,_,h⟩ := ho
  obtain ⟨O⟩ := (h L).2.mp hz
  have eq (A B : D.Lift L) : d L O A = d L O B ↔ IsIsomorphic A B := by
    rw [Groupoid.isIsomorphic_iff_nonempty_hom, ← (hd L A B).2.1,
      ← (hd L O A).2.2.1 B]
    exact ⟨fun h => add_left_cancel (h.symm.trans (add_zero _).symm), fun h => by rw [h, add_zero]⟩
  let coord : D.LiftClasses L → Coh D.ideal 1 :=
    Quotient.lift (d L O) (fun A B h => (eq A B).mpr h)
  have bij : Function.Bijective coord := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro A B h
      exact Quotient.sound ((eq A B).mp h)
    · intro x
      obtain ⟨A,hA⟩ := (hd L O O).2.2.2 x
      exact ⟨liftClass A, hA⟩
  refine ⟨torsorOfCoordinates (Equiv.ofBijective coord bij), ?_⟩
  intro A B
  change d L O B - d L O A = d L A B
  rw [← (hd L O A).2.2.1 B, add_sub_cancel_left]

theorem sequence_exists (D : Thickening.{u}) : Nonempty (Seq D) := by
  obtain ⟨inc,red,⟨z,se⟩,hi,hr⟩ :=
    MOD06Units.result D.i D.sq (unitSheaf D.Y) (unitSheaf D.X)
  exact ⟨⟨inc,red,z,se,hi,hr⟩⟩

theorem sequence_spec (s : Seq D) :
    LiftGeometry.UnitSequence D.i D.sq (unitSheaf D.Y) (unitSheaf D.X) s.inc s.red :=
  ⟨⟨s.zero,s.exactness⟩,s.inc_val,s.red_val⟩

theorem obstruction_spec (s : Seq D) : D.Obstruction (classes D.X) (obstruction s) :=
  obstruction_iff s fun L =>
    MOD06Frames.result D.i D.sq _ _ s.inc s.red (sequence_spec s) L _ (frameTorsor_frames _ L)

theorem ratios (D : Thickening.{u}) : ∃ d, D.Principal (classes D.X) d := by
  obtain ⟨sur,iso,ch,prod⟩ := (classified D.X).1
  exact MOD06Ratio.result D.i D.sq (classes D.X) sur iso ch prod

theorem natural (m : Thickening.Map E D) (s : Seq D) (t : Seq E)
    {d : D.Diff} {d' : E.Diff} (hd : D.Principal (classes D.X) d)
    (hd' : E.Principal (classes E.X) d') {e : D.Autos} {e' : E.Autos}
    (he : D.Scalars e) (he' : E.Scalars e') :
    Natural m (obstruction s) (obstruction t) d d' e e' := by
  obtain ⟨p⟩ := pull_exists m.f
  obtain ⟨a,b,c,h₁,h₂,ha,hc⟩ :=
    MOD06Compare.result D.i D.sq E.i E.sq m.f m.g m.comm (inverseOpen m)
      _ _ _ _ s.inc s.red t.inc t.red (sequence_spec s) (sequence_spec t)
  refine ⟨p,a,ha,fun L K l => ⟨?_,pulled_exists m l,?_⟩⟩
  · exact obstruction_pull m p s t a b c h₁ h₂ L K (frames_along m.f c hc l)
  · intro A B i hi
    refine ⟨?_,scalar_pull m a ha he he' A B i⟩
    intro C J k hk
    exact difference_pull m p a hd hd' A C B J
      (MOD06RatioPull.result D.i D.sq E.i E.sq m.f m.g m.comm (inverseOpen m)
        a ha L K l A B i hi C J k hk)

/-- MOD06. The boundary of the frame torsor obstructs a marked lift.
When it vanishes the lift classes form an H¹-torsor, with marked
automorphisms given by H⁰. All three identifications respect pullback. -/
theorem lifting : Specs.GeoVolumeTwo.MOD06.lifting.{u} := by
  let s (D : Thickening.{u}) := Classical.choice (sequence_exists D)
  choose d hd using ratios.{u}
  have scalars (D : Thickening.{u}) : ∃ e, D.Scalars e := MOD06Autos.result D.i D.sq
  choose e he using scalars
  exact ⟨classes, fun D => obstruction (s D), d, e, classified,
    fun D => obstruction_spec (s D), hd,
    fun D => classTorsor (obstruction_spec (s D)) (hd D), he,
    fun D E m => natural m (s D) (s E) (hd D) (hd E) (he D) (he E)⟩

end GeoVolumeTwo.MOD06
