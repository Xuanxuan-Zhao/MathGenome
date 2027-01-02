import Mathlib.AlgebraicTopology.ModelCategory.Over
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomJointRecord
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomAssocPresentation

noncomputable section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.JointRecord

open BottSpaceSpec ThomFunctorSpec Filtration ConvolutionSpec OrthogonalComparison OrthogonalSpec
open Filtration.Reedy SequentialModel JointGeometry.Spectra.Specs
open CategoryTheory.MorphismProperty DiagramTensor DiagramTensor.Bounded
open Outer
open Cones (constant)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Endpoint
local notation "Ov" => CategoryTheory.Over

section
variable [ModelCategory Sp.{0}] {S H A : Sp.{0}}

abbrev localize (S : Sp.{0}) := (weakEquivalences (Ov S)).Q

lemma cof (a : H ⟶ S) [IsCofibrant H] : IsCofibrant (CategoryTheory.Over.mk a) := by
  have init : IsInitial (CategoryTheory.Over.mk (initial.to S)) :=
    IsInitial.ofUniqueHom (fun X => CategoryTheory.Over.homMk (initial.to X.left)
      (initialIsInitial.hom_ext _ _)) (fun X f => by
        apply CategoryTheory.Over.OverMorphism.ext
        exact initialIsInitial.hom_ext _ _)
  rw [isCofibrant_iff_of_isInitial (init.to (CategoryTheory.Over.mk a)) init,cofibrations_over_iff]
  have e : (init.to (CategoryTheory.Over.mk a)).left = initial.to H := initialIsInitial.hom_ext _ _
  rw [e]
  infer_instance

lemma fib (p : A ⟶ S) [Fibration p] : IsFibrant (CategoryTheory.Over.mk p) := by
  rw [isFibrant_iff_of_isTerminal (CategoryTheory.Over.mkIdTerminal.from (CategoryTheory.Over.mk p)) CategoryTheory.Over.mkIdTerminal,
    fibrations_over_iff,CategoryTheory.Over.mkIdTerminal_from_left]
  exact inferInstanceAs (Fibration p)

/-- Two paths with a common start, remembering their final endpoints. -/
abbrev ends {Y : Sp.{0}} (J : PathObject Y) :=
  prod.lift (pullback.fst J.p₀ J.p₀ ≫ J.p₁) (pullback.snd J.p₀ J.p₀ ≫ J.p₁)

end
end Endpoint

local notation "Qₛ" => Endpoint.localize

def point (U V : Sp.{0}) : U ⟶ V :=
  ⟨fun _ => BasedMap.const _ _,fun j _ => (V.property.based j).symm⟩

@[simp, reassoc]
lemma comp_point {U V : Sp.{0}} (f : U ⟶ V) (Z : Sp.{0}) :
    f ≫ point V Z = point U Z := by
  apply OrthogonalSpec.Map.ext
  funext n
  exact BasedMap.ext (fun _ => rfl)

@[simp, reassoc]
lemma point_comp (U : Sp.{0}) {V Z : Sp.{0}} (f : V ⟶ Z) :
    point U V ≫ f = point U Z := by
  apply OrthogonalSpec.Map.ext
  funext n
  exact BasedMap.ext (fun _ => (f.level n).point_eq)

section
variable [ModelCategory Sp.{0}] {X Y V : Sp.{0}} [IsFibrant V]
    {J : PathObject V} [J.IsGood]

abbrev doublePath (J : PathObject V) [J.IsGood] := J.symm.trans J

variable {c : Y ⟶ V}

def across (f g : X ⟶ Y) (t : J.RightHomotopy (point Y V) c) :
    CategoryTheory.Over.mk (prod.lift (f ≫ c) (g ≫ c)) ⟶ CategoryTheory.Over.mk (doublePath J).p := by
  let h := pullback.lift (f ≫ t.h) (g ≫ t.h)
    (show (f ≫ t.h) ≫ J.p₀ = (g ≫ t.h) ≫ J.p₀ by simp)
  refine CategoryTheory.Over.homMk h ?_
  change h ≫ Endpoint.ends J = prod.lift (f ≫ c) (g ≫ c)
  apply prod.hom_ext <;> simp [Endpoint.ends,h]

lemma across_diagonal (t v : J.RightHomotopy (point Y V) c) :
    (Qₛ _).map (across (𝟙 Y) (𝟙 Y) t) = (Qₛ _).map (across (𝟙 Y) (𝟙 Y) v) := by
  let b := prod.lift (𝟙 Y ≫ c) (𝟙 Y ≫ c)
  let r := prod.lift J.p₁ J.p₁
  let d : CategoryTheory.Over.mk r ⟶ CategoryTheory.Over.mk (doublePath J).p :=
    CategoryTheory.Over.homMk (pullback.lift (f := J.p₀) (g := J.p₀) (𝟙 J.P) (𝟙 J.P) (show 𝟙 _ ≫ J.p₀ = 𝟙 _ ≫ J.p₀ from rfl))
      (by change _ ≫ Endpoint.ends J = r; apply prod.hom_ext <;> simp [Endpoint.ends,r])
  let p : CategoryTheory.Over.mk r ⟶ CategoryTheory.Over.mk (prod.lift (𝟙 V) (𝟙 V)) :=
    CategoryTheory.Over.homMk J.p₁ (by apply prod.hom_ext <;> simp [r])
  have wp : WeakEquivalence p := (weakEquivalences_over_iff _ _).mpr (inferInstanceAs (WeakEquivalence J.p₁))
  have : IsIso ((Qₛ _).map p) := (weakEquivalences _).Q_inverts _ ((weakEquivalence_iff _).mp wp)
  let z (u : J.RightHomotopy (point Y V) c) : CategoryTheory.Over.mk b ⟶ CategoryTheory.Over.mk r :=
    CategoryTheory.Over.homMk u.h (by apply prod.hom_ext <;> simp [r,b])
  have eq (u : J.RightHomotopy (point Y V) c) : across (𝟙 Y) (𝟙 Y) u = z u ≫ d := by
    apply CategoryTheory.Over.OverMorphism.ext
    apply pullback.hom_ext (f := J.p₀) (g := J.p₀) <;> simp [z,d,across]
  have w : (Qₛ _).map (z t) = (Qₛ _).map (z v) := by
    apply (cancel_mono ((Qₛ _).map p)).mp
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg (Qₛ _).map (CategoryTheory.Over.OverMorphism.ext (t.h₁.trans v.h₁.symm))
  rw [eq t,eq v,Functor.map_comp,Functor.map_comp,w]

def preLeg {Z : Sp.{0}} (f g : X ⟶ Y) (c : Y ⟶ V) (u : Z ⟶ X) :
    CategoryTheory.Over.mk (prod.lift ((u ≫ f) ≫ c) ((u ≫ g) ≫ c)) ⟶ CategoryTheory.Over.mk (prod.lift (f ≫ c) (g ≫ c)) :=
  CategoryTheory.Over.homMk u (by apply prod.hom_ext <;> simp)

lemma across_pre {Z : Sp.{0}} (f g : X ⟶ Y) (u : Z ⟶ X)
    (t : J.RightHomotopy (point Y V) c) :
    preLeg f g c u ≫ across f g t = across (u ≫ f) (u ≫ g) t := by
  apply CategoryTheory.Over.OverMorphism.ext
  apply pullback.hom_ext (f := J.p₀) (g := J.p₀) <;> simp [preLeg,across]

lemma across_eq (f g : X ⟶ Y) (h : RightHomotopyRel f g)
    (t v : J.RightHomotopy (point Y V) c) :
    (Qₛ _).map (across f g t) = (Qₛ _).map (across f g v) := by
  obtain ⟨K,⟨H⟩⟩ := h
  have e : (Qₛ _).map (across K.p₀ K.p₁ t) = (Qₛ _).map (across K.p₀ K.p₁ v) := by
    let i := preLeg K.p₀ K.p₁ c K.ι
    have wi : WeakEquivalence i := (weakEquivalences_over_iff _ _).mpr K.weakEquivalence_ι
    have : IsIso ((Qₛ _).map i) :=
      (weakEquivalences _).Q_inverts _ ((weakEquivalence_iff _).mp wi)
    apply (cancel_epi ((Qₛ _).map i)).mp
    unfold i
    rw [← Functor.map_comp,← Functor.map_comp,across_pre,across_pre,K.ι_p₀,K.ι_p₁]
    exact across_diagonal t v
  have aux (u : X ⟶ K.P) : (Qₛ _).map (across (u ≫ K.p₀) (u ≫ K.p₁) t) = (Qₛ _).map (across (u ≫ K.p₀) (u ≫ K.p₁) v) := by
    rw [← across_pre,← across_pre,Functor.map_comp,Functor.map_comp,e]
  let R (a b : X ⟶ Y) := (Qₛ _).map (across a b t) = (Qₛ _).map (across a b v)
  have r : R (H.h ≫ K.p₀) (H.h ≫ K.p₁) := aux H.h
  rw [H.h₀,H.h₁] at r
  exact r

abbrev through (f g : X ⟶ Y) (t : J.RightHomotopy (point Y V) c) :
    (doublePath J).RightHomotopy (f ≫ c) (g ≫ c) :=
  ⟨(across f g t).left,by change _ ≫ pullback.fst J.p₀ J.p₀ ≫ J.p₁ = _; simp [across],
    by change _ ≫ pullback.snd J.p₀ J.p₀ ≫ J.p₁ = _; simp [across]⟩

end

open Localization.Construction

lemma point_zero [Preadditive H] (D : DayModel) (A V : Sp.{0}) :
    D.e.inverse.map (orthQ.map (point A V)) = 0 := by
  let K := (Functor.const SH).obj (D.e.inverse.obj (orthQ.obj V))
  let t : orthQ ⋙ D.e.inverse ⟶ orthQ ⋙ K :=
    { app := fun X => D.e.inverse.map (orthQ.map (point X V))
      naturality := by
        intro X Y f
        change D.e.inverse.map (orthQ.map f) ≫ _ = _ ≫ 𝟙 _
        rw [Category.comp_id,← Functor.map_comp,← Functor.map_comp,comp_point] }
  let a := orthQ.obj A
  let f : a ⟶ a := D.e.inverse.preimage 0
  have e := (natTransExtension (W := orthWeak) (F₁ := D.e.inverse) (F₂ := K) t).naturality f
  change D.e.inverse.map (D.e.inverse.preimage 0) ≫ _ = _ ≫ 𝟙 _ at e
  rw [Functor.map_preimage,zero_comp,Category.comp_id] at e
  unfold a at e
  rw [natTransExtension_app,NatTransExtension.app_eq] at e
  exact e.symm

lemma fibrant_iso (D : DayModel) (Z : SH) :
    ∃ V : Sp.{0}, (letI := D.mc; IsFibrant V) ∧ Nonempty (Z ≅ orthQ.obj V) := by
  letI := D.mc
  let A := (objEquiv orthWeak).symm Z
  let j := FibrantObject.HoCat.iResolutionObj A
  have hj : orthWeak j := by rw [← D.hw,← weakEquivalence_iff]; infer_instance
  have := orthWeak.Q_inverts _ hj
  exact ⟨_,inferInstance,⟨(eqToIso ((objEquiv orthWeak).right_inv Z).symm) ≪≫ asIso (orthQ.map j)⟩⟩

lemma point_of_zero [Preadditive H] (D : DayModel) {S T : H}
    {A V : Sp.{0}} (a : orthQ.obj A ⟶ D.e.functor.obj S)
    (b : D.e.functor.obj T ⟶ orthQ.obj V) :
    a ≫ D.e.functor.map (0 : S ⟶ T) ≫ b = orthQ.map (point A V) := by
  apply D.e.inverse.map_injective
  have h := D.e.unitIso.inv.naturality (0 : S ⟶ T)
  change D.e.inverse.map (D.e.functor.map (0 : S ⟶ T)) ≫ _ = _ ≫ (0 : S ⟶ T) at h
  have e : D.e.inverse.map (D.e.functor.map (0 : S ⟶ T)) = 0 := by
    apply (cancel_mono (D.e.unitIso.inv.app T)).mp
    rw [h,comp_zero,zero_comp]
  rw [Functor.map_comp,Functor.map_comp,e,point_zero,zero_comp,comp_zero]

section
variable [ModelCategory Sp.{0}] {S T : Sp.{0}} {p : T ⟶ S} [Fibration p]
  {A : Reedy.Diagram} (ha : FreeSource A) (s : A ⟶ (Functor.const Index).obj S)

def overLeg {i j : Index} (u : i ⟶ j) : CategoryTheory.Over.mk (show A.obj i ⟶ S from s.app i) ⟶ CategoryTheory.Over.mk (s.app j) :=
  CategoryTheory.Over.homMk (A.map u) ((s.naturality u).trans (Category.comp_id _))

include ha in
/-- Choose strictly compatible representatives of compatible slice-localized maps.
At each successor the source cofibration lifts the adjustment to the next stage. -/
lemma glue (t : ∀ i, CategoryTheory.Over.mk (show A.obj i ⟶ S from s.app i) ⟶ CategoryTheory.Over.mk p)
    (ht : ∀ i, (Qₛ _).map (t i) =
      (Qₛ _).map (overLeg s (TelescopeSpec.step i) ≫ t (TelescopeSpec.next i))) :
    ∃ l : ∀ i, CategoryTheory.Over.mk (show A.obj i ⟶ S from s.app i) ⟶ CategoryTheory.Over.mk p,
      (∀ i, (Qₛ _).map (t i) = (Qₛ _).map (l i)) ∧
      ∀ i, overLeg s (TelescopeSpec.step i) ≫ l (TelescopeSpec.next i) = l i := by
  have fibP := Endpoint.fib p
  obtain ⟨K,hK⟩ := PathObject.exists_very_good (CategoryTheory.Over.mk p)
  let L (i : Index) := {a : CategoryTheory.Over.mk (show A.obj i ⟶ S from s.app i) ⟶ CategoryTheory.Over.mk p // (Qₛ _).map (t i) = (Qₛ _).map a}
  have go (i : Index) (a : L i) : ∃ b : L (TelescopeSpec.next i),
      overLeg s (TelescopeSpec.step i) ≫ b.val = a.val := by
    let v := overLeg s (TelescopeSpec.step i)
    let j := TelescopeSpec.next i
    have := ha.obj i
    have := Endpoint.cof (S := S) (s.app i)
    have : Cofibration v := (cofibrations_over_iff _ _).mpr (ha.step i)
    have r := (RightHomotopyRel.iff_map_eq (Qₛ _) (CategoryTheory.Over.mk (show A.obj i ⟶ S from s.app i)) (CategoryTheory.Over.mk p)).mpr
      ((ht i).symm.trans a.property)
    let H := r.rightHomotopy K
    have sq : CommSq H.h v K.p₀ (t j) := ⟨H.h₀⟩
    refine ⟨⟨sq.lift ≫ K.p₁,?_⟩,?_⟩
    · have := (weakEquivalences _).Q_inverts K.ι ((weakEquivalence_iff _).mp K.weakEquivalence_ι)
      have e : (Qₛ _).map K.p₀ = (Qₛ _).map K.p₁ := by
        rw [← cancel_epi ((Qₛ _).map K.ι),← Functor.map_comp,← Functor.map_comp,K.ι_p₀,K.ι_p₁]
      exact (congrArg (Qₛ _).map sq.fac_right.symm).trans (by rw [Functor.map_comp,Functor.map_comp,e])
    · exact (Category.assoc _ _ _).symm.trans (by rw [sq.fac_left,H.h₁])
  let a : ∀ n : ℕ, L ⟨n⟩ := Nat.rec (motive := fun n => L ⟨n⟩)
    ⟨t ⟨0⟩,rfl⟩ (fun n x => (go ⟨n⟩ x).choose)
  exact ⟨fun i => (a i.down).val,fun i => (a i.down).property,
    fun i => (go i (a i.down)).choose_spec⟩

lemma lift_eq (hw : weakEquivalences Sp.{0} = orthWeak)
    {X R : Sp.{0}} [IsCofibrant X] {a : X ⟶ S} (u : R ⟶ S)
    (b : X ⟶ R) (e : b ≫ u = a) (f g : CategoryTheory.Over.mk a ⟶ CategoryTheory.Over.mk p)
    (h : (Qₛ _).map f = (Qₛ _).map g) :
    orthQ.map (pullback.lift b f.left (e.trans (CategoryTheory.Over.w f).symm)) =
    orthQ.map (pullback.lift b g.left (e.trans (CategoryTheory.Over.w g).symm)) := by
  have := Endpoint.cof a
  have := Endpoint.fib p
  obtain ⟨I,hI⟩ := Cylinder.exists_very_good (CategoryTheory.Over.mk a)
  let t := ((RightHomotopyRel.iff_map_eq (Qₛ _) _ _).mpr h).leftHomotopy I
  have wπ : orthWeak I.π.left := by
    rw [← hw,← weakEquivalence_iff]
    infer_instance
  have := orthWeak.Q_inverts _ wπ
  have e₀ : I.i₀.left ≫ I.π.left = 𝟙 X :=
    congrArg (fun m : CategoryTheory.Over.mk a ⟶ CategoryTheory.Over.mk a => m.left) I.i₀_π
  have e₁ : I.i₁.left ≫ I.π.left = 𝟙 X :=
    congrArg (fun m : CategoryTheory.Over.mk a ⟶ CategoryTheory.Over.mk a => m.left) I.i₁_π
  have r : orthQ.map I.i₀.left = orthQ.map I.i₁.left := by
    rw [← cancel_mono (orthQ.map I.π.left),← Functor.map_comp,← Functor.map_comp,e₀,e₁]
  let z := pullback.lift (I.π.left ≫ b) t.h.left
    (show (I.π.left ≫ b) ≫ u = t.h.left ≫ p by
      rw [Category.assoc,e]; exact (CategoryTheory.Over.w I.π).trans (CategoryTheory.Over.w t.h).symm)
  have k₀ : I.i₀.left ≫ t.h.left = f.left :=
    congrArg (fun m : CategoryTheory.Over.mk a ⟶ CategoryTheory.Over.mk p => m.left) t.h₀
  have k₁ : I.i₁.left ≫ t.h.left = g.left :=
    congrArg (fun m : CategoryTheory.Over.mk a ⟶ CategoryTheory.Over.mk p => m.left) t.h₁
  have eqLeft : I.i₀.left ≫ z = pullback.lift b f.left (e.trans (CategoryTheory.Over.w f).symm) := by
    apply pullback.hom_ext <;> simp [z,k₀] <;> rw [← Category.assoc,e₀,Category.id_comp]
  have r₁ : I.i₁.left ≫ z = pullback.lift b g.left (e.trans (CategoryTheory.Over.w g).symm) := by
    apply pullback.hom_ext <;> simp [z,k₁] <;> rw [← Category.assoc,e₁,Category.id_comp]
  rw [← eqLeft,← r₁,Functor.map_comp,Functor.map_comp,r]
end


section
variable [ModelCategory Sp.{0}] {V R : Sp.{0}} [IsFibrant V] {J : PathObject V} [J.IsGood]
  {A D : Reedy.Diagram} (f g : A ⟶ D) (c : D ⟶ (Functor.const Index).obj R) (u : R ⟶ V)

abbrev bounds : A ⟶ (Functor.const Index).obj (R ⨯ R) where
  app i := prod.lift (f.app i ≫ c.app i) (g.app i ≫ c.app i)
  naturality i j v := by
    change _ = _ ≫ 𝟙 _
    rw [Category.comp_id]
    have h : D.map v ≫ c.app j = c.app i := (c.naturality v).trans (Category.comp_id _)
    apply prod.hom_ext <;> simp only [Category.assoc,prod.lift_fst,prod.lift_snd] <;>
      rw [← Category.assoc, NatTrans.naturality, Category.assoc,h]

abbrev test := bounds f g c ≫ (Functor.const Index).map (prod.map u u)

abbrev traceAt (i : Index) (t : J.RightHomotopy (point (D.obj i) V) (c.app i ≫ u)) :
    CategoryTheory.Over.mk ((test f g c u).app i) ⟶ CategoryTheory.Over.mk (doublePath J).p :=
  CategoryTheory.Over.homMk (through (f.app i) (g.app i) t).h (by
    change _ ≫ Endpoint.ends J = _
    apply prod.hom_ext <;> simp [test,bounds,Endpoint.ends,across])

lemma trace_eq (i : Index) (t v : J.RightHomotopy (point (D.obj i) V) (c.app i ≫ u))
    (h : RightHomotopyRel (f.app i) (g.app i)) :
    (Qₛ _).map (traceAt f g c u i t) = (Qₛ _).map (traceAt f g c u i v) := by
  let a := prod.lift (f.app i ≫ c.app i ≫ u) (g.app i ≫ c.app i ≫ u)
  have e : (test f g c u).app i = a := by
    apply prod.hom_ext <;> simp [test,bounds,a]
  let d : CategoryTheory.Over.mk ((test f g c u).app i) ⟶ CategoryTheory.Over.mk a :=
    CategoryTheory.Over.homMk (𝟙 _) ((Category.id_comp a).trans e.symm)
  have r (w : J.RightHomotopy (point (D.obj i) V) (c.app i ≫ u)) :
      traceAt f g c u i w = d ≫ across (f.app i) (g.app i) w :=
    CategoryTheory.Over.OverMorphism.ext (Category.id_comp _).symm
  rw [r t,r v,Functor.map_comp,Functor.map_comp]
  exact congrArg ((Qₛ (V ⨯ V)).map d ≫ ·) (across_eq _ _ h t v)

abbrev space (u : R ⟶ V) (J : PathObject V) [J.IsGood] :=
  pullback (prod.map u u) (doublePath J).p

abbrev project (u : R ⟶ V) (J : PathObject V) [J.IsGood] :=
  pullback.fst (prod.map u u) (doublePath J).p

abbrev entry {X Y : Sp.{0}} (a b : X ⟶ Y) (q : Y ⟶ R)
    (t : J.RightHomotopy (point Y V) (q ≫ u)) : X ⟶ space u J :=
  pullback.lift (prod.lift (a ≫ q) (b ≫ q)) (through a b t).h
    (show prod.lift (a ≫ q) (b ≫ q) ≫ prod.map u u = (through a b t).h ≫ (doublePath J).p by
      change _ = _ ≫ Endpoint.ends J
      apply prod.hom_ext <;> simp [Endpoint.ends,across])

lemma entry_eq (hw : weakEquivalences Sp.{0} = orthWeak)
    {X Y : Sp.{0}} (a b : X ⟶ Y) (q : Y ⟶ R)
    (t : J.RightHomotopy (point Y V) (q ≫ u)) (h : RightHomotopyRel a b) :
    orthQ.map (entry u a b q t) = orthQ.map (entry u b b q t) := by
  obtain ⟨K,⟨H⟩⟩ := h
  have hw' : orthWeak K.ι := by rw [← hw,← weakEquivalence_iff]; infer_instance
  have := orthWeak.Q_inverts _ hw'
  have e : orthQ.map (entry u K.p₀ K.p₁ q t) = orthQ.map (entry u K.p₁ K.p₁ q t) := by
    rw [← cancel_epi (orthQ.map K.ι),← Functor.map_comp,← Functor.map_comp]
    apply congrArg orthQ.map
    apply pullback.hom_ext
    · apply prod.hom_ext <;> simp [entry]
    · apply pullback.hom_ext (f := J.p₀) (g := J.p₀) <;> simp [entry,across]
  have r (j : K.P ⟶ Y) :
      H.h ≫ entry u j K.p₁ q t = entry u (H.h ≫ j) (H.h ≫ K.p₁) q t := by
    apply pullback.hom_ext
    · apply prod.hom_ext <;> simp [entry]
    · apply pullback.hom_ext (f := J.p₀) (g := J.p₀) <;> simp [entry,across]
  have k := congrArg (orthQ.map H.h ≫ ·) e
  rw [← Functor.map_comp,← Functor.map_comp,r,r,H.h₀,H.h₁] at k
  exact k

/-- Assemble a diagram map to the pullback recording both legs and the path
between their composites with `u`. The evaluation formula retains the local
class of each record. -/
lemma pack (hw : weakEquivalences Sp.{0} = orthWeak) (ha : FreeSource A)
    (h : ∀ i, RightHomotopyRel (f.app i) (g.app i))
    (t : ∀ i, J.RightHomotopy (point (D.obj i) V) (c.app i ≫ u)) :
    ∃ l : A ⟶ (Functor.const Index).obj (space u J),
      l ≫ (Functor.const Index).map (project u J) = bounds f g c ∧
      ∀ i, orthQ.map (l.app i) =
        orthQ.map (entry u (f.app i) (g.app i) (c.app i) (t i)) := by
  let s := test f g c u
  let z := fun i => traceAt f g c u i (t i)
  have ht (i : Index) : (Qₛ _).map (z i) =
      (Qₛ _).map (overLeg s (TelescopeSpec.step i) ≫ z (TelescopeSpec.next i)) := by
    let a := TelescopeSpec.step i
    let j := TelescopeSpec.next i
    have hc : D.map a ≫ c.app j = c.app i := (c.naturality a).trans (Category.comp_id _)
    let v : J.RightHomotopy (point (D.obj i) V) (c.app i ≫ u) :=
      ⟨D.map a ≫ (t j).h,by rw [Category.assoc,(t j).h₀]; exact comp_point _ _,by
        rw [Category.assoc,(t j).h₁,← Category.assoc,hc]⟩
    refine (trace_eq f g c u i (t i) v (h i)).trans ?_
    apply congrArg (Qₛ _).map
    apply CategoryTheory.Over.OverMorphism.ext
    change (across (f.app i) (g.app i) v).left =
      A.map a ≫ (across (f.app j) (g.app j) (t j)).left
    apply pullback.hom_ext (f := J.p₀) (g := J.p₀) <;> simp only [across,CategoryTheory.Over.homMk_left,
      Category.assoc,pullback.lift_fst,pullback.lift_snd,v]
    · exact ((f.naturality_assoc a (t j).h)).symm
    · exact ((g.naturality_assoc a (t j).h)).symm
  obtain ⟨w,hw',hstep⟩ := glue ha s z ht
  let b := bounds f g c
  let l (i : Index) : A.obj i ⟶ space u J :=
    pullback.lift (b.app i) (w i).left
      (show b.app i ≫ prod.map u u = (w i).left ≫ (doublePath J).p from (CategoryTheory.Over.w (w i)).symm)
  have hn : ∀ {i j : Index} (a : i ⟶ j), A.map a ≫ l j = l i ≫
      ((Functor.const Index).obj (space u J)).map a := by
    obtain ⟨add,_⟩ := Triangles.additive.{0}
    apply Telescope.natural (F := A) (G := (Functor.const _).obj (space u J)) l
    intro i
    let a := TelescopeSpec.step i
    let j := TelescopeSpec.next i
    have h₁ : A.map a ≫ (w j).left = (w i).left :=
      congrArg (fun m : CategoryTheory.Over.mk (s.app i) ⟶ CategoryTheory.Over.mk (doublePath J).p => m.left) (hstep i)
    have h₂ : A.map a ≫ b.app j = b.app i := (b.naturality a).trans (Category.comp_id _)
    change A.map a ≫ l j = l i ≫ 𝟙 _
    rw [Category.comp_id]
    apply pullback.hom_ext <;> simp [l,h₁,h₂]
  refine ⟨⟨l,fun _ _ => hn⟩,?_,fun i => ?_⟩
  · apply NatTrans.ext
    funext i
    exact pullback.lift_fst _ _ _
  · have := ha.obj i
    exact lift_eq hw (prod.map u u) (b.app i) rfl (w i) (z i) (hw' i).symm


lemma strict_joint (hw : weakEquivalences Sp.{0} = orthWeak) (ha : FreeSource A)
    (h : ∀ i, RightHomotopyRel (f.app i) (g.app i))
    (t : ∀ i, J.RightHomotopy (point (D.obj i) V) (c.app i ≫ u)) :
    Joint (W.Q.map f ≫ W.Q.map c) (W.Q.map g ≫ W.Q.map c) (orthQ.map u) := by
  obtain ⟨l,hl,el⟩ := pack f g c u hw ha h t
  obtain ⟨m,hm,em⟩ := pack g g c u hw ha (fun _ => .refl _) t
  let K := doublePath J
  let p := project u J
  let q := pullback.snd (prod.map u u) K.p
  have e : p ≫ prod.map u u = q ≫ K.p := pullback.condition
  refine ⟨space u J,orthQ.map (p ≫ prod.fst),orthQ.map (p ≫ prod.snd),W.Q.map l,W.Q.map m,
    ?_,?_,?_,?_,?_⟩
  · have wi : orthWeak K.ι := by rw [← hw,← weakEquivalence_iff]; infer_instance
    have := orthWeak.Q_inverts _ wi
    have k : orthQ.map K.p₀ = orthQ.map K.p₁ := by
      rw [← cancel_epi (orthQ.map K.ι),← Functor.map_comp,← Functor.map_comp,K.ι_p₀,K.ι_p₁]
    have e₀ : (p ≫ prod.fst) ≫ u = q ≫ K.p₀ := by
      simpa using congrArg (· ≫ prod.fst) e
    have e₁ : (p ≫ prod.snd) ≫ u = q ≫ K.p₁ := by
      simpa using congrArg (· ≫ prod.snd) e
    rw [← Functor.map_comp,← Functor.map_comp,e₀,e₁,Functor.map_comp,Functor.map_comp,k]
  · rw [Cones.constant_map,Functor.map_comp (Functor.const Index),← W.Q.map_comp,
      ← W.Q.map_comp,← Category.assoc,show l ≫ (Functor.const Index).map p = bounds f g c from hl]
    apply congrArg W.Q.map
    apply NatTrans.ext
    funext i
    exact prod.lift_fst _ _
  · rw [Cones.constant_map,Functor.map_comp (Functor.const Index),← W.Q.map_comp,
      ← W.Q.map_comp,← Category.assoc,show l ≫ (Functor.const Index).map p = bounds f g c from hl]
    apply congrArg W.Q.map
    apply NatTrans.ext
    funext i
    exact prod.lift_snd _ _
  · rw [Cones.constant_map,Cones.constant_map,Functor.map_comp (Functor.const Index),
      Functor.map_comp (Functor.const Index),← W.Q.map_comp,← W.Q.map_comp,
      ← Category.assoc,← Category.assoc,show m ≫ (Functor.const Index).map p = bounds g g c from hm]
    apply congrArg W.Q.map
    apply NatTrans.ext
    funext i
    exact (prod.lift_fst _ _).trans (prod.lift_snd _ _).symm
  · intro i
    rw [evaluate_map,evaluate_map,el i,em i]
    exact entry_eq u hw _ _ _ _ (h i)

end
section
variable [ModelCategory Sp.{0}]
local instance : ModelCategory (Index ⥤ Sp.{0}) := modelStructure Sp.{0}

/-- Represent the two localized arrows by strict maps to a fibrant diagram
over the common target, then apply the simultaneous strict factorization. -/
theorem post_joint (hw : weakEquivalences Sp.{0} = orthWeak)
    {X Y : Reedy.Diagram} {R V : Sp.{0}} [IsFibrant R] [IsFibrant V]
    (hy : ∀ i, IsCofibrant (Y.obj i))
    (a b : W.Q.obj X ⟶ W.Q.obj Y)
    (h : ∀ i, (stretch ((Functor.const Index).obj i)).map a =
      (stretch ((Functor.const Index).obj i)).map b)
    (c : Y ⟶ (Functor.const Index).obj R) (u : R ⟶ V)
    (hc : ∀ i, orthQ.map (c.app i ≫ u) = orthQ.map (point (Y.obj i) V)) :
    Joint (a ≫ W.Q.map c) (b ≫ W.Q.map c) (orthQ.map u) := by
  let : W.Q.IsLocalization (weakEquivalences Reedy.Diagram) := by
    rw [weak_eq hw]; infer_instance
  let : orthQ.{0}.IsLocalization (weakEquivalences Sp.{0}) := by rw [hw]; infer_instance
  have eq := llp_eq_of_wfs (trivialCofibrations Sp.{0}) (fibrations Sp.{0})
  have : HasFactorization (fibrations Sp.{0}).llp (fibrations Sp.{0}) := by rw [eq]; infer_instance
  obtain ⟨D,j,p,r,_,hj,hp⟩ := SequentialModel.factor (fibrations Sp.{0}) c
  rw [eq] at hj
  have := fibrant_constant R
  have : Fibration p := (fibration_iff _).mpr hp
  have := isFibrant_of_fibration p
  obtain ⟨A,q,ha,wq⟩ := free_source X
  have := ha.cof
  have hq : W q := by rw [← weak_eq hw,← weakEquivalence_iff]; exact wq
  have := W.Q_inverts _ hq
  obtain ⟨f,hf⟩ := map_surjective_of_isLocalization W.Q A D (W.Q.map q ≫ a ≫ W.Q.map j)
  obtain ⟨g,hg⟩ := map_surjective_of_isLocalization W.Q A D (W.Q.map q ≫ b ≫ W.Q.map j)
  obtain ⟨J,hJ⟩ := PathObject.exists_very_good V
  have step (i : Index) : RightHomotopyRel (f.app i) (g.app i) := by
    have := ha.obj i
    have : Fibration (p.app i) := (fibration_iff _).mpr (hp i)
    have : IsFibrant (((Functor.const Index).obj R).obj i) := inferInstanceAs (IsFibrant R)
    have : IsFibrant (D.obj i) := isFibrant_of_fibration (p.app i)
    let l := (Functor.const Index).obj i
    have e : W.Q.map (Functor.whiskerLeft l f) = W.Q.map (Functor.whiskerLeft l g) := by
      rw [← stretch_map,← stretch_map,hf,hg,Functor.map_comp (stretch l) (W.Q.map q),
        Functor.map_comp (stretch l) a,Functor.map_comp (stretch l) (W.Q.map q),
        Functor.map_comp (stretch l) b,h i]
    have d := congrArg (evaluate i).map e
    rw [evaluate_map,evaluate_map] at d
    exact (RightHomotopyRel.iff_map_eq orthQ _ _).mpr d
  have null (i : Index) : RightHomotopyRel (point (D.obj i) V) (p.app i ≫ u) := by
    have := hy i
    have : Cofibration (j.app i) := (cofibration_iff _).mpr (hj i).1
    have := isCofibrant_of_cofibration (j.app i)
    have wj : orthWeak (j.app i) := by rw [← hw]; exact (hj i).2
    have := orthWeak.Q_inverts _ wj
    apply (RightHomotopyRel.iff_map_eq orthQ _ _).mpr
    apply (cancel_epi (orthQ.map (j.app i))).mp
    rw [← Functor.map_comp,← Functor.map_comp,comp_point,← hc i]
    rw [← Category.assoc,show j.app i ≫ p.app i = c.app i from NatTrans.congr_app r i]
  have co (i : Index) : IsCofibrant (D.obj i) := by
    have := hy i
    have : Cofibration (j.app i) := (cofibration_iff _).mpr (hj i).1
    exact isCofibrant_of_cofibration (j.app i)
  obtain ⟨E,x,y,l,m,e,h₁,h₂,h₃,h₄⟩ := strict_joint f g p u hw ha step
    (fun i => (null i).rightHomotopy J)
  refine ⟨E,x,y,inv (W.Q.map q) ≫ l,inv (W.Q.map q) ≫ m,e,?_,?_,?_,?_⟩
  · rw [Category.assoc,h₁,hf,Category.assoc,Category.assoc,IsIso.inv_hom_id_assoc,
      ← Functor.map_comp,r]
  · rw [Category.assoc,h₂,hg,Category.assoc,Category.assoc,IsIso.inv_hom_id_assoc,
      ← Functor.map_comp,r]
  · rw [Category.assoc,Category.assoc,h₃]
  · intro i
    rw [Functor.map_comp,Functor.map_comp,h₄]
end


variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) (P : Base B)
local notation "C₀" => construction F M w
local notation "Y₀" => cylinderBase (F := F) P P P

/-- Factor the two ordered Thom comparisons along the common cylinder after
a map that vanishes on its bounded stages. -/
theorem finish_joint [Preadditive H] (k : Fast F (C₀).exhaustion) (Z : H)
    (h : M.T Y₀ ⟶ Z) (hz : ∀ i, M.arrow (inc (C₀).exhaustion Y₀ i) ≫ h = 0) :
    Joint (Bounded.left C₀ P P P k ≫ Bounded.finish C₀ k Y₀)
      (Bounded.right C₀ P P P k ≫ Bounded.finish C₀ k Y₀) ((C₀).day.e.functor.map h) := by
  let C := C₀
  let Y := Y₀
  let L := single C Y
  let A := resolved M C.day Y
  let z := C.day.e.functor.map h
  letI := C.day.mc
  letI : IsCofibrant A.C := A.cof
  letI : orthQ.{0}.IsLocalization (weakEquivalences Sp.{0}) := by rw [C.day.hw]; infer_instance
  let R := FibrantObject.HoCat.resolutionObj A.C
  let a : A.C ⟶ R := FibrantObject.HoCat.iResolutionObj A.C
  have ha : orthWeak a := by rw [← C.day.hw, ← weakEquivalence_iff]; infer_instance
  have := orthWeak.Q_inverts _ ha
  let v : Tobj M C.day Y ≅ orthQ.obj R := A.iso.symm ≪≫ asIso (orthQ.map a)
  obtain ⟨V,hV,⟨vZ⟩⟩ := fibrant_iso C.day (C.day.e.functor.obj Z)
  letI : IsFibrant V := hV
  obtain ⟨u,hu⟩ := map_surjective_of_isLocalization orthQ R V (v.inv ≫ z ≫ vZ.hom)
  have av : orthQ.map a ≫ v.inv = A.iso.hom := by
    change orthQ.map a ≫ inv (orthQ.map a) ≫ A.iso.hom = _
    rw [IsIso.hom_inv_id_assoc]
  obtain ⟨j,e,he⟩ := delayed_intervals F M w P P P k id
  let d := W.Q.map (shift (j := twice C k) (l := j) e L.diagram)
  let c : j ⋙ L.diagram ⟶ (Functor.const Index).obj R :=
    Functor.whiskerLeft j L.cone.ι ≫ (Functor.const Index).map a
  have hc (i : Index) : orthQ.map (c.app i ≫ u) =
      orthQ.map (point (L.diagram.obj (j.obj i)) V) := by
    change orthQ.map ((L.cone.ι.app (j.obj i) ≫ a) ≫ u) = _
    rw [Functor.map_comp, Functor.map_comp, hu, Category.assoc,
      ← Category.assoc (orthQ.map a), av]
    change orthQ.map (derived.map (M.map (inc C.exhaustion Y (j.obj i)))) ≫
      (resolved M C.day Y).iso.hom ≫ C.day.e.functor.map h ≫ vZ.hom = _
    rw [← Category.assoc, resolvedNatural, Category.assoc,
      ← Category.assoc _ (C.day.e.functor.map h), ← C.day.e.functor.map_comp, hz]
    exact point_of_zero C.day _ _
  obtain ⟨E,p,q,l,m,hpq,hlp,hlq,hm,hev⟩ := post_joint C.day.hw
    (Y := j ⋙ L.diagram) (fun i => singleGood C Y (j.obj i))
    (Bounded.left C P P P k ≫ d) (Bounded.right C P P P k ≫ d)
    (fun i => he i _ (fun _ => le_rfl) (fun _ => le_rfl)) c u hc
  have hfinish : d ≫ W.Q.map c ≫ constant.map v.inv = Bounded.finish C k Y := by
    unfold c
    rw [W.Q.map_comp, ← Cones.constant_map, Category.assoc, ← constant.map_comp,
      av, ← Category.assoc, ← W.Q.map_comp, shift_cone, Bounded.finish]
  refine ⟨E,p ≫ v.inv,q ≫ v.inv,l,m,?_,?_,?_,?_,hev⟩
  · apply (cancel_mono vZ.hom).mp
    rw [hu] at hpq
    simpa only [Category.assoc] using hpq
  · change _ = Bounded.left C P P P k ≫ Bounded.finish C k Y
    rw [constant.map_comp, ← Category.assoc, hlp]
    simp only [Category.assoc, hfinish]
  · change _ = Bounded.right C P P P k ≫ Bounded.finish C k Y
    rw [constant.map_comp, ← Category.assoc, hlq]
    simp only [Category.assoc, hfinish]
  · rw [constant.map_comp, constant.map_comp, ← Category.assoc, ← Category.assoc, hm]

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.JointRecord
