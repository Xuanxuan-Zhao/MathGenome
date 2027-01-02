import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomPlaneSection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedThomPlaneQuotient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedCapLayers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_9

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open JointTopology.Bundles
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.OrientedThomPlaneSection
open Cohomology ThomLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

def HasSection {V : Type*} [Category* V] {A B : V} (f : A ⟶ B) : Prop :=
  ∃ s : B ⟶ A, s ≫ f = 𝟙 _

lemma transport {V : Type*} [Category* V] {A B X Y : V} {f : A ⟶ B} {g : X ⟶ Y}
    (i : A ≅ X) (j : B ≅ Y) (h : f ≫ j.hom = i.hom ≫ g) (hf : HasSection f) :
    HasSection g := by
  obtain ⟨s,hs⟩ := hf
  exact ⟨j.inv ≫ s ≫ i.hom,by rw [Category.assoc,Category.assoc,← h,← Category.assoc s,hs,
    Category.id_comp,j.inv_hom_id]⟩

lemma mapped {V W : Type*} [Category* V] [Category* W] (F : V ⥤ W)
    {A B : V} {f : A ⟶ B} (hf : HasSection f) : HasSection (F.map f) := by
  obtain ⟨s,hs⟩ := hf
  exact ⟨F.map s,by rw [← F.map_comp,hs,F.map_id]⟩

section Stable
open ExactSpec Exactness TriangleSpec CategoryTheory.Limits JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs

lemma coneSplit {A X Y : CW.{0}} (i : BasedMap A.val X.val) (r : BasedMap X.val A.val)
    (hr : r.comp i = .id _) (M : ConeModel i Y) :
    HasSection (induced (X := X) (Y := Y) (M.fromCone.comp (coneInclusion i))) := by
  obtain ⟨p,_⟩ := Triangles.additive.{0}
  let := p
  have eq : fm i ≫ fm r = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    apply Triangles.free_ext
    exact fun x => congrArg (fun a : BasedMap A.val A.val => a x) hr
  let s := Incidence.suspObj A
  obtain ⟨_,h,k⟩ := coneOut i M s
  let d := induced (X := Y) (Y := Susp A s) ((collapse i).comp M.toCone) ≫ L.map (si A s).hom
  have hd : d ≫ L.map (convenientSuspendedMap (fm i)) = 0 :=
    (k _ _).mpr ⟨𝟙 _,Category.comp_id _⟩
  have he : L.map (convenientSuspendedMap (fm i)) ≫
      L.map (convenientSuspendedMap (fm r)) = 𝟙 _ := by
    change (suspensionFunctor ⋙ L).map (fm i) ≫ (suspensionFunctor ⋙ L).map (fm r) = _
    rw [← Functor.map_comp,eq]
    exact (suspensionFunctor ⋙ L).map_id _
  have hz : d = 0 := by
    rw [← Category.comp_id d,← he,← Category.assoc,hd,zero_comp]
  exact (bothWays h _ (𝟙 _)).mp ((Category.id_comp d).trans hz)
end Stable
section FreeShift
open ThomSpectra OrientedBasisSpec OrthogonalSpec OrientedThomContinuitySpec Cohomology
open OrientedCapLayers.Words (susp vec len eval pair tensor_iso smash_unit)
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  (T : Charts B G W)

lemma freeAtLevel (B : Presentation) (K : CW.{0}) (n : ℕ) : Nonempty (Free n K.val) := by
  obtain ⟨w,c,z,hz⟩ := K.property.2.some
  let F : U := ⟨⟨fun _ => K.val,fun _ => ⟨ContinuousMap.const _ K.val.point,rfl⟩⟩,
    fun _ => K.property.1⟩
  have hv : HasVertex K.val := by
    refine ⟨w,c,?_⟩
    ext a
    constructor
    · rintro ⟨y,rfl⟩
      rw [Subsingleton.elim y z]
      exact hz
    · rintro rfl
      exact ⟨z,hz⟩
  obtain ⟨g⟩ := generatorExists (E := F) (n := n) hv B.cof
  exact ⟨⟨g.F,(g.compare.hom.level n).comp g.gen,g.orthFree⟩⟩

lemma len_eq (i a : ℕ) : len i a = a + 2*i := by
  induction i generalizing a with
  | zero => simp [len]
  | succ i ih => rw [len,ih]; omega

lemma shiftedFree (K : CW.{0}) (i a : ℕ) (P : Free a K.val) (R : Free (len i a) K.val) :
    ∃ e : (susp T.N.F i).obj P.F ≅ R.F, ∀ z, eval e.hom (len i a)
      (vec B (OrientedCapLayers.Words.mark T) i P.F a (P.gen z)) = R.gen z := by
  induction i generalizing a with
  | zero =>
    change Free a K.val at R
    obtain ⟨f,hf⟩ := (P.universal R.F.obj R.gen).exists
    obtain ⟨g,hg⟩ := (R.universal P.F.obj P.gen).exists
    have fg : f ≫ g = 𝟙 _ := by
      apply (P.universal _ P.gen).unique _ (fun _ => rfl)
      exact fun z => (congrArg ((show Map _ _ from g).level a) (hf z)).trans (hg z)
    have gf : g ≫ f = 𝟙 _ := by
      apply (R.universal _ R.gen).unique _ (fun _ => rfl)
      exact fun z => (congrArg ((show Map _ _ from f).level a) (hg z)).trans (hf z)
    exact ⟨⟨ObjectProperty.homMk f,ObjectProperty.homMk g,
      by apply ObjectProperty.hom_ext; exact fg,by apply ObjectProperty.hom_ext; exact gf⟩,hf⟩
  | succ i ih =>
    obtain ⟨L⟩ := freeAtLevel B K (a+2)
    obtain ⟨h,h0,he⟩ := smash_unit K.val K.property.1
    obtain ⟨v,hv⟩ := tensor_iso B K.property.1 Incidence.pointObj.1 P T.N L h h0
    obtain ⟨w,hw⟩ := ih (a+2) L R
    refine ⟨(susp T.N.F i).mapIso v ≪≫ w,fun z => ?_⟩
    have eq : eval v.hom (a+2) (pair B P.F T.N.F a 2 (P.gen z)
        (OrientedCapLayers.Words.mark T)) = L.gen z :=
      (hv z (.inl .unit)).trans (congrArg L.gen (he z))
    change eval w.hom _ (eval ((susp T.N.F i).map v.hom) _
      (vec B (OrientedCapLayers.Words.mark T) i (P.F ⊗ T.N.F) (a+2)
        (pair B P.F T.N.F a 2 (P.gen z) (OrientedCapLayers.Words.mark T)))) = _
    rw [OrientedCapLayers.Words.vec_natural,eq,hw]
    rfl

open OrientedCapLayers.Words (Co attach attach_nat mark mark_spans vec_spans free_spans spans_ext
  vec_natural)

include T in
lemma suspended {A Z : Co} (f : A ⟶ Z) (h : HasSection (D.map f)) (j : ℕ) :
    HasSection (D.map ((susp T.N.F j).map f)) := by
  induction j generalizing A Z with
  | zero => exact h
  | succ j ih =>
    apply ih (f ▷ T.N.F)
    exact transport (attach T A) (attach T Z) (attach_nat T f)
      (mapped (tensorRight (G.S (-2))) h)

include T in
lemma realize {X Y : CW.{0}} (q : BasedMap X.val Y.val)
    (h : HasSection (ExactSpec.induced q)) (j n : ℕ) (hn : n = len j 0)
    (P : Free n X.val) (R : Free n Y.val) (b : P.F ⟶ R.F)
    (hb : ∀ z, eval b n (P.gen z) = R.gen (q z)) : HasSection (D.map b) := by
  subst n
  obtain ⟨A⟩ := freeAtLevel B X 0
  obtain ⟨Z⟩ := freeAtLevel B Y 0
  obtain ⟨f,hf⟩ := (A.universal Z.F.obj (Z.gen.comp q)).exists
  let g : A.F ⟶ Z.F := ObjectProperty.homMk f
  have hg (x) : eval g 0 (A.gen x) = Z.gen (q x) := hf x
  have hs : HasSection (D.map g) :=
    transport (OrientedCapLayers.freeComparison B X A) (OrientedCapLayers.freeComparison B Y Z)
      (OrientedCapLayers.freeComparison_nat B A Z q f hg) (mapped B.res.inverse h)
  obtain ⟨u,hu⟩ := shiftedFree T X j 0 A P
  obtain ⟨v,hv⟩ := shiftedFree T Y j 0 Z R
  have eq : (susp T.N.F j).map g ≫ v.hom = u.hom ≫ b := by
    apply spans_ext (vec_spans B (mark T) mark_spans j (free_spans X.property.1 A))
    intro x
    rw [OrientedCapLayers.Words.comp,OrientedCapLayers.Words.comp,vec_natural,hg,hv,hu,hb]
  apply transport (D.mapIso u) (D.mapIso v) _ (suspended T g hs j)
  exact (D.map_comp _ _).symm.trans ((congrArg D.map eq).trans (D.map_comp _ _))
end FreeShift

open ComplexProjectiveSpec OrientedCapLayers.QuotientCell
abbrev plus (X : Type) [TopologicalSpace X] := Spaces.plus (TopCat.of X)
abbrev prod (X : Type) [TopologicalSpace X] := plus (LineSpaces.CP × X)
variable {X : Type} [TopologicalSpace X]

def vertex (v : LineSpaces.CP) : BasedMap (plus X) (prod X) :=
  TheoriesSpec.plusMap (A := TopCat.of X) (X := TopCat.of (LineSpaces.CP × X))
    ⟨fun x => (v,x),continuous_const.prodMk continuous_id⟩
section

open ThomSpectra
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H] [D.Braided]
lemma extend [LocallyCompactSpace X] (v : LineSpaces.CP)
    (hv : {v} = Set.range (Projective.inclusion (K := ℂ) (Nat.le_succ 0))) :
    let i := vertex (X := X) v
    ∃ F : C(I × prod X,mappingCone i), (∀ y, F (0,y) = coneInclusion i y) ∧
      ∀ t a, F (t,i a) = coneCylinder i (t,a) := by
  intro i
  let d := (stage_emb 1).toHomeomorph
  let Z := mappingCone i
  let f : C(Set.range (stage 1),C(X,Z)) := ContinuousMap.curry
    ⟨fun p => coneInclusion i (.inl (d.symm p.1,p.2)),
      (coneInclusion i).hom.continuous.comp (continuous_inl.comp
        ((d.symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  let g : C(I × Set.range (stage 0),C(X,Z)) := ContinuousMap.curry
    ⟨fun p => coneCylinder i (p.1.1,.inl p.2),
      (coneCylinder i).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_inl.comp continuous_snd))⟩
  have hv' (a : Projective.Lines ℂ 0) : ComplexProjective.inc (Nat.le_succ 0) a = v := by
    exact (show ComplexProjective.inc (Nat.le_succ 0) a ∈ ({v} : Set LineSpaces.CP) from
      hv.symm ▸ (show ComplexProjective.inc (Nat.le_succ 0) a ∈
        Set.range (Projective.inclusion (K := ℂ) (Nat.le_succ 0)) from ⟨a,rfl⟩))
  obtain ⟨L,h0,ht⟩ := extension 0 C(X,Z) f g (by
    rintro ⟨_,a,rfl⟩
    ext x
    change coneCylinder i (0,.inl x) =
      coneInclusion i (.inl (d.symm (d (ComplexProjective.inc (Nat.le_succ 0) a)),x))
    rw [coneCylinder_zero,d.symm_apply_apply,hv' a]
    rfl)
  let h : C(I × (LineSpaces.CP × X),Z) :=
    ⟨fun p => L (p.1,d p.2.1) p.2.2,
      (L.continuous.comp (continuous_fst.prodMk (d.continuous.comp
        (continuous_fst.comp continuous_snd)))).eval (continuous_snd.comp continuous_snd)⟩
  let F : C(I × prod X,Z) :=
    ⟨Sum.elim h (fun _ : I × (PUnit : Type) => Z.point) ∘ Homeomorph.prodSumDistrib,
      (h.continuous.sumElim continuous_const).comp Homeomorph.prodSumDistrib.continuous⟩
  refine ⟨F,?_,?_⟩
  · rintro (⟨p,x⟩|⟨⟩)
    · refine (DFunLike.congr_fun (h0 (d p)) x).trans ?_
      change coneInclusion i (.inl (d.symm (d p),x)) = _
      rw [d.symm_apply_apply]
    · exact (coneInclusion i).point_eq.symm
  · intro t
    rintro (x|⟨⟩)
    · obtain ⟨a,ha⟩ := (show v ∈ Set.range (Projective.inclusion (K := ℂ) (Nat.le_succ 0))
        by rw [← hv]; exact rfl)
      change L (t,d v) x = _
      rw [← ha]
      exact DFunLike.congr_fun (ht t ⟨_,a,rfl⟩) x
    · exact (coneCylinder_point i t).symm

end
open ThomHomologySpec P202.Cellular
abbrev target (X : Type) [TopologicalSpace X] := suspension (suspension (plus X))
variable {e : LineSpaces.CP ≃ₜ Sphere} (q : C(LineSpaces.CP × plus X,target X))

def projection : BasedMap (prod X) (target X) :=
  ⟨⟨Sum.elim (fun z => q (z.1,.inl z.2)) (fun _ => (target X).point),
    (q.continuous.comp (continuous_fst.prodMk
      (continuous_inl.comp continuous_snd))).sumElim continuous_const⟩,rfl⟩

lemma quot [CompactSpace X] (hy : IsObject (target X)) (hq : quotientChart e (plus X) q) :
    Topology.IsQuotientMap (projection q) := by
  have : CompactSpace LineSpaces.CP := Projective.lines_compact
  have : CompactSpace (prod X) := inferInstanceAs
    (CompactSpace ((LineSpaces.CP × X) ⊕ (PUnit : Type)))
  have : T2Space (target X) := by
    let := hy.2.some.val
    exact CWStructure.hausdorff
  apply (projection q).hom.continuous.isClosedMap.isQuotientMap (projection q).hom.continuous
  intro y
  obtain ⟨⟨p,x|⟨⟩⟩,rfl⟩ := (OrientedThomPlaneQuotient.fibers e _ q hq).1 y
  · exact ⟨.inl (p,x),rfl⟩
  · exact ⟨.inr .unit,(hq.2.1 p).symm⟩

lemma kernel (hq : quotientChart e (plus X) q) (x y : prod X)
    (h : projection q x = projection q y) :
    x = y ∨ x ∈ Set.range (vertex (X := X) (e.symm ∞)) ∧
      y ∈ Set.range (vertex (X := X) (e.symm ∞)) := by
  obtain ⟨_,hz,hi⟩ := OrientedThomPlaneQuotient.fibers e _ q hq
  have ker (z : prod X) (he : projection q z = (target X).point) :
      z ∈ Set.range (vertex (X := X) (e.symm ∞)) := by
    rcases z with ⟨p,a⟩|⟨⟩
    · have hp := ((hz p (.inl a)).mp he).resolve_right (by intro h; cases h)
      subst p
      exact ⟨.inl a,rfl⟩
    · exact ⟨.inr .unit,rfl⟩
  by_cases hx : projection q x = (target X).point
  · exact Or.inr ⟨ker x hx,ker y (h.symm.trans hx)⟩
  have hy : projection q y ≠ (target X).point := fun he => hx (h.trans he)
  left
  rcases x with ⟨p,a⟩|⟨⟩
  · rcases y with ⟨r,b⟩|⟨⟩
    · have he : ((p,Sum.inl a) : LineSpaces.CP × plus X) = (r,.inl b) :=
        hi ⟨fun hp => hx ((hz _ _).mpr (.inl hp)),by intro h; cases h⟩
          ⟨fun hr => hy ((hz _ _).mpr (.inl hr)),by intro h; cases h⟩ h
      cases he
      rfl
    · exact (hy rfl).elim
  · exact (hx rfl).elim

lemma compact (X : IncidenceSpec.FinCW.{0}) : CompactSpace X.X := by
  have := X.fin
  obtain ⟨m,hm⟩ := Incidence.bounded X
  exact ⟨hm ▸ P202.Topology.PartialSkeletonAttachment.skeleton_compact (X := X.X) m⟩

theorem splitting : OrientedThomPlaneSectionSpec.splitting := by
  intro _ _ _ _ _ _ _ B G W T _ _ t e g hg X K J hk hj hy q hq j P R b hb
  let := compact X
  have hv := OrientedThomPlaneQuotient.predecessor W.A W.R W.coord t e g hg
  let i := vertex (X := X.X) (e.symm ∞)
  let r : BasedMap J K := TheoriesSpec.plusMap (A := TopCat.of (LineSpaces.CP × X.X))
    (X := TopCat.of X.X) ⟨Prod.snd,continuous_snd⟩
  have hr : r.comp i = .id _ := by
    apply BasedMap.ext
    rintro (_|_) <;> rfl
  obtain ⟨F,h0,ht⟩ := extend (X := X.X) _ hv
  obtain ⟨M,hm,_⟩ := Incidence.quotientCone (A := ⟨K,hk⟩) (X := ⟨J,hj⟩) (Y := ⟨_,hy⟩)
    i (projection q) (quot q hy hq) (kernel q hq)
    (by rintro (x|⟨⟩); exact hq.1 (.inl x); rfl) F h0 ht
  apply realize T (X := ⟨J,hj⟩) (Y := ⟨_,hy⟩) (M.fromCone.comp (coneInclusion i))
    (coneSplit (A := ⟨K,hk⟩) (X := ⟨J,hj⟩) (Y := ⟨_,hy⟩) i r hr M) j (2*j) (by rw [len_eq,zero_add]) P R b
  intro z
  rw [show M.fromCone.comp (coneInclusion i) = projection q from BasedMap.ext hm]
  rcases z with ⟨p,x⟩|⟨⟩
  · exact hb p x
  · exact ((OrientedCapLayers.Words.eval b _).comp P.gen).point_eq.trans
      (R.gen.comp (projection q)).point_eq.symm

end IndexGeometry.TOP05.OrientedThomPlaneSection
