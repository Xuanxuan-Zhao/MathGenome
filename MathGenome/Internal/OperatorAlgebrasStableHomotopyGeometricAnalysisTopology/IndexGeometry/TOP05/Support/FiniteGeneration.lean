import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEMMap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HChangeStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCircle
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakStage
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.TensorProduct.Finite
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FiniteGeneration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Compactness

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.RelativeExcision.Specs
universe u
namespace IndexGeometry.TOP05.FiniteGeneration
open FiniteGenerationSpec IndexGeometry.TOP05.Sequential TriangleSpec

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

lemma finiteImage {A B : AddCommGrpCat.{u}} (f : A ⟶ B)
    (h : Function.Surjective f) (ha : Module.Finite ℤ A) : Module.Finite ℤ B :=
  Module.Finite.of_surjective f.hom.toIntLinearMap h

lemma finiteIso {A B : AddCommGrpCat.{u}} (e : A ≅ B)
    (ha : Module.Finite ℤ A) : Module.Finite ℤ B :=
  finiteImage e.hom e.addCommGroupIsoToAddEquiv.surjective ha

lemma finiteExtension {A B C : AddCommGrpCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : Function.Exact f g) (ha : Module.Finite ℤ A) (hc : Module.Finite ℤ C) :
    Module.Finite ℤ B := by
  let l := g.hom.toIntLinearMap
  apply Module.Finite.of_exact (f := f.hom.toIntLinearMap) (g := l.rangeRestrict)
    _ (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  intro b
  exact (Submodule.mk_eq_zero _ _).trans (h b)

/-- Surjectivity suffices here. Every class lifts to a stage after N, then back to N. -/
lemma finiteLimit (D : ℕ ⥤ AddCommGrpCat.{u}) {c : Cocone D} (hc : IsColimit c)
    (N : ℕ) (hn : Module.Finite ℤ (D.obj N))
    (hs : ∀ n ≥ N, Function.Surjective (D.map (homOfLE (Nat.le_succ n)))) :
    Module.Finite ℤ c.pt := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u} _
  apply finiteImage (c.ι.app N) _ hn
  intro x
  obtain ⟨j,f,y,hy⟩ := Concrete.exists_hom_ι_eq_of_isColimit D hc x N
  have sur (k : ℕ) (a : N ⟶ k) : Function.Surjective (D.map a) := by
    have le := leOfHom a
    induction le with
    | refl =>
      rw [Subsingleton.elim a (𝟙 N), D.map_id]
      exact Function.surjective_id
    | @step n h ih =>
      rw [Subsingleton.elim a (homOfLE h ≫ homOfLE (Nat.le_succ n)), D.map_comp]
      exact (hs n h).comp (ih _)
  obtain ⟨z,rfl⟩ := sur j f y
  exact ⟨z,(ConcreteCategory.congr_hom (c.w f) z).symm.trans hy⟩

open private sphereStageCW sphereStageCW_space sphereStageCW_connectivity
  forwardShift_convenientShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

lemma sphereStep (j : ℤ) (n : ℕ) (hn : excessDegree j + 4 ≤ n) :
    Function.Surjective ((stablePiDiagram sphereSpectrum.{u} j).map
      (homOfLE (Nat.le_succ n))) := by
  unfold stablePiDiagram
  rw [Functor.ofSequence_map_homOfLE_succ]
  let X := sphereSpectrum.{u}.stage (tailStart j + n)
  let k := excessDegree j + n
  have eq : (fun a : HomotopyGroup.Pi (k+2) X X.point =>
      piMap (BasedMap.id (suspension X)) (k+1) (suspendPi X k a)) =
        suspendPositive X (k+1) := by
    funext a
    refine Quotient.inductionOn a fun g => ?_
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  change Function.Surjective (fun a : HomotopyGroup.Pi (k+2) X X.point =>
    piMap (BasedMap.id (suspension X)) (k+1) (suspendPi X k a))
  rw [eq]
  unfold X
  rw [← sphereStageCW_space]
  exact ((JointGeometry.RelativeExcision.suspensionRange _ _
    (sphereStageCW_connectivity _ (by omega))).1 _ (by unfold k; omega)).2

lemma stableSphere (h : FiniteGenerationSpec.serre.{u}) (j : ℤ) :
    Module.Finite ℤ (stablePi sphereSpectrum.{u} j) := by
  let n := excessDegree j + 4
  apply finiteLimit (stablePiDiagram sphereSpectrum.{u} j) (colimit.isColimit _) n _
    (sphereStep j)
  have fg := GroupFG.iff_add_fg.mp (h (tailStart j + n) (excessDegree j + n + 1) (by unfold n; omega))
  exact Module.Finite.iff_addGroup_fg.mpr fg

lemma shiftGroups (S : ConvenientSpectrum.{u}) (q j : ℤ) :
    Nonempty (stableGroup (convenientShift q S) j ≅ stableGroup S (j-q)) := by
  have step (a b : ℤ) : Nonempty (stableGroup (convenientShift (a+1) S) b ≅
      stableGroup (convenientShift a S) (b-1)) := by
    rw [← forwardShift_convenientShift]
    exact stableGroupForwardShift _ _
  induction q using Int.induction_on generalizing j with
  | zero => rw [sub_zero]; exact ⟨Iso.refl _⟩
  | succ n ih =>
    rw [show j - (↑n + 1) = j - 1 - ↑n by omega]
    exact ⟨(step _ _).some ≪≫ (ih _).some⟩
  | pred n ih =>
    have e := step (-(n : ℤ) - 1) (j+1)
    rw [sub_add_cancel,add_sub_cancel_right] at e
    rw [show j - (-(n : ℤ) - 1) = j+1 - -(n : ℤ) by omega]
    exact ⟨e.some.symm ≪≫ (ih _).some⟩

lemma shifted {d : ℤ} {A : stableCategory.{u}} (h : ShiftedSphere d A) (j : ℤ) :
    Nonempty ((groups j).obj A ≅ stablePi sphereSpectrum (j-d)) := by
  obtain ⟨S,hs,⟨i⟩⟩ := h
  have r : stableGroup S (j-d) = stablePi sphereSpectrum (j-d) := by
    change stablePi S.obj _ = _
    rw [hs]
  exact ⟨(groups j).mapIso i ≪≫ (Triangles.πfac j).app _ ≪≫
    (shiftGroups S d j).some ≪≫ eqToIso r⟩

lemma suspended (X : ConvenientSpectrum.{u}) (j : ℤ) :
    Nonempty ((groups j).obj (L.obj (convenientSuspension X)) ≅
      (groups (j-1)).obj (L.obj X)) := by
  obtain ⟨e,⟨a⟩,⟨b⟩⟩ := Triangles.suspensionEquivalence.{u}
  exact ⟨(groups j).mapIso (a.app X ≪≫ (b.app X).symm) ≪≫
    (Triangles.πfac j).app (forwardLevelShift X) ≪≫ (stableGroupForwardShift X j).some ≪≫
    ((Triangles.πfac (j-1)).app X).symm⟩

lemma zeroGroups {A : stableCategory.{u}} (h : IsZero A) (j : ℤ) :
    Subsingleton ((groups j).obj A) := by
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} j
  let : Subsingleton (L.obj (convenientShift j Triangles.sphereSeq.{u}) ⟶ A) := ⟨h.eq_of_tgt⟩
  exact (hx A).2.subsingleton

lemma pairGroups {A B C : stableCategory.{u}} {i : A ⟶ B} {d : B ⟶ C}
    [Preadditive stableCategory.{u}] (hpair : pair i d) (j : ℤ) :
    Function.Exact ((groups j).map i) ((groups j).map d) := by
  let T := L.obj (convenientShift j Triangles.sphereSeq.{u})
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} j
  have ex := (hpair T).2
  have z (B : stableCategory.{u}) : (groups j).map (0 : T ⟶ B) x = 0 := by
    obtain ⟨a,ha⟩ := (hx B).2 0
    change (groups j).map a x = 0 at ha
    rw [← show a ≫ 0 = (0 : T ⟶ B) from comp_zero, Functor.map_comp,
      ConcreteCategory.comp_apply,ha,map_zero]
  intro y
  obtain ⟨a,ha⟩ := (hx _).2 y
  change (groups j).map a x = y at ha
  subst y
  change (groups j).map d ((groups j).map a x) = 0 ↔
    ∃ b, (groups j).map i b = (groups j).map a x
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← z _]
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (ex a).mp ((hx _).1 h)
    change b ≫ i = a at hb
    exact ⟨(groups j).map b x, by
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp,hb]⟩
  · rintro ⟨b,hb⟩
    obtain ⟨c,hc⟩ := (hx _).2 b
    change (groups j).map c x = b at hc
    rw [← hc,← ConcreteCategory.comp_apply,← Functor.map_comp] at hb
    have eq : a ≫ d = 0 := (ex a).mpr ⟨c,(hx _).1 hb⟩
    rw [eq]

lemma exactGroups {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y) (j : ℤ) :
    Function.Exact ((groups j).map (L.map (convenientCofiberInclusion f)))
      ((groups j).map (L.map (convenientBoundary f))) := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  exact pairGroups (Triangles.exactness p f).2.1 j

lemma ofSummand {A B : stableCategory.{u}} (h : Summand B A) (ha : FG A) : FG B := by
  obtain ⟨i,r,e⟩ := h
  intro j
  apply finiteImage ((groups j).map r) _ (ha j)
  intro x
  exact ⟨(groups j).map i x, by
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,e,(groups j).map_id]; rfl⟩

lemma ofIso {A B : stableCategory.{u}} (i : A ≅ B) (ha : FG A) : FG B :=
  fun j => finiteIso ((groups j).mapIso i) (ha j)

lemma ofZero {A : stableCategory.{u}} (h : IsZero A) : FG A := by
  intro j
  let := zeroGroups h j
  infer_instance

lemma ofCone {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y)
    (hx : FG (L.obj X)) (hy : FG (L.obj Y)) :
    FG (L.obj (convenientMappingCofiber f)) :=
  fun j => finiteExtension _ _ (exactGroups f j) (hy j)
    (finiteIso (suspended X j).some.symm (hx (j-1)))

section
variable (h : FiniteGenerationSpec.serre.{u})
include h

lemma ofShift {d : ℤ} {A : stableCategory.{u}} (hs : ShiftedSphere d A) : FG A :=
  fun j => finiteIso (shifted hs j).some.symm (stableSphere h (j-d))

lemma ofCell {A : stableCategory.{u}} (ha : CompactSpec.Cell A) : FG A := by
  induction ha with
  | zero hz => exact ofZero hz
  | sphere hs =>
    obtain ⟨S,d,e,i⟩ := hs
    exact ofShift h (d := d) ⟨S,e,i⟩
  | iso _ i ih => exact ofIso i ih
  | attach f hs _ ih =>
    obtain ⟨S,d,e,i⟩ := hs
    exact ofCone f (ofShift h (d := d) ⟨S,e,i⟩) ih

theorem finiteOfSerre : FiniteGenerationSpec.finite.{u} :=
  fun _ _ ha hb => ofSummand hb (ofCell h ha)

lemma ofLayer {d : ℤ} {A B : stableCategory.{u}} {f : A ⟶ B}
    (hl : Layer d f) (ha : FG A) : FG B := by
  induction hl with
  | iso i => exact ofIso i ha
  | cell f hs => exact ofCone f (ofShift h hs) ha
  | comp _ _ ih ik => exact ik (ih ha)
end

/-- Above the test degree the boundary has zero target by sphere connectivity. -/
lemma layerSurj {d : ℤ} {A B : stableCategory.{u}} {f : A ⟶ B}
    (hl : Layer d f) (j : ℤ) (hj : j < d) : Function.Surjective ((groups j).map f) := by
  induction hl with
  | iso i => exact ((groups j).mapIso i).addCommGroupIsoToAddEquiv.surjective
  | comp _ _ ih ik =>
    rw [Functor.map_comp]
    exact ik.comp ih
  | @cell X Y a hs =>
    let e := (suspended X j).some ≪≫ (shifted hs (j-1)).some
    let := sphereDegree.{u}.1 (j-1-(d-1)) (by omega)
    let := e.addCommGroupIsoToAddEquiv.injective.subsingleton
    exact fun y => (exactGroups a j y).mp (Subsingleton.elim _ _)

theorem finiteTypeOfSerre (h : FiniteGenerationSpec.serre.{u}) :
    FiniteGenerationSpec.finiteType.{u} := by
  rintro b A B ⟨D,c,rfl,hz,hl,hc⟩ hr
  apply ofSummand hr
  have stages (n : ℕ) : FG (D.obj n) := by
    induction n with
    | zero => exact ofZero hz
    | succ n ih => exact ofLayer h (hl n) ih
  intro j
  let N := (j-b+1).toNat
  exact finiteLimit (D ⋙ groups j) (hc j).some N (stages N j)
    (fun n hn => layerSurj (hl n) j (by unfold N at hn; omega))

open JointTopology.Homotopy.HLocalData.Spec
open scoped TensorProduct

abbrev den (p : Nat.Primes) := denominators {q | q ≠ p}
def LocalFG (p : Nat.Primes) (A : AddCommGrpCat.{u}) :=
  ∃ _ : Module (atPrime p) A, Module.Finite (atPrime p) A

variable {p : Nat.Primes} {A B C D E : AddCommGrpCat.{u}}

lemma unitAction (h : LocalFG p A) (s : den p) :
    Function.Bijective (fun x : A => s.val • x) := by
  obtain ⟨m,_⟩ := h

  have eq : (fun x : A => s.val • x) =
      fun x : A => algebraMap ℤ (atPrime p) s.val • x := by
    funext x
    rw [show algebraMap ℤ (atPrime p) s.val = (s.val : atPrime p) by simp]
    exact (Int.cast_smul_eq_zsmul (atPrime p) _ _).symm
  rw [eq]
  exact (IsLocalization.map_units (atPrime p) s).smul_bijective

lemma localStructure (h : ∀ s : den p, Function.Bijective (fun x : A => s.val • x)) :
    Nonempty (Module (atPrime p) A) := by
  let : IsLocalizedModule (den p) (LinearMap.id : A →ₗ[ℤ] A) := {
    map_units := fun s => (Module.End.isUnit_iff _).mpr (h s)
    surj := fun x => ⟨(x,1),one_smul _ _⟩
    exists_of_eq := fun e => ⟨1,congrArg (fun a : A => (1 : den p) • a) e⟩ }
  exact ⟨IsLocalizedModule.module (den p) (LinearMap.id : A →ₗ[ℤ] A)⟩

lemma localIso (e : A ≅ B) (h : LocalFG p A) : LocalFG p B := by
  obtain ⟨m,hf⟩ := h
  let a := e.symm.addCommGroupIsoToAddEquiv
  let := a.module (atPrime p)
  exact ⟨inferInstance,Module.Finite.of_surjective
    (a.linearEquiv (atPrime p)).symm.toLinearMap a.symm.surjective⟩

lemma canonLocalization (R : Type) [CommRing R] (s : Submonoid ℤ)
    (a : Algebra ℤ R) (h : @IsLocalization ℤ _ s R _ a) :
    @IsLocalization ℤ _ s R _ (Ring.toIntAlgebra R) := by
  have e : a = Ring.toIntAlgebra R := Subsingleton.elim _ _
  rw [e] at h
  exact h

def extend (R : Type) [CommRing R] (s : Submonoid ℤ) (hl : IsLocalization s R)
    [Module R A] [Module R B] (f : A ⟶ B) : A →ₗ[R] B :=
  f.hom.toIntLinearMap.extendScalarsOfIsLocalization s R

def extendAt (p : Nat.Primes) [Module (atPrime p) A] [Module (atPrime p) B]
    (f : A ⟶ B) : A →ₗ[atPrime p] B :=
  extend (atPrime p) (den p) (canonLocalization (atPrime p) (den p) (inferInstanceAs (Algebra ℤ (atPrime p))) (by infer_instance)) f

/-- Apply the five lemma to multiplication by each denominator before constructing
the local scalar action on the middle group. -/
lemma localExtension (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E)
    (hab : Function.Exact a b) (hbc : Function.Exact b c) (hcd : Function.Exact c d)
    (ha : LocalFG p A) (hb : LocalFG p B) (hd : LocalFG p D) (he : LocalFG p E) :
    LocalFG p C := by
  have units (s : den p) : Function.Bijective (fun x : C => s.val • x) := by
    let t (M : AddCommGrpCat.{u}) := s.val • AddMonoidHom.id (M : Type u)
    have comm {M N : AddCommGrpCat.{u}} (f : M ⟶ N) :
        f.hom.comp (t M) = (t N).comp f.hom :=
      AddMonoidHom.ext fun x => map_zsmul f.hom s.val x
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      a.hom b.hom c.hom d.hom a.hom b.hom c.hom d.hom (t A) (t B) (t C) (t D) (t E)
      (comm a) (comm b) (comm c) (comm d) hab hbc hcd hab hbc hcd
      (unitAction ha s).2 (unitAction hb s) (unitAction hd s) (unitAction he s).1
  obtain ⟨m⟩ := localStructure units
  obtain ⟨mb,fb⟩ := hb
  obtain ⟨md,fd⟩ := hd
  let f := extendAt p b
  let g := extendAt p c
  refine ⟨m, Module.Finite.of_exact (f := f) (g := g.rangeRestrict) ?_ ?_⟩
  · exact fun x => (Submodule.mk_eq_zero _ _).trans (hbc x)
  · rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩

lemma tensorFG (R : Type) [CommRing R] (h : Module.Finite ℤ A)
    (e : (R ⊗[ℤ] A) ≃+ B) : ∃ _ : Module R B, Module.Finite R B := by
  let := e.symm.module R
  exact ⟨inferInstance, Module.Finite.of_surjective
    (e.symm.linearEquiv R).symm.toLinearMap e.surjective⟩

lemma localRetract (i : B ⟶ A) (r : A ⟶ B) (e : i ≫ r = 𝟙 B)
    (h : LocalFG p A) : LocalFG p B := by
  have left : Function.LeftInverse r i := fun x => ConcreteCategory.congr_hom e x
  have units (s : den p) : Function.Bijective (fun x : B => s.val • x) := by
    constructor
    · intro x y eq
      apply left.injective
      apply (unitAction h s).1
      exact (map_zsmul i.hom s.val x).symm.trans
        ((congrArg i eq).trans (map_zsmul i.hom s.val y))
    · intro x
      obtain ⟨y,hy⟩ := (unitAction h s).2 (i x)
      exact ⟨r y,(map_zsmul r.hom s.val y).symm.trans ((congrArg r hy).trans (left x))⟩
  obtain ⟨m⟩ := localStructure units
  obtain ⟨ma,fa⟩ := h
  exact ⟨m, Module.Finite.of_surjective (extendAt p r) left.surjective⟩

lemma ofLocalCell (h : FiniteGenerationSpec.serre.{u}) {X : stableCategory.{u}}
    (hx : LocalCell p X) : ∀ j, LocalFG p ((groups j).obj X) := by
  induction hx with
  | localized ha hl =>
    obtain ⟨_,he⟩ := hl
    intro j
    obtain ⟨e,_⟩ := he j
    exact tensorFG (atPrime p) (ofCell h ha j) e
  | iso _ i ih => exact fun j => localIso ((groups j).mapIso i) (ih j)
  | @attach X Y f _ _ ih ik =>
    intro j
    obtain ⟨t,_⟩ := Triangles.additive.{u}
    let := t
    obtain ⟨hab,hbc,hcd⟩ := Triangles.exactness t f
    exact localExtension _ _ _ _ (pairGroups hab j) (pairGroups hbc j) (pairGroups hcd j)
      (ih j) (ik j) (localIso (suspended X j).some.symm (ih (j-1)))
      (localIso (suspended Y j).some.symm (ik (j-1)))

theorem localFiniteOfSerre (h : FiniteGenerationSpec.serre.{u}) :
    FiniteGenerationSpec.localFinite.{u} := by
  rintro p X Y hx ⟨i,r,e⟩ j
  exact localRetract ((groups j).map i) ((groups j).map r)
    (by rw [← Functor.map_comp,e,(groups j).map_id]) (ofLocalCell h hx j)


section Construction
open JointGeometry.StableExact.Biproducts
local instance pre : Preadditive stableCategory.{u} := Triangles.additive.choose

abbrev S (d : ℤ) := L.obj (convenientShift d Triangles.sphereSeq.{u})
variable {U V W : stableCategory.{u}}

lemma negative {j d : ℤ} (h : j < d) {T : stableCategory.{u}} (hs : ShiftedSphere d T) :
    Subsingleton ((groups j).obj T) := by
  let := sphereDegree.{u}.1 (j-d) (by omega)
  exact (shifted hs j).some.addCommGroupIsoToAddEquiv.injective.subsingleton

lemma layerInj {d : ℤ} {f : U ⟶ V} (hl : Layer d f) (j : ℤ) (hj : j < d-1) :
    Function.Injective ((groups j).map f) := by
  induction hl with
  | iso i => exact ((groups j).mapIso i).addCommGroupIsoToAddEquiv.injective
  | comp _ _ ih ik =>
    rw [Functor.map_comp]
    exact ik.comp ih
  | @cell X Y a hs =>
    let := negative hj hs
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (pairGroups (Triangles.exactness pre a).1 j x).mp hx
    rw [Subsingleton.elim y 0,map_zero]

/-- Represent a kernel element by a sphere map. After strictification, its cone
kills the element and exactness extends the given map to the target. -/
lemma killOne (g : U ⟶ W) (j : ℤ) (x : (groups j).obj U)
    (hx : (groups j).map g x = 0) :
    ∃ (V : stableCategory.{u}) (i : U ⟶ V) (k : V ⟶ W),
      Layer (j+1) i ∧ i ≫ k = g ∧ (groups j).map i x = 0 := by
  obtain ⟨z,hz⟩ := Triangles.repAll.{u} j
  obtain ⟨a,ha⟩ := (hz U).2 x
  change (groups j).map a z = x at ha
  subst x
  have zero (T : stableCategory.{u}) : (groups j).map (0 : S j ⟶ T) z = 0 := by
    obtain ⟨b,hb⟩ := (hz T).2 0
    change (groups j).map b z = 0 at hb
    rw [← show b ≫ 0 = (0 : S j ⟶ T) from comp_zero,Functor.map_comp,
      ConcreteCategory.comp_apply,hb,map_zero]
  have ag : a ≫ g = 0 := (hz W).1 (show (groups j).map (a ≫ g) z = _ from by
    rw [Functor.map_comp,ConcreteCategory.comp_apply,hx]; exact (zero W).symm)
  obtain ⟨X,Y,f,s,t,e⟩ := Triangles.strictRepresentative a
  let i := L.map (convenientCofiberInclusion f)
  have ex := (Triangles.exactness pre f).1
  obtain ⟨k,hk⟩ := (ex W).1 (t.inv ≫ g) |>.mp (by
    change L.map f ≫ t.inv ≫ g = 0
    rw [e,Category.assoc,Category.assoc,t.hom_inv_id_assoc,ag,comp_zero])
  change i ≫ k = t.inv ≫ g at hk
  have hs : ShiftedSphere (j+1-1) (L.obj X) := by
    rw [add_sub_cancel_right]
    exact ⟨Triangles.sphereSeq,rfl,⟨s⟩⟩
  refine ⟨_,t.hom ≫ i,k,.comp (.iso t) (.cell f hs),by simp [hk],?_⟩
  have ai : a ≫ t.hom ≫ i = 0 := by
    apply (cancel_epi s.hom).mp
    rw [comp_zero,← Category.assoc a,← Category.assoc,← e]
    exact ((ex _).1 i).mpr ⟨𝟙 _,Category.comp_id _⟩
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,ai,zero]

/-- Attach along zero. The boundary has a section, so the new sphere can map to
the prescribed generator while the old summand retains its map. -/
lemma addOne (g : U ⟶ W) (d : ℤ) (x : (groups d).obj W) :
    ∃ (V : stableCategory.{u}) (i : U ⟶ V) (k : V ⟶ W),
      Layer d i ∧ i ≫ k = g ∧ x ∈ Set.range ((groups d).map k) ∧
      ∀ j : ℤ, Function.Injective ((groups j).map i) := by
  obtain ⟨X,Y,f,s,t,e⟩ := Triangles.strictRepresentative (0 : S (d-1) ⟶ U)
  have ef : L.map f = 0 := by simpa using e
  let i := L.map (convenientCofiberInclusion f)
  let b := L.map (convenientBoundary f)
  let Z := L.obj (convenientSuspension X)
  obtain ⟨hab,hbc,hcd⟩ := Triangles.exactness pre f
  obtain ⟨r,hr⟩ := ((hab _).1 (𝟙 (L.obj Y))).mp (by simp [ef])
  change i ≫ r = 𝟙 _ at hr
  have ib : i ≫ b = 0 := ((hbc _).1 b).mpr ⟨𝟙 _, Category.comp_id _⟩
  obtain ⟨F,⟨α⟩,⟨β⟩⟩ := Triangles.suspensionEquivalence.{u}
  have esf : L.map (convenientSuspendedMap f) = 0 := by
    apply (cancel_mono (α.hom.app Y)).mp
    change (suspensionFunctor ⋙ L).map f ≫ α.hom.app Y = _
    rw [α.hom.naturality,Functor.comp_map,ef,F.functor.map_zero,comp_zero,zero_comp]
  obtain ⟨v,hv⟩ := ((hcd Z).2 (𝟙 Z)).mp (by simp [esf])
  change v ≫ b = 𝟙 Z at hv
  let q : Z ≅ S d := α.app X ≪≫ F.functor.mapIso s ≪≫
    (β.app (convenientShift (d-1) Triangles.sphereSeq)).symm ≪≫
    L.mapIso (eqToIso ((forwardShift_convenientShift _ _).trans (by rw [sub_add_cancel])))
  obtain ⟨z,hz⟩ := Triangles.repAll.{u} d
  obtain ⟨a,ha⟩ := (hz W).2 x
  let l := r ≫ t.inv ≫ g
  let k := l + b ≫ (q.hom ≫ a - v ≫ l)
  have vk : v ≫ k = q.hom ≫ a := by
    simp [k,Preadditive.comp_add,← Category.assoc,hv]
  refine ⟨_,t.hom ≫ i,k,.comp (.iso t) (.cell f ⟨Triangles.sphereSeq,rfl,⟨s⟩⟩),?_,?_,?_⟩
  · have ik : i ≫ k = t.inv ≫ g := by
      rw [show k = _ from rfl,Preadditive.comp_add,← Category.assoc i b,ib,zero_comp,add_zero]
      unfold l
      rw [← Category.assoc,hr,Category.id_comp]
    rw [Category.assoc,ik,t.hom_inv_id_assoc]
  · refine ⟨(groups d).map (q.inv ≫ v) z,?_⟩
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,Category.assoc,vk,q.inv_hom_id_assoc]
    exact ha
  · intro j
    apply Function.LeftInverse.injective (g := (groups j).map (r ≫ t.inv))
    intro y
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,Category.assoc,
      ← Category.assoc i,hr,Category.id_comp,t.hom_inv_id,(groups j).map_id]
    rfl

lemma killSet (g : U ⟶ W) (j : ℤ) (s : Finset ((groups j).obj U))
    (h : ∀ x ∈ s, (groups j).map g x = 0) :
    ∃ (V : stableCategory.{u}) (i : U ⟶ V) (k : V ⟶ W),
      Layer (j+1) i ∧ i ≫ k = g ∧ ∀ x ∈ s, (groups j).map i x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U,𝟙 _,g,.iso (Iso.refl _),Category.id_comp _,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨V,i,k,hi,ik,hs⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    obtain ⟨T,a,b,ha,ab,hx⟩ := killOne k j ((groups j).map i x) (by
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp,ik]
      exact h x (Finset.mem_insert_self _ _))
    refine ⟨T,i ≫ a,b,.comp hi ha,by rw [Category.assoc,ab,ik],?_⟩
    intro y hy
    rw [Functor.map_comp,ConcreteCategory.comp_apply]
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx
    · rw [hs y hy,map_zero]

lemma killKernel (g : U ⟶ W) (j : ℤ) (hu : FG U) :
    ∃ (V : stableCategory.{u}) (i : U ⟶ V) (k : V ⟶ W),
      Layer (j+1) i ∧ i ≫ k = g ∧ Function.Injective ((groups j).map k) := by
  let f := ((groups j).map g).hom.toIntLinearMap
  have := hu j
  obtain ⟨s,hs⟩ := isNoetherian_def.mp (inferInstance : IsNoetherian ℤ ((groups j).obj U))
    (LinearMap.ker f)
  obtain ⟨V,i,k,hi,ik,hkill⟩ := killSet g j s (fun x hx =>
    show x ∈ LinearMap.ker f from hs ▸ Submodule.subset_span (show x ∈ (s : Set _) from hx))
  refine ⟨V,i,k,hi,ik,?_⟩
  have le : LinearMap.ker f ≤ LinearMap.ker ((groups j).map i).hom.toIntLinearMap := by
    rw [← hs]
    exact Submodule.span_le.mpr fun x hx => hkill x hx
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨x,rfl⟩ := layerSurj hi j (by omega) y
  apply le
  change (groups j).map g x = 0
  rw [← ik,Functor.map_comp,ConcreteCategory.comp_apply]
  exact hy

lemma addSet (g : U ⟶ W) (d : ℤ) (s : Finset ((groups d).obj W)) :
    ∃ (V : stableCategory.{u}) (i : U ⟶ V) (k : V ⟶ W),
      Layer d i ∧ i ≫ k = g ∧ (∀ x ∈ s, x ∈ Set.range ((groups d).map k)) ∧
      ∀ j : ℤ, Function.Injective ((groups j).map i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨U,𝟙 _,g,.iso (Iso.refl _),Category.id_comp _,by simp,fun j => ?_⟩
    rw [(groups j).map_id]
    exact Function.injective_id
  | @insert x s _ ih =>
    obtain ⟨V,i,k,hi,ik,hs,hinj⟩ := ih
    obtain ⟨T,a,b,ha,ab,hx,ainj⟩ := addOne k d x
    refine ⟨T,i ≫ a,b,.comp hi ha,by rw [Category.assoc,ab,ik],?_,fun j => ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hx
      · obtain ⟨z,rfl⟩ := hs y hy
        exact ⟨(groups d).map a z,by rw [← ConcreteCategory.comp_apply,← Functor.map_comp,ab]⟩
    · rw [Functor.map_comp]
      exact (ainj j).comp (hinj j)

lemma addGenerators (g : U ⟶ W) (d : ℤ) (hw : FG W) :
    ∃ (V : stableCategory.{u}) (i : U ⟶ V) (k : V ⟶ W),
      Layer d i ∧ i ≫ k = g ∧ Function.Surjective ((groups d).map k) ∧
      ∀ j : ℤ, Function.Injective ((groups j).map i) := by
  obtain ⟨s,hs⟩ := (hw d).fg_top
  obtain ⟨V,i,k,hi,ik,hgen,hinj⟩ := addSet g d s
  refine ⟨V,i,k,hi,ik,?_,hinj⟩
  apply (LinearMap.range_eq_top (f := ((groups d).map k).hom.toIntLinearMap)).mp
  apply top_unique
  rw [← hs]
  exact Submodule.span_le.mpr fun x hx => hgen x hx

def Good (n : ℕ) (g : U ⟶ W) : Prop :=
  FG U ∧ (∀ j : ℤ, j < n → Function.Surjective ((groups j).map g)) ∧
    ∀ j : ℤ, j < (n : ℤ)-1 → Function.Injective ((groups j).map g)

/-- Cells of dimension n kill relations in degree n-1 and supply generators in degree n. -/
lemma nextStage (h : FiniteGenerationSpec.serre.{u}) (hw : FG W)
    {n : ℕ} {g : U ⟶ W} (hg : Good n g) :
    ∃ (V : stableCategory.{u}) (i : U ⟶ V) (k : V ⟶ W),
      Layer n i ∧ i ≫ k = g ∧ Good (n+1) k := by
  obtain ⟨T,a,b,ha,ab,hb⟩ := killKernel g (n-1) hg.1
  rw [sub_add_cancel] at ha
  obtain ⟨V,i,k,hi,ik,hk,hinj⟩ := addGenerators b n hw
  have l := Layer.comp ha hi
  have e : (a ≫ i) ≫ k = g := by rw [Category.assoc,ik,ab]
  refine ⟨V,a ≫ i,k,l,e,ofLayer h l hg.1,?_,?_⟩
  · intro j hj
    by_cases eq : j = n
    · subst j; exact hk
    intro y
    obtain ⟨x,rfl⟩ := hg.2.1 j (by omega) y
    exact ⟨(groups j).map (a ≫ i) x,by
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp,e]⟩
  · intro j hj
    have binj : Function.Injective ((groups j).map b) := by
      by_cases eq : j = (n : ℤ)-1
      · subst j; exact hb
      intro x y eq'
      obtain ⟨x,rfl⟩ := layerSurj ha j (by omega) x
      obtain ⟨y,rfl⟩ := layerSurj ha j (by omega) y
      apply congrArg
      apply hg.2.2 j (by omega)
      rw [← ab,Functor.map_comp]
      exact eq'
    intro x y eq
    obtain ⟨x,rfl⟩ := layerSurj hi j (by omega) x
    obtain ⟨y,rfl⟩ := layerSurj hi j (by omega) y
    apply congrArg
    apply binj
    rw [← ik,Functor.map_comp]
    exact eq

structure Stage (W : stableCategory.{u}) (n : ℕ) where
  src : stableCategory.{u}
  map : src ⟶ W
  good : Good n map

lemma eventualColimit {F : ℕ ⥤ AddCommGrpCat.{u}} (c : Cocone F) (N : ℕ)
    (h : ∀ n ≥ N, Function.Bijective (c.ι.app n)) : Nonempty (IsColimit c) := by
  have iso (n : ℕ) (hn : N ≤ n) : IsIso (c.ι.app n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (h n hn)
  have := iso N le_rfl
  have ev : F.IsEventuallyConstantFrom N := by
    intro n f
    have := iso n (leOfHom f)
    have e : F.map f = c.ι.app N ≫ inv (c.ι.app n) := by
      rw [← c.w f,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
    rw [e]
    infer_instance
  exact ⟨ev.isColimitOfIsIso c⟩

theorem converseOfSerre (h : FiniteGenerationSpec.serre.{u}) :
    FiniteGenerationSpec.converse.{u} := by
  intro W conn hw
  have start : Good 0 (0 : L.obj JointGeometry.StableExact.Biproducts.Specs.pointSpectrum ⟶ W) := by
    refine ⟨ofZero (localizedPointIsZero.{u}),?_,?_⟩
    · intro j hj y
      let := conn j (by omega)
      exact ⟨0,Subsingleton.elim _ _⟩
    · intro j _ x y _
      exact (zeroGroups (localizedPointIsZero.{u}) j).elim _ _
  have step (n : ℕ) (a : Stage W n) :
      ∃ (b : Stage W (n+1)) (i : a.src ⟶ b.src), Layer n i ∧ i ≫ b.map = a.map := by
    obtain ⟨V,i,k,l,e,t⟩ := nextStage h hw a.good
    exact ⟨⟨V,k,t⟩,i,l,e⟩
  choose b i hi using step
  let a : ∀ n, Stage W n := Nat.rec ⟨_,0,start⟩ b
  let D : ℕ ⥤ stableCategory.{u} := Functor.ofSequence (X := fun n => (a n).src)
    (fun n => i n (a n))
  have maps (n : ℕ) : D.map (homOfLE (Nat.le_succ n)) ≫ (a (n+1)).map = (a n).map := by
    unfold D
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (hi n (a n)).2
  let c : Cocone D := {
    pt := W
    ι := NatTrans.ofSequence (F := D) (G := (Functor.const ℕ).obj W)
      (fun n => (a n).map) (fun n => by rw [maps]; exact (Category.comp_id _).symm) }
  refine ⟨D,c,rfl,localizedPointIsZero.{u},?_,?_⟩
  · intro n
    unfold D
    rw [zero_add,Functor.ofSequence_map_homOfLE_succ]
    exact (hi n (a n)).1
  · intro j
    apply eventualColimit _ (j.toNat+2)
    intro n hn
    exact ⟨(a n).good.2.2 j (by omega),(a n).good.2.1 j (by omega)⟩
end Construction

lemma serreThroughDimension (m n : ℕ) (hm : 2 ≤ m) (hn : n+1 ≤ m) :
    Group.FG (Spaces.pi (n+1) (sphereSpectrum.{u}.stage m)) := by
  rcases hn.eq_or_lt with he|hl
  · subst m
    cases n with
    | zero => omega
    | succ n =>
      have h : Module.Finite ℤ (SphereDegreeSpec.D.{u}.obj n) := by
        let e := (AddEquiv.ofBijective (colimit.ι SphereDegreeSpec.D.{u} n).hom
          (sphereStageBijective n)).trans sphereDegree.{u}.2.choose
        exact Module.Finite.of_surjective e.symm.toAddMonoidHom.toIntLinearMap e.symm.surjective
      have hn : Module.Finite ℤ (Additive (Spaces.pi (0+n+2)
        (sphereSpectrum.{u}.stage (2+n)))) := h
      rw [Nat.zero_add, Nat.add_comm 2] at hn
      exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hn)
  · have hc := sphereStageCW_connectivity.{u} m (by omega)
    rw [sphereStageCW_space] at hc
    have : Subsingleton (Spaces.pi (n+1) (sphereSpectrum.{u}.stage m)) :=
      hc.2 _ (by omega) (by omega)
    infer_instance

namespace SerrePages
open JointTopology.Homotopy.HInfiniteSerre

variable (P : Pages.{u}) {T : ℤ → ModuleCat.{u} ℤ} (H : Abutment P T)

abbrev FiniteZ (X : Type u) [AddCommGroup X] := Module.Finite ℤ X

lemma fgSurj {M N : Type u} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)
    (hs : Function.Surjective f) (h : FiniteZ M) : FiniteZ N :=
  Module.Finite.of_surjective f.toIntLinearMap hs

lemma fgSub {M : Type u} [AddCommGroup M] (A : AddSubgroup M)
    (h : FiniteZ M) : FiniteZ A := by
  exact Module.Finite.of_injective A.subtype.toIntLinearMap (Subtype.val_injective)

lemma fgExact {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (a : X →+ Y) (b : Y →+ Z) (h : Function.Exact a b)
    (hx : FiniteZ X) (hz : FiniteZ Z) : FiniteZ Y :=
  finiteExtension (A := AddCommGrpCat.of X) (B := AddCommGrpCat.of Y)
    (C := AddCommGrpCat.of Z) (AddCommGrpCat.ofHom a) (AddCommGrpCat.ofHom b) h hx hz

lemma later {p n : ℤ} (h : FiniteZ (P.E 2 p n)) (r : ℤ) (hr : 2 ≤ r) :
    FiniteZ (P.E r p n) := by
  induction r, hr using Int.leInduction with
  | base => exact h
  | succ r hr ih =>
    have := fgSub (P.d r p n).ker ih
    exact fgSurj (P.next r p n) (P.onto r p n hr) this

/-- Recover finiteness one page earlier by bounding both adjacent differentials. -/
lemma earlier (r p n : ℤ) (hr : 2 ≤ r)
    (hin : FiniteZ (P.E r (p+r) (n+1)))
    (hout : FiniteZ (P.E r (p-r) (n-1)))
    (h : FiniteZ (P.E (r+1) p n)) : FiniteZ (P.E r p n) := by
  have inc : ∃ a : P.E r (p+r) (n+1) →+ P.E r p n, ∀ x,
      Steps P r p n x 0 ↔ ∃ y, a y = x := by
    have e : ∃ a : P.E r (p+r) (n+1) →+ P.E r (p+r-r) (n+1-1), ∀ x,
        Steps P r (p+r-r) (n+1-1) x 0 ↔ ∃ y, a y = x :=
      ⟨_,P.exact r (p+r) (n+1) hr⟩
    rw [add_sub_cancel_right,add_sub_cancel_right] at e
    exact e
  obtain ⟨a,eq⟩ := inc
  let b := P.d r p n
  let i : a.range →+ b.ker := a.range.inclusion (by
    intro x hx
    obtain ⟨z,rfl,_⟩ := (eq x).mpr hx
    exact z.property)
  have ha : FiniteZ a.range :=
    fgSurj a.rangeRestrict (h := hin) (by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩)
  have ex : Function.Exact i (P.next r p n) := by
    intro x
    constructor
    · intro hx
      exact ⟨⟨x.val,(eq x.val).mp ⟨x,rfl,hx⟩⟩,Subtype.ext rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨w,hw,hw'⟩ := (eq z.val).mpr z.property
      exact (show w = i z from Subtype.ext hw) ▸ hw'
  have hb := fgExact _ _ ex ha h
  exact fgExact b.ker.subtype b (fun x => ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by
    rintro ⟨x,rfl⟩; exact x.property⟩) hb hout

include H

lemma abutment (n : ℤ) (hn : 0 ≤ n) (h : ∀ p, 0 ≤ p → p ≤ n →
    FiniteZ (P.E 2 p n)) : FiniteZ (T n) := by
  have fg (p : ℤ) (hp : -1 ≤ p) (he : p ≤ n) : FiniteZ (H.F p n) := by
    induction p, hp using Int.leInduction with
    | base =>
      rw [H.below _ _ (by decide)]
      infer_instance
    | succ p hp ih =>
      let a := AddSubgroup.inclusion (H.mono p (p+1) n (by omega))
      have ex : Function.Exact a (H.gr (p+1) n) := by
        intro x
        rw [H.ker _ _ hn,add_sub_cancel_right]
        exact ⟨fun hx => ⟨⟨_,hx⟩,Subtype.ext rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
      exact fgExact _ _ ex (ih (by omega)) (later P (h _ (by omega) he) _ (by omega))
  have := fg n (by omega) le_rfl

  exact fgSurj (H.F n n).subtype (h := this) (fun x =>
    ⟨⟨x,by rw [H.full n n hn le_rfl]; trivial⟩,rfl⟩)

/-- This applies at either edge. On the bottom row the incoming term is
zero, while in column zero the outgoing term is zero. -/
lemma edge (p n : ℤ) (hn : 0 ≤ n) (ht : FiniteZ (T n))
    (hin : ∀ r : ℤ, 2 ≤ r → r < n+2 → FiniteZ (P.E 2 (p+r) (n+1)))
    (hout : ∀ r : ℤ, 2 ≤ r → r < n+2 → FiniteZ (P.E 2 (p-r) (n-1))) :
    FiniteZ (P.E 2 p n) := by
  have claim (k : ℕ) (hk : (k : ℤ) ≤ n) : FiniteZ (P.E (n+2-k) p n) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,sub_zero]
      have := fgSub (H.F p n) ht
      exact fgSurj (H.gr p n) (H.onto p n hn) this
    | succ k ih =>
      apply earlier P _ _ _ (by omega)
      · exact later P (hin _ (by omega) (by omega)) _ (by omega)
      · exact later P (hout _ (by omega) (by omega)) _ (by omega)
      · rw [show n+2-↑(k+1)+1 = n+2-(k : ℤ) by omega]
        exact ih (by omega)
  have t := claim n.toNat (by omega)
  rw [show n+2-↑n.toNat = 2 by omega] at t
  exact t

omit H
set_option maxHeartbeats 350000
open JointTopology.Homotopy HSerreH HFiberSystem.Spec HReplacements.Spec
open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open HomologicalComplex P202Specs.SingularChains

open private constantIso trivialize from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakStage
open private tensorIso from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerreBottom

def homEq (M : Type u) [AddCommGroup M] (X : TopCat.{u}) (n : ℕ) :
    (complex ℤ M X).homology n ≃+ C4_4.HSpace M X n :=
  ((complex ℤ M X).extendHomologyIso (degreeEmbedding 0) (j := n) (j' := n)
    (by change (0 : ℤ) + n = n; omega)).symm.toLinearEquiv.toAddEquiv

variable {X : Fibration.{u}} {r : Rules.{u,u}} {M : Type u} [AddCommGroup M]
    (seqn : Sequence M X r)

def coeff (b : X.B) (q : ℕ) := (system (seqn.act q)).obj ⟨b⟩

def fiberEq (b : X.B) (q : ℕ) :
    coeff seqn b q ≃+ FiberGroup M X b q :=
  (homologyMapIso (tensorIso M (TopCat.of (hofib X.s b))) q).toLinearEquiv.toAddEquiv.trans
    (homEq _ _ _)

def homEqModule (A : Type u) [AddCommGroup A] (m : Module ℤ A) (Y : TopCat.{u}) (p : ℕ) :
    (@complex ℤ _ A _ m Y).homology p ≃+ C4_4.HSpace A Y p := by
  rw [show m = AddCommGroup.toIntModule A from Subsingleton.elim _ _]
  exact homEq A Y p

def localConstant (r : Rules.{u,u}) (Y : TopCat.{u}) [SimplyConnectedSpace Y]
    (N : JointTopology.LocalSystems.System.{0,u} ℤ Y) (b : Y) (p : ℕ) :
    (chains r (emptyPair Y) N).homology p ≃+ C4_4.HSpace (N.obj ⟨b⟩) Y p := by
  let A := N.obj ⟨b⟩
  let a : N ⟶ constant Y A := trivialize.{u,u} (Y := Y) (N := N) (M := A) b (Iso.refl _)
  have ha (z) : IsIso (a.app z) := by unfold a trivialize; dsimp; infer_instance
  have iso := LayerComparison.localIso (B := Y) (L := N) (N := constant Y A) r
    (a ≫ (unitIso _).hom) (fun z => by change IsIso (a.app z ≫ 𝟙 A); infer_instance)
  let e : chains r (emptyPair Y) N ≅ complex ℤ A Y :=
    @asIso _ _ _ _ _ iso ≪≫ constantIso.{u,u} r A Y
  exact (homologyMapIso e p).toLinearEquiv.toAddEquiv.trans (homEqModule A A.isModule Y p)

def secondEq [SimplyConnectedSpace X.B] (b : X.B) (p q : ℕ) :
    seqn.pages.E 2 p ((p : ℤ)+q) ≃+ C4_4.HSpace (coeff seqn b q) X.B p :=
  (seqn.second p q).trans (localConstant r X.B (system (seqn.act q)) b p)

lemma viaEquiv {G K : Type u} [AddCommGroup G] [AddCommGroup K] (e : G ≃+ K)
    (h : FiniteZ G) : FiniteZ K := fgSurj e.toAddMonoidHom e.surjective h

def FH (B : TopCat.{u}) (n : ℕ) : Prop :=
  ∀ (A : Type u) [AddCommGroup A], FiniteZ A → FiniteZ (C4_4.HSpace A B n)

lemma term [SimplyConnectedSpace X.B] (b : X.B) (p q : ℕ) (hb : FH X.B p)
    (hf : FiniteZ (FiberGroup M X b q)) : FiniteZ (seqn.pages.E 2 p ((p : ℤ)+q)) :=
  viaEquiv (secondEq seqn b p q).symm (hb _ (viaEquiv (fiberEq seqn b q).symm hf))

include seqn in
lemma totalFG [SimplyConnectedSpace X.B] (b : X.B) (n : ℕ)
    (hb : ∀ p ≤ n, FH X.B p) (hf : ∀ q ≤ n, FiniteZ (FiberGroup M X b q)) :
    FiniteZ (total M X n) := by
  apply abutment seqn.pages seqn.abut _ (by omega)
  intro p hp he
  have e := term seqn b p.toNat (n-p.toNat) (hb _ (by omega)) (hf _ (by omega))
  rw [show (p.toNat : ℤ) + ↑(n-p.toNat) = n by omega, Int.toNat_of_nonneg hp] at e
  exact e

lemma baseFG [SimplyConnectedSpace X.B] (b : X.B) (n : ℕ)
    (bottom : Bottom seqn n) (ht : FiniteZ (total M X n))
    (hb : ∀ p < n, FH X.B p) (hf : ∀ q < n, FiniteZ (FiberGroup M X b q)) :
    FiniteZ (C4_4.HSpace M X.B n) := by
  obtain ⟨e,_⟩ := bottom
  apply viaEquiv e
  apply edge seqn.pages seqn.abut _ _ (by omega) ht
  · intro i hi _
    have := seqn.pages.quadrant 2 (n+i) (n+1) le_rfl (.inr (by omega))
    unfold FiniteZ
    infer_instance
  · intro i hi _
    by_cases h : (n : ℤ) < i
    · have := seqn.pages.quadrant 2 (n-i) (n-1) le_rfl (.inl (by omega))
      unfold FiniteZ
      infer_instance
    have a := term seqn b ((n : ℤ)-i).toNat (i-1).toNat (hb _ (by omega)) (hf _ (by omega))
    rw [show (↑((n : ℤ)-i).toNat : ℤ) + ↑(i-1).toNat = n-1 by omega,
      Int.toNat_of_nonneg (show 0 ≤ (n : ℤ)-i by omega)] at a
    exact a

lemma fromHZero (Y : TopCat.{u}) [PathConnectedSpace Y]
    (A : Type u) [AddCommGroup A] (h : FiniteZ (C4_4.HSpace A Y 0)) : FiniteZ A := by
  let e := (P202.SingularDegreeZero.degreeZero ℤ A Y).some
  let y := ZerothHomotopy.mk (Classical.arbitrary Y)
  exact fgSurj (Finsupp.lapply y : (ZerothHomotopy Y →₀ A) →ₗ[ℤ] A).toAddMonoidHom
    (fun x => ⟨Finsupp.single y x,Finsupp.single_eq_same⟩) (viaEquiv e.toAddEquiv h)

include seqn in
lemma fiberFG [SimplyConnectedSpace X.B] (b : X.B) (n : ℕ)
    (ht : FiniteZ (total M X n)) (hb : ∀ p ≤ n+1, FH X.B p)
    (hf : ∀ q < n, FiniteZ (FiberGroup M X b q)) :
    FiniteZ (FiberGroup M X b n) := by
  apply viaEquiv (fiberEq seqn b n)
  apply fromHZero X.B
  have e := secondEq seqn b 0 n
  rw [Nat.cast_zero,zero_add] at e
  apply viaEquiv e
  apply edge seqn.pages seqn.abut _ _ (by omega) ht
  · intro i hi h
    have a := term seqn b i.toNat (n+1-i.toNat) (hb _ (by omega)) (hf _ (by omega))
    rw [show (i.toNat : ℤ) + ↑(n+1-i.toNat) = (n : ℤ)+1 by omega,
      Int.toNat_of_nonneg (show 0 ≤ i by omega)] at a
    rwa [zero_add]
  · intro i hi _
    have := seqn.pages.quadrant 2 (0-i) (n-1) le_rfl (.inl (by omega))
    unfold FiniteZ
    infer_instance

lemma fiberHomology [SimplyConnectedSpace X.B] (b : X.B)
    (ht : ∀ n, FH X.E n) (hb : ∀ n, FH X.B n) (n : ℕ) :
    FH (TopCat.of (hofib X.s b)) n := by
  intro A _ ha
  obtain ⟨rules,hs⟩ := infiniteSerre.{u,u}
  obtain ⟨d,_⟩ := hs A
  induction n using Nat.strong_induction_on with
  | h n ih => exact fiberFG (d X) b n (ht n A ha) (fun p _ => hb p) ih

lemma totalHomology [SimplyConnectedSpace X.B] (b : X.B)
    (hf : ∀ n, FH (TopCat.of (hofib X.s b)) n) (hb : ∀ n, FH X.B n) (n : ℕ) :
    FH X.E n := by
  intro A _ ha
  obtain ⟨rules,hs⟩ := infiniteSerre.{u,u}
  obtain ⟨d,_⟩ := hs A
  exact totalFG (d X) b n (fun p _ => hb p) (fun q _ => hf q A ha)

lemma baseHomology [SimplyConnectedSpace X.B] (b : X.B)
    (pc : ∀ y, PathConnectedSpace (HFiberWeak.Spec.Fiber X.s y))
    (ht : ∀ n, FH X.E n) (hf : ∀ n, FH (TopCat.of (hofib X.s b)) n) (n : ℕ) :
    FH X.B n := by
  obtain ⟨rules,hs⟩ := infiniteSerre.{u,u}
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ ha
    obtain ⟨d,_,ed,_⟩ := hs A
    exact baseFG (d X) b n (((ed X).2.1 pc n).1) (ht n A ha) ih (fun q _ => hf q A ha)
end SerrePages

namespace Serre
open private tensorIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerreBottom
open SerrePages JointTopology.Homotopy HInfiniteSerre HFiberSystem.Spec HReplacements.Spec
open HCG.Spec HPi.Spec P202.Cellular P202Specs.Topology P202.Topology
open HUniversal.Spec HEMMap.Spec
open scoped unitInterval
set_option backward.defeqAttrib.useBackward true

/-- Finite generation with coefficients in every finitely generated abelian group
allows the Serre sequence to be used repeatedly without a separate UCT step. -/
def Nice (X : Type) [TopologicalSpace X] := ∀ n, FH (TopCat.of X) n
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma weak [Generated X] [Generated Y] (f : C(X,Y)) (h : weakEquivalence f) :
    Nice X ↔ Nice Y := by
  have e (A : Type) [AddCommGroup A] (n : ℕ) :
      C4_4.HSpace A (TopCat.of X) n ≃+ C4_4.HSpace A (TopCat.of Y) n := by
    let i : IsIso ((H A n).map (TopCat.ofHom f)) := ((C2_4.weakHomology f h).2 A n).1
    let t (T : TopCat) : (H A n).obj T ≃+ C4_4.HSpace A T n :=
      (HomologicalComplex.homologyMapIso (tensorIso A T) n).toLinearEquiv.toAddEquiv.trans
        (homEq A T n)
    exact (t (TopCat.of X)).symm.trans
      ((asIso ((H A n).map (TopCat.ofHom f))).toLinearEquiv.toAddEquiv.trans (t (TopCat.of Y)))
  exact ⟨fun hx n A _ ha => viaEquiv (e A n) (hx n A ha),
    fun hy n A _ ha => viaEquiv (e A n).symm (hy n A ha)⟩

lemma actual (P : Fibration.{0}) (y : P.B) :
    Nice (HFiberWeak.Spec.Fiber P.s y) ↔ Nice (hofib P.s y) := by
  obtain ⟨j,_,w⟩ := HFiberWeak.weak P.s P.serre y
  exact weak j w

lemma triangle [Generated X] [CWStructure Y] [SimplyConnectedSpace Y]
    [PathConnectedSpace X] (f : C(X,Y)) (y : Y) :
    (Nice X → Nice Y → Nice (hofib f y)) ∧
    (Nice (hofib f y) → Nice Y → Nice X) ∧
    (Nice X → Nice (hofib f y) → Nice Y) := by
  have := C1_6.cwGenerated Y
  obtain ⟨gm,cp,hp⟩ := HPathFib.endpoint f
  let p : C(mappingPath f,Y) := ⟨pathProj f,cp⟩
  have hs := General.serreOfHurewicz p hp
  let P : Fibration.{0} := { E := TopCat.of (mappingPath f), B := TopCat.of Y, s := p, serre := hs }
  have : SimplyConnectedSpace P.B := inferInstanceAs (SimplyConnectedSpace Y)
  obtain ⟨ck,cq,_,J,h0,h1,_⟩ := HPathFib.shrink f
  let k : C(X,mappingPath f) := ⟨constantPath f,ck⟩
  let q : C(mappingPath f,X) := ⟨pathSource f,cq⟩
  have hom : (k.comp q).Homotopic (ContinuousMap.id _) :=
    ⟨⟨⟨fun z => J (HCG.forgetK.symm (z.2,z.1)),
      J.continuous.comp ((HCGMaps.product (mappingPath f) I).comp continuous_swap)⟩,h0,h1⟩⟩
  have wk : weakEquivalence k := HWeakLaws.ofHomotopyInverse ⟨q,ContinuousMap.Homotopic.refl _,hom⟩
  have eq : Nice X ↔ Nice P.E := weak k wk
  have hf : Nice (hofib f y) ↔ Nice (hofib P.s y) := actual P y
  refine ⟨fun a b => hf.mpr (fiberHomology (X := P) y (eq.mp a) b),
    fun a b => eq.mpr (totalHomology (X := P) y (hf.mp a) b),fun a b =>
      baseHomology (X := P) y ?_ (eq.mp a) (hf.mp b)⟩
  have pe : PathConnectedSpace (mappingPath f) :=
    pathConnectedSpace_iff_zerothHomotopy.mpr
      ⟨⟨ZerothHomotopy.mk (k (Classical.arbitrary X))⟩,wk.1.2.subsingleton⟩
  intro z
  let x := Classical.arbitrary X
  let t := C4_2.Spec.pack f x (PathConnectedSpace.somePath (f x) z)
  obtain ⟨e,rfl⟩ : ∃ e, p e = z := ⟨(HCG.forgetK t).val,(HCG.forgetK t).property⟩
  have hc := (HEMMap.exactProjection C1_8.sequence p hs e pe (HChangeStep.simplePi _)).1
  obtain ⟨_,wh⟩ := HCGMaps.weak (C1_8.Spec.F p e)
  exact pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (HCG.forgetK.symm (C1_8.Spec.pt p e))⟩,wh.1.1.subsingleton⟩

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def EM (A : Type) [AddCommGroup A] (r : ℕ) :=
  ∀ (X : Type) [TopologicalSpace X] [CWStructure X], Model A r X → Nice X

lemma emCongr (e : A ≃+ B) {r : ℕ} (h : EM A r) : EM B r := by
  intro X _ _ m
  exact h X { m with label := m.label.trans e.symm.toMultiplicative }

/-- For a surjection of coefficient groups, the fiber is a model for the kernel
in the same degree. Use the Serre sequence in both directions. -/
lemma emSurj (l : A →ₗ[ℤ] B) (hl : Function.Surjective l) (r : ℕ)
    (h : EM (LinearMap.ker l) (r+1)) [CWStructure X] [CWStructure Y]
    (m : Model A (r+1) X) (n : Model B (r+1) Y) : Nice X ↔ Nice Y := by
  let e : (LinearMap.range l) ≃ₗ[ℤ] B :=
    LinearEquiv.ofBijective (LinearMap.range l).subtype
      ⟨Subtype.val_injective,fun y => ⟨⟨y,hl y⟩,rfl⟩⟩
  let n' : Model (LinearMap.range l) (r+1) Y :=
    { n with label := n.label.trans e.symm.toAddEquiv.toMultiplicative }
  obtain ⟨_,_,maps⟩ := HEMMap.maps.{0}
  obtain ⟨f,_,_,_,_,_,_,hf⟩ := maps A _ l.rangeRestrict _ _ _ m n'
  let tools : HEMMap.FiberTools.{0} :=
    { endpoint := HPathFib.endpoint, shrink := HPathFib.shrink, prod := HCGMaps.product
      weak := HCGMaps.weak, inv := HWeakLaws.ofHomotopyInverse, seq := C1_8.sequence
      serre := General.serreOfHurewicz, cw := C1_6.cwGenerated, paths := fun a => HUniversal.paths a
      genK := HCG.generatedK, approx := C2_2.absolute, changePt := C1_3.existence }
  obtain ⟨Z,_,_,k,z,a,w⟩ := HEMMap.kernelFiber tools l r m n' f hf
  have := C1_6.cwGenerated X
  have := C1_6.cwGenerated Z
  have := HUniversal.paths m
  have := HUniversal.paths n'
  have := HChangeStep.simpleOfPi n'.point (n'.vanishes 0 (by omega))
  have hn := (weak a.map w).mp (h Z k)
  have t := triangle f.map n'.point
  exact ⟨fun hx => t.2.2 hx hn, t.2.1 hn⟩
end Serre
end IndexGeometry.TOP05.FiniteGeneration
namespace IndexGeometry.TOP05.FiniteGeneration.Serre
open SerrePages JointTopology.Homotopy HInfiniteSerre HFiberSystem.Spec HReplacements.Spec
open HCG.Spec HPi.Spec P202.Cellular P202Specs.Topology P202.Topology
open HUniversal.Spec HEMMap.Spec
open P202.SingularDegreeZero P202Specs.SpheresDisks
open private pathBundle fiberStep pointPi from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_2
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma niceHomeo (e : X ≃ₜ Y) (h : Nice X) : Nice Y := by
  intro n A _ ha
  exact viaEquiv ((P202Specs.SingularChains.homologyFunctor ℤ A n).mapIso
    (TopCat.isoOfHomeo e)).toLinearEquiv.toAddEquiv (h n A ha)

lemma trivialFG {G : Type} [AddCommGroup G] (h : Subsingleton G) : FiniteZ G := by
  unfold FiniteZ; infer_instance
lemma nicePoint : Nice PUnit.{1} := by
  intro n A _ ha
  cases n with
  | zero => exact viaEquiv (pointOrdinaryZero.{0,0,0} ℤ A).some.symm.toAddEquiv ha
  | succ n =>
    have := ModuleCat.isZero_iff_subsingleton.mp
      (pointOrdinaryOther.{0,0,0} ℤ A (↑(n+1 : ℕ)) (by omega))
    exact trivialFG this

lemma niceSphere (m : ℕ) [PathConnectedSpace (P202Specs.SpheresDisks.sphere m)] : Nice (P202Specs.SpheresDisks.sphere m) := by
  intro n A _ ha
  by_cases hn : n = 0
  · subst n
    let e := (degreeZero ℤ A (P202Specs.SpheresDisks.sphere m)).some
    have h : FiniteZ (P202Specs.SingularDegreeZero.ComponentSums A (P202Specs.SpheresDisks.sphere m)) := by
      unfold FiniteZ P202Specs.SingularDegreeZero.ComponentSums
      infer_instance
    exact viaEquiv e.symm.toAddEquiv h
  apply viaEquiv (reducedPositiveIso ℤ A (P202Specs.SpheresDisks.sphere m) n (by omega)).toLinearEquiv.toAddEquiv
  obtain ⟨a,b⟩ := P202.SpheresDisks.sphereHomology ℤ A m n
  by_cases e : n = m
  · exact viaEquiv (a e).some.symm.toAddEquiv ha
  have := ModuleCat.isZero_iff_subsingleton.mp (b e)
  exact trivialFG this

lemma emIntegerOne : EM ℤ 0 := by
  let e : P202Specs.SpheresDisks.sphere 1 ≃ₜ Circle := euclideanBoundaryCircleHomeomorph
  have : PathConnectedSpace (P202Specs.SpheresDisks.sphere 1) := e.symm.pathConnectedSpace
  have hc : Nice Circle := niceHomeo e (niceSphere 1)
  obtain ⟨Y,_,_,y,g,hy,py,w⟩ := HChangeStep.approximation (1 : Circle)
  have := C1_6.cwGenerated Y
  have h := (weak g.map w).mpr hc
  obtain ⟨z,_⟩ := JointTopology.Bundles.BCircle.winding.2
  let N : Model ℤ 0 Y :=
    { point := y
      vertex := hy
      connected := inferInstance
      label := (MulEquiv.ofBijective _ (HChangeStep.weakBij g w 0)).trans
        ((higherPiOneEquiv (1 : Circle)).trans z)
      vanishes := by
        rintro (_|n) hn
        · contradiction
        have := JointTopology.Bundles.BCircle.higher 1 n
        exact (HChangeStep.weakBij g w (n+1)).1.subsingleton }
  intro X _ _ M
  have := C1_6.cwGenerated X
  have := HUniversal.paths M
  obtain ⟨_,_,hmap⟩ := HEMMap.maps.{0}
  obtain ⟨f,_,_,_,_,_,_,hf⟩ := hmap ℤ ℤ LinearMap.id 0 Y X N M
  exact (weak f.map (C3_6.weak N M f fun a => Multiplicative.toAdd.injective (hf a))).mp h

lemma emInteger (n : ℕ) : EM ℤ n := by
  induction n with
  | zero => exact emIntegerOne
  | succ r ih =>
    intro B _ _ M
    have := C1_6.cwGenerated B
    have := HUniversal.paths M
    have := HChangeStep.simpleOfPi M.point (M.vanishes 0 (by omega))
    obtain ⟨E,_,_,p,a,hp,sur,w⟩ := pathBundle B M.point
    have : PathConnectedSpace E := pathConnectedSpace_iff_zerothHomotopy.mpr
      ⟨⟨ZerothHomotopy.mk (sur M.point).choose⟩,w.1.1.subsingleton⟩
    have triv (i : ℕ) (e : E) : Subsingleton (positivePi i E e) := by
      have := pointPi i (a e)
      exact (w.2 i e).1.subsingleton
    let P : Fibration.{0} := { E := TopCat.of E, B := TopCat.of B, s := p, serre := hp }
    have : SimplyConnectedSpace P.B := inferInstanceAs (SimplyConnectedSpace B)
    let e := (sur M.point).choose
    apply baseHomology (X := P) (p e) _ ((weak a w).mpr nicePoint)
    · apply (actual P (p e)).mp
      obtain ⟨Z,_,_,g,hg,⟨L⟩⟩ := (fiberStep M p hp triv e).2
      have := C1_6.cwGenerated Z
      exact (weak g hg).mp (ih Z L)
    · intro b
      obtain ⟨t,rfl⟩ := sur b
      exact (fiberStep M p hp triv t).1

lemma emZero (n : ℕ) : EM (Fin 0 → ℤ) n := by
  intro X _ _ M
  have := HUniversal.paths M
  have := C1_6.cwGenerated X
  let f : C(X,PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  apply (weak f _).mpr nicePoint
  refine ⟨Function.bijective_of_subsingleton' _,fun j x => ?_⟩
  have hx : Subsingleton (positivePi j X M.point) := by
    by_cases he : j = n
    · subst j
      exact M.label.injective.subsingleton
    exact M.vanishes _ he
  obtain ⟨a,_⟩ := (C1_3.existence.1 X M.point x (PathConnectedSpace.somePath _ _) j).1
  have := a.surjective.subsingleton
  have := pointPi j (f x)
  exact Function.bijective_of_subsingleton' _

lemma emFree (r n : ℕ) : EM (Fin n → ℤ) (r+1) := by
  induction n with
  | zero => exact emZero _
  | succ n ih =>
    apply emCongr (Fin.consLinearEquiv ℤ (n := n) (fun _ => ℤ)).toAddEquiv
    let f := LinearMap.fst ℤ ℤ (Fin n → ℤ)
    have hs : Function.Surjective f := fun x => ⟨(x,0),rfl⟩
    have ker : EM (LinearMap.ker f) (r+1) := by
      unfold f
      rw [LinearMap.ker_fst]
      exact emCongr (LinearEquiv.ofInjective (LinearMap.inr ℤ ℤ (Fin n → ℤ)) LinearMap.inr_injective).toAddEquiv ih
    intro X _ _ M
    obtain ⟨Y,_,_,N,_⟩ := C3_5.existence.1 ℤ (r+1)
    exact (emSurj f hs r ker M N).mpr (emInteger _ Y N)

/-- Present the group by a finite free group. Its kernel is finite free over ℤ. -/
lemma emFinite (A : Type) [AddCommGroup A] (ha : FiniteZ A) (r : ℕ) : EM A (r+1) := by
  unfold FiniteZ at ha
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' ℤ A
  have ker : EM (LinearMap.ker f) (r+1) :=
    emCongr (Module.finBasis ℤ (LinearMap.ker f)).equivFun.symm.toAddEquiv (emFree r _)
  intro Y _ _ N
  obtain ⟨X,_,_,M,_⟩ := C3_5.existence.1 (Fin n → ℤ) (r+1)
  exact (emSurj f hf r ker M N).mp (emFree r n X M)

open scoped unitInterval
lemma fiberSequence [Generated X] [Generated Y] [PathConnectedSpace X]
    [SimplyConnectedSpace Y] (x : X) (f : C(X,Y)) :
    PathConnectedSpace (hofib f (f x)) ∧
    ∃ z : hofib f (f x), Nonempty (HEMMap.ExactFiber
      (E := HEMMap.groups x) (B := HEMMap.groups (f x))
      (fun j => induced j (⟨f,rfl⟩ : PointedMap X Y x (f x))) (HEMMap.groups z)) := by
  obtain ⟨gen,cp,hp⟩ := HPathFib.endpoint f
  obtain ⟨ck,cq,_,J,h0,h1,_⟩ := HPathFib.shrink f
  let p : C(mappingPath f,Y) := ⟨pathProj f,cp⟩
  let k : C(X,mappingPath f) := ⟨constantPath f,ck⟩
  let q : C(mappingPath f,X) := ⟨pathSource f,cq⟩
  have hom : (k.comp q).Homotopic (ContinuousMap.id _) :=
    ⟨⟨⟨fun z => J (HCG.forgetK.symm (z.2,z.1)),
      J.continuous.comp ((HCGMaps.product (mappingPath f) I).comp continuous_swap)⟩,h0,h1⟩⟩
  have wk : weakEquivalence k := HWeakLaws.ofHomotopyInverse ⟨q,ContinuousMap.Homotopic.refl _,hom⟩
  have pe : PathConnectedSpace (mappingPath f) :=
    pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨ZerothHomotopy.mk (k x)⟩,wk.1.2.subsingleton⟩
  obtain ⟨pf,⟨L⟩⟩ := HEMMap.exactProjection C1_8.sequence p
    (General.serreOfHurewicz p hp) (k x) pe (HChangeStep.simplePi _)
  let e (j : ℕ) := MulEquiv.ofBijective _ (wk.2 j x)
  let f₀ : PointedMap X Y x (f x) := ⟨f,rfl⟩
  have comp (j : ℕ) (a : positivePi j X x) :
      higherInduced j (C1_8.Spec.proj p (k x)) (e j a) = induced j f₀ a := by
    change higherInduced j (C1_8.Spec.proj p (k x))
      (higherInduced j (⟨k,rfl⟩ : PointedMap X _ x (k x)) a) = _
    rw [← MonoidHom.comp_apply, ← P202.Topology.higherInduced_comp]
    rfl
  let T := L.source (X := HEMMap.groups x) (fun j => induced j f₀) e comp
  obtain ⟨_,wh⟩ := HCGMaps.weak (C1_8.Spec.F p (k x))
  let z : hofib f (f x) := HCG.forgetK.symm (C1_8.Spec.pt p (k x))
  let b (j : ℕ) := MulEquiv.ofBijective _ (wh.2 j z)
  refine ⟨pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk z⟩,wh.1.1.subsingleton⟩,z,⟨{
      i := fun j => (T.i j).comp (b j).toMonoidHom
      d := fun j => (b j).symm.toMonoidHom.comp (T.d j)
      atF := ?_, atE := ?_, atB := ?_ }⟩⟩
  · intro j a
    exact (exists_congr (fun y => (b j).symm_apply_eq)).trans (T.atF j (b j a))
  · intro j a
    refine Iff.trans ?_ (T.atE j a)
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨b j x,rfl⟩
    · rintro ⟨x,rfl⟩; obtain ⟨y,rfl⟩ := (b j).surjective x; exact ⟨y,rfl⟩
  · intro j a
    exact (T.atB j a).trans (map_eq_one_iff _ (b j).symm.injective).symm

lemma firstFG [CWStructure X] [PathConnectedSpace X] (x : X)
    (hn : Nice X) (r : ℕ) (low : ∀ j ≤ r, Subsingleton (positivePi j X x)) :
    FiniteZ (additivePi (r+1) X x) := by
  have := C1_6.cwGenerated X
  obtain ⟨_,_,f,_,_,_,_,_,hs,_,_,ha,_⟩ := C2_8.hurewicz.{0}
  have van (j : ℕ) (hj : j+1 ≤ r+1) (y : X) : Subsingleton (positivePi j X y) := by
    obtain ⟨e,_,_⟩ := (C1_3.existence.1 X x y (PathConnectedSpace.somePath _ _) j).1
    have := low j (by omega)
    exact e.surjective.subsingleton
  have bij := (ha r X x (fun y => PathConnectedSpace.joined y _) van).1
  let l : additivePi (r+1) X x →+ (HDiskClass.Spec.H (r+2)).obj (TopCat.of X) :=
    AddMonoidHom.mk' (fun a : additivePi (r+1) X x => f r X x a.toMul) fun a b => (hs r X x).2.1 a.toMul b.toMul
  exact viaEquiv (AddEquiv.ofBijective l (bij.comp Additive.toMul.bijective)).symm (hn (r+2) ℤ (by unfold FiniteZ; infer_instance))

/-- Truncating at the first possible nonzero homotopy group gives an Eilenberg–Mac Lane
base. Passing to the fiber raises connectivity and preserves the higher groups. -/
lemma connectedCover [CWStructure X] [PathConnectedSpace X] (x : X)
    (hx : x ∈ skeleton X 0) (hn : Nice X) (r : ℕ)
    (low : ∀ j ≤ r, Subsingleton (positivePi j X x)) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CWStructure Z) (z : Z),
      z ∈ skeleton Z 0 ∧ PathConnectedSpace Z ∧ Nice Z ∧
      (∀ j ≤ r+1, Subsingleton (positivePi j Z z)) ∧
      ∀ j > r+1, Nonempty (positivePi j Z z ≃* positivePi j X x) := by
  have := C1_6.cwGenerated X
  obtain ⟨Y,_,_,f,py,vy,_,_,_,lo,hi⟩ := HKill.truncation X x hx (r+2) (by omega)
  let g : PointedMap X Y x (f x) := ⟨f,rfl⟩
  let N : Model (additivePi (r+1) X x) (r+1) Y := {
    point := f x
    vertex := vy
    connected := inferInstance
    label := (MulEquiv.ofBijective _ (lo (r+1) le_rfl)).symm
    vanishes := fun j hj => by
      by_cases le : j ≤ r
      · have := low j le
        exact (lo j (by omega)).2.subsingleton
      exact hi j (by omega) }
  have ny := emFinite _ (firstFG x hn r low) r Y N
  have := C1_6.cwGenerated Y
  have := HChangeStep.simpleOfPi (f x) (N.vanishes 0 (by omega))
  obtain ⟨pc,t,⟨L⟩⟩ := fiberSequence x f
  obtain ⟨Z,_,_,z,a,hz,pz,w⟩ := HChangeStep.approximation t
  have := C1_6.cwGenerated Z
  have nz := (weak a.map w).mpr ((triangle f (f x)).1 hn ny)
  have sur (j : ℕ) : Function.Surjective (induced j g) := by
    by_cases le : j+1 ≤ r+2
    · exact (lo j le).2
    exact fun y => ⟨1,(hi j (by omega)).elim _ _⟩
  refine ⟨Z,_,_,z,hz,pz,nz,?_,?_⟩
  · intro j hj
    have := L.trivial j (lo j (by omega)).1 (sur (j+1))
    exact (HChangeStep.weakBij a w j).1.subsingleton
  · intro j hj
    have bij : Function.Bijective (L.i j) :=
      ⟨L.inject j (sur (j+1)),fun y => (L.atE j y).mpr ((hi j (by omega)).elim _ _)⟩
    exact ⟨(MulEquiv.ofBijective _ (HChangeStep.weakBij a w j)).trans
      (MulEquiv.ofBijective _ bij)⟩

def PiFinite (x : X) (n : ℕ) := Group.FG (positivePi n X x)

lemma piFG (k : ℕ) {X : Type} [TopologicalSpace X] [CWStructure X] [PathConnectedSpace X]
    (x : X) (hx : x ∈ skeleton X 0) (hn : Nice X) (r : ℕ)
    (low : ∀ j ≤ r, Subsingleton (positivePi j X x)) :
    Group.FG (positivePi (r+1+k) X x) := by
  induction k generalizing X r with
  | zero =>
    exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp (firstFG x hn r low))
  | succ k ih =>
    obtain ⟨Z,_,_,z,hz,pz,nz,l,e⟩ := connectedCover x hx hn r low
    have h := ih z hz nz (r+1) l
    change PiFinite x (r+1+k.succ)
    rw [show r+1+k.succ = r+1+1+k by omega]
    unfold PiFinite
    let a := (e (r+1+1+k) (by omega)).some
    exact Group.fg_of_surjective (f := a.toMonoidHom) a.surjective

lemma simplyFG [Generated X] [PathConnectedSpace X] (x : X) (hn : Nice X)
    (low : Subsingleton (positivePi 0 X x)) (j : ℕ) : Group.FG (positivePi j X x) := by
  cases j with
  | zero => infer_instance
  | succ j =>
    obtain ⟨Z,_,_,z,f,hz,pz,w⟩ := HChangeStep.approximation x
    have := C1_6.cwGenerated Z
    have l : ∀ i ≤ 0, Subsingleton (positivePi i Z z) := by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (HChangeStep.weakBij f w 0).1.subsingleton
    have h := piFG j z hz ((weak f.map w).mpr hn) 0 l
    change PiFinite z (0+1+j) at h
    rw [show 0+1+j = j+1 by omega] at h
    unfold PiFinite at h
    exact Group.fg_of_surjective (f := induced (j+1) f) (HChangeStep.weakBij f w _).2

open private sphereIdentityLoop_fibers from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
open private sphereT2 cubeOnto from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree

/-- Identify the iterated suspension in any universe with the ordinary sphere by
descending the identity cube along the boundary quotient. -/
lemma stageHomeo (m : ℕ) :
    Nonempty (P202Specs.SpheresDisks.sphere (m+1) ≃ₜ sphereSpectrum.{u}.stage (m+1)) := by
  obtain ⟨q,hq,hb,hf,_⟩ := sphereComparison.{0} m
  let b := sphereIdentityLoop.{u} (m+1)
  have fac : Function.FactorsThrough b.val q := by
    intro v w h
    rcases hf v w h with rfl|hv
    · rfl
    exact (GenLoop.boundary b _ ((hb _).mp hv)).trans
      (GenLoop.boundary b _ ((hb _).mp (h.symm.trans hv))).symm
  let g := hq.lift b.val fac
  have hg (v) : g (q v) = b v := DFunLike.congr_fun (hq.lift_comp b.val fac) v
  have inj : Function.Injective g := by
    intro x y
    obtain ⟨v,rfl⟩ := hq.surjective x
    obtain ⟨w,rfl⟩ := hq.surjective y
    rw [hg,hg]
    intro h
    rcases sphereIdentityLoop_fibers _ _ _ h with rfl|⟨hv,hw⟩
    · rfl
    exact ((hb _).mpr hv).trans ((hb _).mpr hw).symm
  have sur : Function.Surjective g := by
    intro x
    obtain ⟨v,hv⟩ := cubeOnto (m+1) (m+1) rfl (by omega) x
    exact ⟨q v,(hg v).trans hv⟩
  have := sphereT2.{u} (m+1)
  have : CompactSpace (Spaces.sphere (m+1)) :=
    Function.Surjective.compactSpace hq.continuous hq.surjective
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨inj,sur⟩) g.continuous⟩

open private sphereStageCW sphereStageCW_space sphereStageCW_connectivity from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

lemma stageFG (m n : ℕ) (hm : 2 ≤ m+1) :
    Group.FG (Spaces.pi (n+1) (sphereSpectrum.{u}.stage (m+1))) := by
  let Y := sphereSpectrum.{u}.stage (m+1)
  let X := P202Specs.SpheresDisks.sphere (m+1)
  let e : X ≃ₜ Y := (stageHomeo.{u} m).some
  have hc := sphereStageCW_connectivity.{u} (m+1) (by omega)
  rw [sphereStageCW_space] at hc
  have : PathConnectedSpace Y := hc.1
  have : PathConnectedSpace X := e.symm.pathConnectedSpace
  have : Subsingleton (HomotopyGroup.Pi 1 Y Y.point) := hc.2 _ le_rfl (by omega)
  have : Subsingleton (positivePi 0 Y Y.point) := MulOpposite.unop_injective.subsingleton
  let x := e.symm Y.point
  let f : PointedMap X Y x Y.point := ⟨e,e.apply_symm_apply _⟩
  have w := homeomorph_weakHomotopyEquivalence e
  have bij (i : ℕ) : Function.Bijective (induced i f) := by
    have aux {y : Y} (g : PointedMap X Y x y) (h : HPi.Spec.weakEquivalence g.map) :
        Function.Bijective (induced i g) := by
      rcases g with ⟨g,rfl⟩
      exact h.2 i x
    exact aux f w
  have gx : Generated X := by
    unfold X P202Specs.SpheresDisks.sphere
    change CompactlyGeneratedSpace (Sphere (m+1+1))
    infer_instance
  have fg : Group.FG (positivePi n X x) :=
    simplyFG x (niceSphere (m+1)) (bij 0).1.subsingleton n
  have : Group.FG (positivePi n Y Y.point) :=
    Group.fg_of_surjective (f := induced n f) (bij n).2
  let a := (MulEquiv.inv' (Spaces.pi (n+1) Y)).symm
  exact Group.fg_of_surjective (f := a.toMonoidHom) a.surjective

end IndexGeometry.TOP05.FiniteGeneration.Serre

namespace IndexGeometry.TOP05.FiniteGeneration
theorem serre : FiniteGenerationSpec.serre.{u} := by
  rintro (_|m) n hm
  · omega
  exact Serre.stageFG m n hm

theorem finite : FiniteGenerationSpec.finite.{u} := finiteOfSerre serre
theorem finiteType : FiniteGenerationSpec.finiteType.{u} := finiteTypeOfSerre serre
theorem localFinite : FiniteGenerationSpec.localFinite.{u} := localFiniteOfSerre serre
theorem converse : FiniteGenerationSpec.converse.{u} := converseOfSerre serre

open FiniteGenerationSpec TriangleSpec

/-- Form for the even Schubert filtration of paper.tex 6763–6771. The diagram
starts at zero and adjoins the cells of dimension 2n at step n. This version
uses the even stages alone and returns the original sequential stable group. -/
theorem evenFiltration (E : ConvenientSpectrum.{u}) (D : ℕ ⥤ stableCategory.{u})
    (c : Cocone D) (e : c.pt ≅ L.obj E) (hz : IsZero (D.obj 0))
    (hl : ∀ n : ℕ, Layer (2*n) (D.map (homOfLE (Nat.le_succ n))))
    (hc : ∀ j, Nonempty (IsColimit ((groups j).mapCocone c))) (j : ℤ) :
    Module.Finite ℤ (stablePi E.obj j) := by
  have stages (n : ℕ) : FG (D.obj n) := by
    induction n with
    | zero => exact ofZero hz
    | succ n ih => exact ofLayer serre (hl n) ih
  let N := j.toNat + 1
  have h := finiteLimit (D ⋙ groups j) (hc j).some N (stages N j)
    (fun n hn => layerSurj (hl n) j (by unfold N at hn; omega))
  exact finiteIso ((groups j).mapIso e ≪≫ (Triangles.πfac j).app E) h

end IndexGeometry.TOP05.FiniteGeneration
