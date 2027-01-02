import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LayerEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LocalizationFiltrationHEP

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.StrictBordismLocalization.Extension
open OrthogonalSpec ConvolutionSpec Sequential StructuredBordismSpec
open StableCones StableConesSpec Attachment
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : Submonoid ℤ}

theorem Torsion.of_surjective {E F : Spectrum.{0}} (f : E ⟶ F)
    (t : Torsion S E) (sur : ∀ j, Function.Surjective (stablePiMap f j)) :
    Torsion S F := by
  intro j x
  obtain ⟨y,rfl⟩ := sur j x
  obtain ⟨z,hz⟩ := t j y
  exact ⟨z, by rw [← map_zsmul,hz,map_zero]⟩

theorem Torsion.union {J : Type} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (D : J ⥤ ConvenientSpectrum.{0}) (c : Cocone D)
    (u : ∀ n, Nonempty (CellUnion c n)) (t : ∀ i, Torsion S (D.obj i).obj) :
    Torsion S c.pt.obj := by
  intro j x
  obtain ⟨i,y,rfl⟩ := (StableCones.unions D c u j).1 x
  obtain ⟨z,hz⟩ := t i j y
  let f := (stablePiMap (c.ι.app i).hom j).hom
  exact ⟨z,(map_zsmul f z.val y).symm.trans ((congrArg f hz).trans (map_zero f))⟩

theorem Torsion.extend {E F : ConvenientSpectrum.{0}} (f : E ⟶ F)
    (e : ∀ n, hep (f.hom.level n)) (a : Torsion S E.obj)
    (b : Torsion S (strictCofiber f.hom)) : Torsion S F.obj := by
  intro j y
  obtain ⟨v,x,hx⟩ := (ofTorsionQuotient f e b j).2 y
  obtain ⟨u,hu⟩ := a j x
  refine ⟨u*v,?_⟩
  change (u.val * v.val) • y = 0
  rw [mul_smul,← hx]
  let g := ((stableGroupFunctor j).map f).hom
  exact (map_zsmul g u.val x).symm.trans ((congrArg g hu).trans (map_zero g))

section
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (h : Coherent d s) (A : Sp.{0}) [MonObj A] [IsCommMonObj A]
    (p : ℕ) (hp : p.Prime) (G : FilteredFree d s A (LocalizationSpec.away p hp))
include h in
theorem filteredTorsionOfStrict (r : ℕ)
    (t : Torsion (LocalizationSpec.away p hp)
      (strictCofiber (restriction.map (G.step r)).hom)) :
    Torsion (LocalizationSpec.away p hp)
      (convenientMappingCofiber (restriction.map (G.step r))).obj := by
  intro j
  let f := restriction.map (G.step r)
  haveI := reflectionIso f
  haveI := coneToStrict_equivalence f (filteredHEP d s h A p hp G r) j
  exact torsionIso ((asIso (stablePiMap (coneToStrict f.hom) j)).symm ≪≫
    (stablePiFunctor j).mapIso (asIso (reflection f))) (t j)
end

namespace Letter
variable (q : ℕ)

def collapse : BasedMap (Y q) (mappingCone (degMap q)) := by
  let f : Raw → mappingCone (degMap q) :=
    Sum.elim (coneCylinder (degMap q)) (coneInclusion (degMap q))
  have hf : Continuous f := continuous_sum_dom.mpr
    ⟨(coneCylinder _).continuous,(coneInclusion _).hom.continuous⟩
  refine ⟨⟨Quot.lift f ?_,continuous_quot_lift _ hf⟩,rfl⟩
  intro a b h
  cases h with
  | glue x => exact coneCylinder_zero _ _
  | base t => exact coneCylinder_point _ _

def forward : BasedMap (quotientSpace (track q 1)) (mappingCone (degMap q)) := by
  refine ⟨⟨Quot.lift (collapse q) ?_,continuous_quot_lift _ (collapse q).hom.continuous⟩,rfl⟩
  rintro _ _ ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  exact (coneCylinder_one (degMap q) x).trans (coneCylinder_one (degMap q) y).symm

def backward : BasedMap (mappingCone (degMap q)) (quotientSpace (track q 1)) := by
  let π : Y q → quotientSpace (track q 1) := Quot.mk _
  have cπ : Continuous π := continuous_quot_mk
  let f : K ⊕ (I × K) → quotientSpace (track q 1) :=
    Sum.elim (fun x => π (tip q x)) (fun u => π (track q u.1 u.2))
  have hf : Continuous f := continuous_sum_dom.mpr
    ⟨cπ.comp (tip q).hom.continuous,cπ.comp (continuous_quot_mk.comp continuous_inl)⟩
  refine ⟨⟨Quot.lift f ?_,continuous_quot_lift _ hf⟩,rfl⟩
  intro a b h
  cases h with
  | bottom x => exact congrArg π (Quot.sound (Rel.glue x))
  | top x => exact Quot.sound ⟨⟨x,rfl⟩,⟨K.point,(track q 1).point_eq⟩⟩
  | base t => exact congrArg π (Quot.sound (Rel.base t))

def homeo : quotientSpace (track q 1) ≃ₜ mappingCone (degMap q) where
  toFun := forward q
  invFun := backward q
  left_inv := by
    rintro ⟨⟨x⟩⟩
    cases x <;> rfl
  right_inv := by
    rintro ⟨x⟩
    cases x <;> rfl
  continuous_toFun := (forward q).hom.continuous
  continuous_invFun := (backward q).hom.continuous
end Letter

namespace Letter
open Topology
open JointGeometry.RelativeExcision.SuspensionPairs (suspension_t2)
abbrev B := based (ULift.{0} Bool) (ULift.up false)
def arc (u : I) : K := suspMk B u (ULift.up true)
lemma arc_cont : Continuous arc :=
  (continuous_suspMk B).comp (continuous_id.prodMk continuous_const)
variable (q : ℕ) (X : BasedSpace.{0})

private lemma compact_prod_test {U V W Z : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] [TopologicalSpace Z] [CompactSpace U] [T2Space V]
    {f : U → V} (hf : IsQuotientMap f) {g : W × V → Z}
    (c : Continuous (fun p : W × U => g (p.1,f p.2))) : Continuous g := by
  have h := (isProperMap_id (X := W)).prodMap hf.continuous.isProperMap
  exact (h.isClosedMap.isQuotientMap h.continuous
    (Function.Surjective.prodMap Function.surjective_id hf.surjective)).continuous_iff.mpr c

def mer (x : X) := fromLoop (Moore.meridian X x)

lemma mer_cont : Continuous (fun p : X × K => mer X p.1 p.2) := by
  let : T2Space B := inferInstanceAs (T2Space (ULift.{0} Bool))
  let : CompactSpace B := inferInstanceAs (CompactSpace (ULift.{0} Bool))
  let : T2Space K := suspension_t2 B
  let : DiscreteTopology B := inferInstanceAs (DiscreteTopology (ULift.{0} Bool))
  apply compact_prod_test (V := K) (f := fun p : I × B => suspMk B p.1 p.2) isQuotientMap_quot_mk
  suffices h : Continuous (fun p : (X × I) × B => mer X p.1.1 (suspMk B p.1.2 p.2)) from
    h.comp (Homeomorph.prodAssoc X I B).symm.continuous
  apply continuous_prod_of_discrete_right.mpr
  rintro ⟨b⟩
  cases b
  · exact continuous_const
  · exact (continuous_suspMk X).comp continuous_swap

abbrev Cn := mappingCone (Moore.scale X q)

def pack (x : X) : Y q → Cn q X :=
  Quot.lift (Sum.elim (fun p => coneCylinder (Moore.scale X q) (p.1,mer X x p.2))
    (fun k => coneInclusion (Moore.scale X q) (mer X x k))) (by
      intro a b r
      cases r with
      | glue k =>
        refine (coneCylinder_zero _ _).trans ?_
        exact congrArg (coneInclusion (Moore.scale X q)).hom
          (congrArg (fun f : BasedMap K (suspension X) => f k) (Moore.scale_degree X x q))
      | base t =>
        change coneCylinder (Moore.scale X q) (t,mer X x K.point) =
          coneInclusion (Moore.scale X q) (mer X x K.point)
        rw [BasedMap.point_eq,coneCylinder_point]
        rfl)

lemma pack_cont : Continuous (fun p : X × Y q => pack q X p.1 p.2) := by
  let : T2Space (Y q) := (cylinderTopology q).2.1
  let : CompactSpace B := inferInstanceAs (CompactSpace (ULift.{0} Bool))
  let : CompactSpace K := by
    change CompactSpace (suspension B)
    exact isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
  apply compact_prod_test (V := Y q) (f := Quot.mk (Rel q)) isQuotientMap_quot_mk
  have h : Continuous (fun p : X × I × K =>
      coneCylinder (Moore.scale X q) (p.2.1,mer X p.1 p.2.2)) :=
    (coneCylinder _).continuous.comp (continuous_snd.fst.prodMk
      ((mer_cont X).comp (continuous_fst.prodMk continuous_snd.snd)))
  have k := (coneInclusion (Moore.scale X q)).hom.continuous.comp (mer_cont X)
  exact ((continuous_sumElim.2 ⟨h,k⟩).comp
    Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨x,a|b⟩ <;> rfl)

def dead (p : X × Y q) := p.1 = X.point ∨ p.2 ∈ Set.range (track q 1).hom
def reduced := based (Quot (collapseRel (dead q X))) (Quot.mk _ (X.point,(Y q).point))
def mk (x : X) (y : Y q) : reduced q X := Quot.mk _ (x,y)
lemma kill {x : X} {y : Y q} (h : dead q X (x,y)) :
    mk q X x y = (reduced q X).point := Quot.sound ⟨h,Or.inl rfl⟩

lemma mer_zero (k : K) : mer X X.point k = (suspension X).point := by
  refine Quot.inductionOn k ?_
  rintro ⟨t,⟨b⟩⟩
  cases b
  · rfl
  · exact suspMk_eq_point (t := t) (Or.inr (Or.inr rfl))

lemma pack_dead (p : X × Y q) (h : dead q X p) : pack q X p.1 p.2 = (Cn q X).point := by
  rcases p with ⟨x,y⟩
  change x = X.point ∨ y ∈ Set.range (track q 1).hom at h
  rcases h with rfl|⟨k,rfl⟩
  · refine Quot.inductionOn y ?_
    rintro (⟨⟨t,k⟩⟩|⟨k⟩)
    · change coneCylinder (Moore.scale X q) (t,mer X X.point k) = _
      rw [mer_zero,coneCylinder_point]
    · change coneInclusion (Moore.scale X q) (mer X X.point k) = _
      rw [mer_zero,BasedMap.point_eq]
  · exact coneCylinder_one (Moore.scale X q) (mer X x k)

def toCone : BasedMap (reduced q X) (Cn q X) :=
  ⟨⟨Quot.lift (fun p : X × Y q => pack q X p.1 p.2)
    (fun a b h => (pack_dead q X a h.1).trans (pack_dead q X b h.2).symm),
    continuous_quot_lift _ (pack_cont q X)⟩,pack_dead q X (X.point,(Y q).point) (Or.inl rfl)⟩

lemma arc_end (t : I) (h : t = 0 ∨ t = 1) : arc t = K.point :=
  suspMk_eq_point (h.imp_right Or.inl)

lemma kill_base (x : X) : mk q X x (Y q).point = (reduced q X).point :=
  kill q X (Or.inr ⟨K.point,(track q 1).point_eq⟩)

def onCircle (g : BasedMap K (Y q)) : BasedMap (suspension X) (reduced q X) :=
  suspDesc ⟨fun p => mk q X p.2 (g (arc p.1)),continuous_quot_mk.comp
    (continuous_snd.prodMk (g.hom.continuous.comp (arc_cont.comp continuous_fst)))⟩ (by
      rintro ⟨t,x⟩ h
      change mk q X x (g (arc t)) = _
      rcases or_assoc.mpr h with e|e
      · rw [arc_end t e,g.point_eq,kill_base]
      · exact kill q X (Or.inl e))

def onTrack : C(I × suspension X,reduced q X) := by
  let f : C(I × I × X,reduced q X) :=
    ⟨fun p => mk q X p.2.2 (track q p.1 (arc p.2.1)),continuous_quot_mk.comp
      (continuous_snd.snd.prodMk (continuous_quot_mk.comp (continuous_inl.comp
        (continuous_fst.prodMk (arc_cont.comp continuous_snd.fst)))))⟩
  refine liftInterval f ?_
  intro t a b r
  exact congrArg (onCircle q X (track q t)).hom (Quot.sound r)

lemma onCircle_mer (g : BasedMap K (Y q)) (x : X) (k : K) :
    onCircle q X g (mer X x k) = mk q X x (g k) := by
  refine Quot.inductionOn k ?_
  rintro ⟨t,⟨b⟩⟩
  cases b
  · have h : suspMk B t (ULift.up false) = K.point := suspMk_eq_point (Or.inr (Or.inr rfl))
    change onCircle q X g (suspension X).point = mk q X x (g (suspMk B t (ULift.up false)))
    rw [BasedMap.point_eq,h,g.point_eq,kill_base]
  · rfl

def fromCone : BasedMap (Cn q X) (reduced q X) := by
  let f : suspension X ⊕ (I × suspension X) → reduced q X :=
    Sum.elim (onCircle q X (tip q)) (onTrack q X)
  have c : Continuous f := continuous_sum_dom.mpr
    ⟨(onCircle q X (tip q)).hom.continuous,(onTrack q X).continuous⟩
  refine ⟨⟨Quot.lift f ?_,continuous_quot_lift _ c⟩,(onCircle q X (tip q)).point_eq⟩
  intro a b r
  cases r with
  | bottom z =>
    refine Quot.inductionOn z ?_
    rintro ⟨u,x⟩
    have e : Moore.scale X q (suspMk X u x) = mer X x (degMap q (arc u)) :=
      congrArg (fun g : BasedMap K (suspension X) => g (arc u)) (Moore.scale_degree X x q)
    change mk q X x (track q 0 (arc u)) = onCircle q X (tip q) (Moore.scale X q (suspMk X u x))
    rw [e,onCircle_mer]
    exact congrArg (mk q X x) (Quot.sound (Rel.glue _))
  | top z =>
    refine Quot.inductionOn z ?_
    rintro ⟨u,x⟩
    exact (kill q X (x := x) (y := track q 1 (arc u)) (Or.inr ⟨arc u,rfl⟩)).trans
      (onCircle q X (tip q)).point_eq.symm
  | base t => exact (onCircle q X (track q t)).point_eq.trans (onCircle q X (tip q)).point_eq.symm

lemma unpack (x : X) (y : Y q) : fromCone q X (pack q X x y) = mk q X x y := by
  refine Quot.inductionOn y ?_
  rintro (⟨⟨t,k⟩⟩|⟨k⟩)
  · exact onCircle_mer q X (track q t) x k
  · exact onCircle_mer q X (tip q) x k

lemma from_to (z : reduced q X) : fromCone q X (toCone q X z) = z := by
  refine Quot.inductionOn z ?_
  rintro ⟨x,y⟩
  exact unpack q X x y

lemma to_from (z : Cn q X) : toCone q X (fromCone q X z) = z := by
  refine Quot.inductionOn z ?_
  rintro (⟨⟨⟨t,x⟩⟩⟩|⟨⟨u,⟨⟨t,x⟩⟩⟩⟩) <;> rfl

variable (E : Spectrum.{0})
abbrev cone := mappingCofiber (Moore.degreeMap E q)

/-- One ordered letter with the attaching edge collapsed, with arbitrary
remaining spectrum E. Transport the bonding maps along the level homeomorphisms. -/
def tensor : Spectrum.{0} where
  stage n := reduced q (E.stage n)
  structureMap n := (fromCone q (E.stage (n+1))).comp
    (((cone q E).structureMap n).comp (suspMap (toCone q (E.stage n))))

lemma tensor_mk (n : ℕ) (t : I) (x : E.stage n) (y : Y q) :
    (tensor q E).structureMap n (suspMk _ t (mk q _ x y)) =
      mk q _ (E.structureMap n (suspMk _ t x)) y := by
  rw [← unpack q (E.stage (n+1)) _ y]
  apply congrArg (fromCone q (E.stage (n+1))).hom
  refine Quot.inductionOn y ?_
  rintro (⟨⟨u,k⟩⟩|⟨k⟩)
  · refine Quot.inductionOn k ?_
    rintro ⟨v,⟨b⟩⟩
    cases b
    · have e : suspMk B v (ULift.up false) = K.point := suspMk_eq_point (Or.inr (Or.inr rfl))
      change (cone q E).structureMap n (suspMk _ t (pack q _ x (track q u (suspMk B v (ULift.up false))))) =
        pack q _ (E.structureMap n (suspMk _ t x)) (track q u (suspMk B v (ULift.up false)))
      rw [e,BasedMap.point_eq]
      have h (Z : BasedSpace.{0}) (z : Z) : pack q Z z (Y q).point = (Cn q Z).point :=
        pack_dead q Z (z,(Y q).point) (Or.inr ⟨K.point,(track q 1).point_eq⟩)
      rw [h,h]
      change (cone q E).structureMap n (suspMk _ t ((cone q E).stage n).point) = ((cone q E).stage (n+1)).point
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)),BasedMap.point_eq]
    · rfl
  · refine Quot.inductionOn k ?_
    rintro ⟨v,⟨b⟩⟩
    cases b
    · change (cone q E).structureMap n (suspMk _ t (cone q E |>.stage n).point) =
        ((cone q E).stage (n+1)).point
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)),BasedMap.point_eq]
    · rfl

def tensorIso : tensor q E ≅ cone q E where
  hom := {
    level := fun n => toCone q (E.stage n)
    commute := by
      intro n t x
      exact to_from q (E.stage (n+1))
        ((cone q E).structureMap n (suspMk _ t (toCone q (E.stage n) x))) }
  inv := {
    level := fun n => fromCone q (E.stage n)
    commute := by
      intro n t x
      change fromCone q _ ((cone q E).structureMap n (suspMk _ t x)) =
        fromCone q _ ((cone q E).structureMap n
          (suspMk _ t (toCone q (E.stage n) (fromCone q (E.stage n) x))))
      rw [to_from] }
  hom_inv_id := SpectrumMap.ext fun n => from_to q (E.stage n)
  inv_hom_id := SpectrumMap.ext fun n => to_from q (E.stage n)

theorem tensor_torsion (hq : (q : ℤ) ∈ S) : Torsion S (tensor q E) := by
  intro j
  exact torsionIso ((stablePiFunctor j).mapIso (tensorIso q E).symm) (Moore.torsion E hq j)

end Letter

namespace Factor
open IndexGeometry.TOP05.Convolution (pairing postPair jext sUnit ofReal joinZero)
open scoped MonObj
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    (h : Coherent d s) {A : Sp.{0}} [MonObj A] (M : Model s A S)
    {a b n : ℕ}
abbrev prod (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)) (R : Sp.{0}) [MonObj R] :=
  postPair (pairing (d R R)) (show Map _ _ from MonObj.mul (X := R))

include h
lemma swap (R : Sp.{0}) [MonObj R] [IsCommMonObj R] (a b : ℕ) :
    ∃ i : J (b+a) (a+b), ∀ x y,
      (prod d R).pair a b x y = R.val.act i ((prod d R).pair b a y x) := by
  obtain ⟨i,_,hi⟩ := h.2.2.2.2.1 a b
  refine ⟨i,fun x y => ?_⟩
  let m : Map (R ⊗ R) R := μ[R]
  change m.level _ ((d R R).p a b x y) = R.val.act i (m.level _ ((d R R).p b a y x))
  rw [← m.natural,← hi]
  change _ = (show Map _ _ from (β_ R R).hom ≫ MonObj.mul).level _ _
  rw [IsCommMonObj.mul_comm]

lemma assoc (R : Sp.{0}) [MonObj R] (a b c : ℕ) :
    ∃ i : J (a+(b+c)) (a+b+c), i = Convolution.re a b c ∧ ∀ x y z,
      (prod d R).pair _ c ((prod d R).pair a b x y) z =
      R.val.act i ((prod d R).pair a _ x ((prod d R).pair b c y z)) := by
  obtain ⟨i,hr,hi⟩ := h.2.2.2.1 a b c
  have ei : i = Convolution.re a b c := by
    apply jext
    intro w
    obtain ⟨x,w,rfl⟩ := Convolution.decomp w
    obtain ⟨y,z,rfl⟩ := Convolution.decomp w
    exact ⟨_,ofReal (hr x y z),Convolution.sRe x y z⟩
  refine ⟨i,ei,fun x y z => ?_⟩
  let m : Map (R ⊗ R) R := μ[R]
  have e := MonObj.mul_assoc R
  rw [← tensorHom_id,← id_tensorHom] at e
  have eq := congrArg (fun f : (R ⊗ R) ⊗ R ⟶ R =>
    (show Map _ _ from f).level _ ((d _ R).p _ c ((d R R).p a b x y) z)) e
  let l : Map ((R ⊗ R) ⊗ R) (R ⊗ R) := μ[R] ⊗ₘ 𝟙 R
  let r : Map (R ⊗ R ⊗ R) (R ⊗ R) := 𝟙 R ⊗ₘ μ[R]
  change m.level _ (l.level _ ((d _ R).p _ c ((d R R).p a b x y) z)) =
    m.level _ (r.level _ ((show Map _ _ from (α_ R R R).hom).level _
      ((d _ R).p _ c ((d R R).p a b x y) z))) at eq
  rw [hi,r.natural,m.natural] at eq
  have el := h.2.2.1 _ _ _ _ m (show Map R R from 𝟙 R) _ c ((d R R).p a b x y) z
  have er := h.2.2.1 _ _ _ _ (show Map R R from 𝟙 R) m a _ x ((d R R).p b c y z)
  unfold l r at eq
  rw [el,er] at eq
  exact eq

lemma right (R : Sp.{0}) [MonObj R] (a : ℕ) (x : R.val.level a) :
    (prod d R).pair a 0 x (generator s R) = x := by
  obtain ⟨_,r,hr,hu⟩ := h.2.2.2.2.2.1 a
  have H := h.2.2.1 R _ R R (show Map R R from 𝟙 R) (show Map _ _ from η[R])
    a 0 x (s 0 ⟨unit 0⟩)
  refine (congrArg ((show Map _ _ from μ[R]).level a).hom H.symm).trans ?_
  change (show Map _ _ from (𝟙 R ⊗ₘ η[R]) ≫ μ[R]).level _
    ((d R _).p a 0 x (s 0 ⟨unit 0⟩)) = x
  rw [id_tensorHom,MonObj.mul_one,(hu R x).2]
  refine Eq.trans (congrArg (fun j : J a a => R.val.act j x) ?_) (R.property.identity a x)
  apply jext
  intro v
  have ev := ofReal (hr v).2
  rw [show joinV v (0 : V 0) = v from joinZero _ _] at ev
  exact ⟨_,ev,sUnit _⟩

omit h in
def HasLetter (w : Word A S n) (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)) :=
  ∃ (q : ℕ) (hq : (q : ℤ) ∈ S) (y : Y q) (m : ℕ) (v : Word A S m) (i : J (1+m) n),
    weight v + 1 = weight w ∧ interpret d M w =
      M.X.val.act i ((prod d M.X).pair 1 m (M.attach q hq y) (interpret d M v))

lemma mul_left (u : Word A S a) (v : Word A S b) (hu : HasLetter M u d) :
    HasLetter M (.mul u v) d := by
  obtain ⟨q,hq,y,m,w,i,hw,e⟩ := hu
  obtain ⟨j,_,hj⟩ := assoc h M.X 1 m b
  refine ⟨q,hq,y,m+b,.mul w v,compose (directSum i (unit b)) j,?_,?_⟩
  · change weight w + weight v + 1 = weight u + weight v
    omega
  let P := prod d M.X
  change P.pair a b (interpret d M u) (interpret d M v) = _
  have H := P.nat i (unit b) (P.pair 1 m (M.attach q hq y) (interpret d M w)) (interpret d M v)
  rw [M.X.property.identity] at H
  rw [e,H,hj,M.X.property.composition]
  rfl

lemma splitWord (w : Word A S n) (hw : 0 < weight w) : HasLetter M w d := by
  induction w with
  | old x => exact False.elim (Nat.lt_irrefl 0 hw)
  | letter q hq y =>
    refine ⟨q,hq,y,0,.old (generator s A),unit 1,rfl,?_⟩
    have e : interpret d M (.old (generator s A)) = generator s M.X :=
      congrArg (fun f : 𝟙_ Sp.{0} ⟶ M.X => (show Map _ _ from f).level 0
        (s 0 ⟨unit 0⟩)) (IsMonHom.one_hom M.k)
    rw [M.X.property.identity,e,right h]
    rfl
  | move i w ih =>
    obtain ⟨q,hq,y,m,v,j,hv,e⟩ := ih hw
    refine ⟨q,hq,y,m,v,compose i j,hv,?_⟩
    rw [interpret,e,M.X.property.composition]
  | @mul a b u v iu iv =>
    by_cases hu : 0 < weight u
    · exact mul_left h M u v (iu hu)
    change 0 < weight u + weight v at hw
    obtain ⟨q,hq,y,m,w,i,hw',e⟩ := mul_left h M v u (iv (by omega))
    obtain ⟨j,hj⟩ := swap h M.X a b
    refine ⟨q,hq,y,m,w,compose j i,by simpa only [weight,add_comm (weight u)] using hw',?_⟩
    change (prod d M.X).pair a b (interpret d M u) (interpret d M v) = _
    rw [hj,M.X.property.composition,← e]
    rfl

omit h
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open Topology
variable (G : FilteredFree d s A S) (r : ℕ) {m q : ℕ}
    (hq : (q : ℤ) ∈ S) (i : J (1+m) n)

def insert (x : stageAt G r m) (y : Y q) : G.model.X.val.level n :=
  G.model.X.val.act i ((prod d G.model.X).pair 1 m
    (G.model.attach q hq y) (embed G r m x))

lemma insert_mem (x : stageAt G r m) (y : Y q) :
    insert G r hq i x y ∈ Set.range (embed G (r+1) n) := by
  obtain ⟨w,hw,e⟩ := (G.image r m _).mp ⟨x,rfl⟩
  apply (G.image (r+1) n _).mpr
  refine ⟨.move i (.mul (.letter q hq y) w),?_,?_⟩
  · change 1 + weight w ≤ r+1
    omega
  · unfold insert
    rw [← e]
    rfl

lemma insert_dead (x : stageAt G r m) (y : Y q)
    (hy : Letter.dead q (stageAt G r m) (x,y)) :
    insert G r hq i x y ∈ Set.range (embed G r n) := by
  rcases show x = (stageAt G r m).point ∨ y ∈ Set.range (track q 1).hom from hy with rfl|⟨k,rfl⟩
  · unfold insert
    rw [BasedMap.point_eq,Pairing.right,G.model.X.property.based]
    exact ⟨_,(embed G r n).point_eq⟩
  obtain ⟨w,hw,e⟩ := (G.image r m _).mp ⟨x,rfl⟩
  apply (G.image r n _).mpr
  refine ⟨.move i (.mul (.old (unitCircle s A k)) w),?_,?_⟩
  · change 0 + weight w ≤ r
    omega
  · have edge := congrArg (fun f : BasedMap K (G.model.X.val.level 1) => f k) (G.model.edge q hq)
    change G.model.attach q hq (track q 1 k) = _ at edge
    unfold insert
    rw [edge,← e]
    rfl

abbrev layer (n : ℕ) := quotientSpace (up G r n)
def project (x : G.model.X.val.level n) : layer G r n :=
  Quot.mk _ (retract G (r+1) n x)

lemma project_old {x : G.model.X.val.level n} (hx : x ∈ Set.range (embed G r n)) :
    project G r x = (layer G r n).point := by
  obtain ⟨y,rfl⟩ := hx
  unfold project
  rw [← embed_up,retract_embed]
  exact Quot.sound ⟨⟨y,rfl⟩,⟨_,(up G r n).point_eq⟩⟩

lemma insert_cont : Continuous (fun z : stageAt G r m × Y q =>
    project G r (insert G r hq i z.1 z.2)) := by
  let : CompactSpace (Y q) := (cylinderTopology q).1
  let : T2Space (Y q) := (cylinderTopology q).2.1
  have := ((G.F r).property.convenient m).1
  have := LevelModel.compactLeft (Y q) (stageAt G r m)
  have hc : Continuous (fun z : Y q × stageAt G r m => insert G r hq i z.2 z.1) := by
    apply (PushoutProduct.actMap G.model.X i).hom.continuous.comp
    exact ((prod d G.model.X).cont 1 m).comp (@intoK.{0} (Y q × stageAt G r m) (G.model.X.val.level 1 × G.model.X.val.level m) _
      instTopologicalSpaceProd _ _ (((G.model.attach q hq).hom.continuous.comp continuous_fst).prodMk
        ((embed G r m).hom.continuous.comp continuous_snd)))
  have hc' := retract_cont G (r+1) hc (fun z => insert_mem G r hq i z.2 z.1)
  exact continuous_quot_mk.comp (hc'.comp continuous_swap)

/-- Insertion of one distinguished letter into the actual layer. -/
def chart : BasedMap (Letter.reduced q (stageAt G r m)) (layer G r n) := by
  let f := fun z : stageAt G r m × Y q => project G r (insert G r hq i z.1 z.2)
  have hf (z) (hz : Letter.dead q (stageAt G r m) z) : f z = (layer G r n).point :=
    project_old G r (insert_dead G r hq i z.1 z.2 hz)
  exact ⟨⟨Quot.lift f (fun a b e => (hf a e.1).trans (hf b e.2).symm),
    continuous_quot_lift _ (insert_cont G r hq i)⟩,hf ((stageAt G r m).point,(Y q).point) (Or.inl rfl)⟩

include h in
theorem cover (z : layer G r n) (hz : z ≠ (layer G r n).point) :
    ∃ (q : ℕ) (hq : (q : ℤ) ∈ S) (m : ℕ) (i : J (1+m) n)
      (x : stageAt G r m) (y : Y q),
      chart G r hq i (Letter.mk q _ x y) = z := by
  obtain ⟨u⟩ := z
  obtain ⟨w,hw,e⟩ := (G.image (r+1) n _).mp ⟨u,rfl⟩
  have ep : project G r (interpret d G.model w) = (Quot.mk _ u : layer G r n) := by
    unfold project
    rw [e,retract_embed]
  have pos : 0 < weight w := by
    by_contra! he
    exact hz (ep.symm.trans (project_old G r ((G.image r n _).mpr
      ⟨w,he.trans (Nat.zero_le r),rfl⟩)))
  obtain ⟨q,hq,y,m,v,i,hv,ev⟩ := splitWord h G.model w pos
  obtain ⟨x,hx⟩ := (G.image r m _).mpr (show ∃ v' : Word A S m, weight v' ≤ r ∧
    interpret d G.model v' = interpret d G.model v from ⟨v,by omega,rfl⟩)
  refine ⟨q,hq,m,i,x,y,Eq.trans ?_ ep⟩
  change project G r (insert G r hq i x y) = _
  unfold insert embed
  rw [hx,ev]

def oldLevel (m : ℕ) : Spaces.Objects.{0} :=
  ⟨stageAt G r m,(G.F r).property.convenient m⟩
abbrev coeff (m : ℕ) := Enriched.F (oldLevel G r m) (1+m)

def liftLetter (m : ℕ) (y : Y q) :
    BasedMap (oldLevel G r m).val (stageAt G (r+1) (1+m)) := by
  let j := unit (1+m)
  let f := fun x : stageAt G r m => insert G r hq j x y
  have := ((G.F r).property.convenient m).1
  have c : Continuous f := by
    apply (PushoutProduct.actMap G.model.X j).hom.continuous.comp
    exact ((prod d G.model.X).cont 1 m).comp (@intoK.{0} (stageAt G r m)
      (G.model.X.val.level 1 × G.model.X.val.level m) _ instTopologicalSpaceProd _ _
      ((continuous_const (y := G.model.attach q hq y)).prodMk (embed G r m).hom.continuous))
  have : UCompactlyGeneratedSpace.{0} (oldLevel G r m).val := (oldLevel G r m).property.1
  refine ⟨⟨_,retract_cont G (r+1) c (fun x => insert_mem G r hq j x y)⟩,?_⟩
  apply G.injective (r+1) (1+m)
  exact (embed_retract G (r+1) (insert_mem G r hq j (stageAt G r m).point y)).trans (by
    unfold insert
    rw [BasedMap.point_eq,Pairing.right,G.model.X.property.based,BasedMap.point_eq])

def lifted (m : ℕ) (y : Y q) : Map (coeff G r m) (G.F (r+1)) :=
  Enriched.freeLift (X := G.F (r+1)) (a := 1+m) (liftLetter G r hq m y)

lemma lifted_cell (x : stageAt G r m) (y : Y q) :
    (lifted G r hq m y).level n (Enriched.cell (oldLevel G r m) i x) =
      retract G (r+1) n (insert G r hq i x y) := by
  apply G.injective (r+1) n
  change embed G (r+1) n ((G.F (r+1)).val.act i
    (retract G (r+1) _ (insert G r hq (unit (1+m)) x y))) = _
  unfold embed
  rw [Map.natural]
  change G.model.X.val.act i (embed G (r+1) _ _) = embed G (r+1) n _
  rw [embed_retract G _ (insert_mem G r hq _ x y),embed_retract G _ (insert_mem G r hq _ x y)]
  unfold insert
  rw [G.model.X.property.identity]

def piece (m : ℕ) (n : ℕ) (z : (coeff G r m).val.level n) (y : Y q) : layer G r n :=
  Quot.mk _ ((lifted G r hq m y).level n z)

lemma piece_cell (x : stageAt G r m) (y : Y q) :
    piece G r hq m n (Enriched.cell (oldLevel G r m) i x) y =
      chart G r hq i (Letter.mk q _ x y) :=
  congrArg (fun u : stageAt G (r+1) n => (Quot.mk _ u : layer G r n)) (lifted_cell G r hq i x y)

lemma piece_cont (m n : ℕ) : Continuous (fun z : (coeff G r m).val.level n × Y q =>
    piece G r hq m n z.1 z.2) := by
  let : CompactSpace (Y q) := (cylinderTopology q).1
  let : T2Space (Y q) := (cylinderTopology q).2.1
  apply (Enriched.cellQ (a := 1+m) (b := n) (oldLevel G r m)).continuous_lift_prod_left
  have := ((G.F r).property.convenient m).1
  have := LevelModel.compactLeft (Y q) (stageAt G r m)
  have := LevelModel.compactLeft (J (1+m) n) (Y q × stageAt G r m)
  have c : Continuous (fun z : Y q × stageAt G r m =>
      (prod d G.model.X).pair 1 m (G.model.attach q hq z.1) (embed G r m z.2)) :=
    ((prod d G.model.X).cont 1 m).comp (@intoK.{0} _ (G.model.X.val.level 1 × G.model.X.val.level m)
      _ instTopologicalSpaceProd _ _ (((G.model.attach q hq).hom.continuous.comp continuous_fst).prodMk
      ((embed G r m).hom.continuous.comp continuous_snd)))
  have a : Continuous (fun z : J (1+m) n × Y q × stageAt G r m =>
      insert G r hq z.1 z.2.2 z.2.1) :=
    (G.model.X.property.continuous _ _).comp (continuous_fst.prodMk (c.comp continuous_snd))
  have b := retract_cont G (r+1) a (fun z => insert_mem G r hq z.1 z.2.2 z.2.1)
  have e : Continuous (fun z : (J (1+m) n × stageAt G r m) × Y q => (z.1.1,z.2,z.1.2)) :=
    continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)
  refine (show Continuous (fun z : (J (1+m) n × stageAt G r m) × Y q =>
    project G r (insert G r hq z.1.1 z.1.2 z.2)) from continuous_quot_mk.comp (b.comp e)).congr ?_
  rintro ⟨⟨j,x⟩,y⟩
  exact (piece_cell G r hq j x y).symm

abbrev source (q m : ℕ) := Letter.tensor q (restrict (coeff G r m)).obj
abbrev target := strictCofiber (restriction.map (G.step r)).hom

lemma piece_dead (m n : ℕ) (z : (coeff G r m).val.level n × Y q)
    (hz : Letter.dead q ((coeff G r m).val.level n) z) :
    piece G r hq m n z.1 z.2 = (layer G r n).point := by
  rcases z with ⟨x,y⟩
  rcases show x = ((coeff G r m).val.level n).point ∨ y ∈ Set.range (track q 1).hom from hz with e|e
  · subst x
    exact congrArg (fun u : stageAt G (r+1) n => (Quot.mk _ u : layer G r n))
      ((lifted G r hq m y).level n).point_eq
  obtain ⟨⟨j,v⟩,rfl⟩ := (Enriched.cellQ (a := 1+m) (b := n) (oldLevel G r m)).surjective x
  exact (piece_cell G r hq j v y).trans (project_old G r (insert_dead G r hq j v y (Or.inr e)))

def pieceLevel (m n : ℕ) :
    BasedMap ((source G r q m).stage n) ((target G r).stage n) := by
  let f := fun z : (coeff G r m).val.level n × Y q => piece G r hq m n z.1 z.2
  have h := piece_dead G r hq m n
  exact ⟨⟨Quot.lift f (fun a b e => (h a e.1).trans (h b e.2).symm),
    continuous_quot_lift _ (piece_cont G r hq m n)⟩,
    h (((coeff G r m).val.level n).point,(Y q).point) (Or.inl rfl)⟩

def pieceMap (m : ℕ) : source G r q m ⟶ target G r where
  level := pieceLevel G r hq m
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro ⟨x,y⟩
    let E := (restrict (coeff G r m)).obj
    change pieceLevel G r hq m (n+1) ((Letter.tensor q E).structureMap n
      (suspMk _ t (Letter.mk q (E.stage n) x y))) = _
    rw [Letter.tensor_mk]
    exact congrArg (fun u : stageAt G (r+1) (n+1) => (Quot.mk _ u : layer G r (n+1)))
      ((lifted G r hq m y).natural (circle n t) x)

include h in
theorem piece_cover (z : (target G r).stage n) (hz : z ≠ ((target G r).stage n).point) :
    ∃ (q : ℕ) (hq : (q : ℤ) ∈ S) (m : ℕ) (x : (source G r q m).stage n),
      (pieceMap G r hq m).level n x = z := by
  obtain ⟨q,hq,m,i,x,y,e⟩ := cover h G r z hz
  exact ⟨q,hq,m,Letter.mk q _ (Enriched.cell (oldLevel G r m) i x) y,
    (piece_cell G r hq i x y).trans e⟩

theorem piece_torsion (m : ℕ) (j : ℤ) (x : stablePi (source G r q m) j) :
    ∃ z : S, z.val • stablePiMap (pieceMap G r hq m) j x = 0 := by
  obtain ⟨z,hz⟩ := Letter.tensor_torsion q (restrict (coeff G r m)).obj hq j x
  let f := (stablePiMap (pieceMap G r hq m) j).hom
  exact ⟨z,(map_zsmul f z.val x).symm.trans ((congrArg f hz).trans (map_zero f))⟩
end Factor

open JointGeometry.StableWedges
open private rawWedgePiComparison rawWedgePiComparison_surjective rawWedgeDesc from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges
open private eq_collapse isClosed_point from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem Torsion.wedges {ι : Type} (E : ι → Spectrum.{0})
    (sep : ∀ i n, T1Space ((E i).stage n)) (t : ∀ i, Torsion S (E i)) :
    Torsion S (wedge E) := by
  classical
  intro j x
  obtain ⟨a,rfl⟩ := rawWedgePiComparison_surjective E sep j x
  induction a using DirectSum.induction_on with
  | zero => exact ⟨1,by rw [map_zero,smul_zero]⟩
  | of i x =>
    obtain ⟨z,hz⟩ := t i j x
    refine ⟨z,?_⟩
    rw [rawWedgePiComparison,DirectSum.toAddMonoid_of]
    let f := (stablePiMap (wedgeSummand E i) j).hom
    exact (map_zsmul f z.val x).symm.trans ((congrArg f hz).trans (map_zero f))
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    refine ⟨u*v,?_⟩
    rw [map_add,smul_add,Submonoid.coe_mul,mul_smul,smul_comm,hu,smul_zero,
      mul_smul,hv,smul_zero,zero_add]

open Topology in
theorem Letter.reduced_t1 (q : ℕ) (X : BasedSpace.{0}) [T1Space X] :
    T1Space (reduced q X) := by
  let : T2Space (Y q) := (cylinderTopology q).2.1
  have hd : IsClosed {p | dead q X p} :=
    ((isClosed_singleton (x := X.point)).preimage continuous_fst).union
      ((track_closed q).isClosed_range.preimage continuous_snd)
  constructor
  rintro ⟨p⟩
  apply (isQuotientMap_quot_mk (r := collapseRel (dead q X))).isClosed_preimage.mp
  convert (isClosed_singleton (x := p)).union
    (hd.inter (isClosed_const (p := dead q X p))) using 1
  ext z
  exact eq_collapse _ _ _

namespace Factor
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    {A : Sp.{0}} [MonObj A] (G : FilteredFree d s A S) (r : ℕ)

abbrev Indices (S : Submonoid ℤ) := {q : ℕ // (q : ℤ) ∈ S} × ℕ
abbrev family (i : Indices S) := source G r i.1.val i.2
def assembly : wedge (family G r) ⟶ target G r :=
  rawWedgeDesc (fun i => pieceMap G r i.1.property i.2)

theorem family_torsion : Torsion S (wedge (family G r)) := by
  apply Torsion.wedges
  · intro i n
    let X := coeff G r i.2
    have := (X.property.convenient n).1
    have : T1Space (X.val.level n) := ⟨isClosed_point (X.property.convenient n).2⟩
    exact Letter.reduced_t1 _ (X.val.level n)
  · intro i
    exact Letter.tensor_torsion _ _ i.1.property

theorem assembly_surjective (h : Coherent d s) (n : ℕ) :
    Function.Surjective ((assembly G r).level n) := by
  intro z
  by_cases hz : z = ((target G r).stage n).point
  · exact ⟨_,((assembly G r).level n).point_eq.trans hz.symm⟩
  obtain ⟨q,hq,m,x,e⟩ := piece_cover h G r z hz
  exact ⟨(wedgeSummand (family G r) (⟨q,hq⟩,m)).level n x,e⟩
end Factor

/- Finite local orderings of an unordered orthogonal frame. Each center gives
at most one ordering with positive weight. Reindexing the columns permutes
the coordinates freely, independently of any coefficient space. -/
namespace Frames
variable {k a n : ℕ}
abbrev Tuples (k n : ℕ) := Fin k → V n
abbrev Perm (k : ℕ) := Equiv.Perm (Fin k)
def columns (e : Fin k ↪ Fin a) (p : Total a n) : Tuples k n :=
  fun j => p.emb (EuclideanSpace.single (e j) 1)

lemma columns_cont (e : Fin k ↪ Fin a) :
    Continuous (columns (n := n) e) := by
  apply continuous_pi
  intro j
  exact (continuous_apply (EuclideanSpace.single (e j) (1 : ℝ))).comp
    (@closed_coords a n).continuous.fst

lemma columns_sep (e : Fin k ↪ Fin a) (p : Total a n) {i j : Fin k} (h : i ≠ j) :
    1 ≤ dist (columns e p i) (columns e p j) := by
  unfold columns
  rw [p.emb.isometry.dist_eq,dist_eq_norm]
  have b := PiLp.norm_apply_le
    (EuclideanSpace.single (e i) (1 : ℝ) - EuclideanSpace.single (e j) (1 : ℝ)) (e i)
  simpa [EuclideanSpace.single,PiLp.single_apply,e.injective.ne h,e.injective.ne h.symm] using b

lemma columns_ball (e : Fin k ↪ Fin a) (p : Total a n) :
    columns e p ∈ Metric.closedBall (0 : Tuples k n) 1 := by
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro j
  simp [columns,EuclideanSpace.single]

lemma free (e : Fin k ↪ Fin a) (p : Total a n) {ρ τ : Perm k}
    (h : columns e p ∘ ρ = columns e p ∘ τ) : ρ = τ := by
  apply Equiv.ext
  intro j
  by_contra hj
  have b := columns_sep e p hj
  have he : columns e p (ρ j) = columns e p (τ j) := congrFun h j
  rw [he,dist_self] at b
  norm_num at b

lemma net (k n : ℕ) :
    ∃ t : Finset (Tuples k n), ∀ x ∈ Metric.closedBall (0 : Tuples k n) 1,
      ∃ c ∈ t, dist x c < 1/3 := by
  obtain ⟨t,h⟩ := (isCompact_closedBall (0 : Tuples k n) 1).elim_finite_subcover
    (fun c => Metric.ball c (1/3)) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨t,fun x hx => ?_⟩
  obtain ⟨c,hc,hd⟩ := Set.mem_iUnion₂.mp (h hx)
  exact ⟨c,hc,Metric.mem_ball.mp hd⟩

def bump (c x : Tuples k n) (ρ : Perm k) := max 0 (1/3 - dist (x ∘ ρ) c)

lemma unique_order (e : Fin k ↪ Fin a) (p : Total a n) (c : Tuples k n)
    {ρ τ : Perm k} (u : 0 < bump c (columns e p) ρ) (v : 0 < bump c (columns e p) τ) :
    ρ = τ := by
  simp only [bump,lt_max_iff,lt_self_iff_false,false_or,sub_pos] at u v
  apply Equiv.ext
  intro i
  by_contra h
  have hi := (columns_sep e p h).trans
    (dist_le_pi_dist (columns e p ∘ ρ) (columns e p ∘ τ) i)
  have ht := dist_triangle (columns e p ∘ ρ) c (columns e p ∘ τ)
  rw [dist_comm c] at ht
  linarith

def mass (t : Finset (Tuples k n)) (x : Tuples k n) :=
  ∑ c ∈ t, ∑ ρ : Perm k, bump c x ρ

lemma mass_invariant (t : Finset (Tuples k n)) (x : Tuples k n) (τ : Perm k) :
    mass t (x ∘ τ) = mass t x := by
  apply Finset.sum_congr rfl
  intro c _
  exact Equiv.sum_comp (Equiv.mulLeft τ) (bump c x)

def centers (k n : ℕ) := (net k n).choose
lemma mass_pos (x : Tuples k n) (hx : x ∈ Metric.closedBall (0 : Tuples k n) 1) :
    0 < mass (centers k n) x := by
  obtain ⟨c,hc,hd⟩ := (net k n).choose_spec x hx
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _))
  refine ⟨c,hc,Finset.sum_pos' (fun _ _ => le_max_left _ _) ⟨1,Finset.mem_univ _,?_⟩⟩
  exact lt_max_of_lt_right (sub_pos.mpr hd)

def coordinate (x c : Tuples k n) (ρ : Perm k) := bump c x ρ / mass (centers k n) x

lemma partition (e : Fin k ↪ Fin a) (p : Total a n) :
    ∑ c ∈ centers k n, ∑ ρ : Perm k, coordinate (columns e p) c ρ = 1 := by
  simp only [coordinate,← Finset.sum_div]
  exact div_self (mass_pos _ (columns_ball e p)).ne'

lemma equivariant (x c : Tuples k n) (τ ρ : Perm k) :
    coordinate (x ∘ τ) c ρ = coordinate x c (τ * ρ) := by
  unfold coordinate
  rw [mass_invariant]
  rfl

lemma coordinate_cont (e : Fin k ↪ Fin a) (c : Tuples k n) (ρ : Perm k) :
    Continuous (fun p : Total a n => coordinate (columns e p) c ρ) := by
  have b (d : Tuples k n) (τ : Perm k) :
      Continuous (fun p : Total a n => bump d (columns e p) τ) := by
    have hc : Continuous (fun p : Total a n => columns e p ∘ τ) :=
      continuous_pi fun j => (continuous_apply (τ j)).comp (columns_cont e)
    exact continuous_const.max (continuous_const.sub (hc.dist continuous_const))
  exact (b c ρ).div (continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun τ _ => b d τ)
    (fun p => (mass_pos _ (columns_ball e p)).ne')

lemma coordinate_nonneg (e : Fin k ↪ Fin a) (p : Total a n) (c : Tuples k n) (ρ : Perm k) :
    0 ≤ coordinate (columns e p) c ρ :=
  div_nonneg (le_max_left _ _) (mass_pos _ (columns_ball e p)).le

lemma coordinate_unique (e : Fin k ↪ Fin a) (p : Total a n) (c : Tuples k n)
    {ρ τ : Perm k} (u : 0 < coordinate (columns e p) c ρ)
    (v : 0 < coordinate (columns e p) c τ) : ρ = τ :=
  unique_order e p c ((div_pos_iff_of_pos_right (mass_pos _ (columns_ball e p))).mp u)
    ((div_pos_iff_of_pos_right (mass_pos _ (columns_ball e p))).mp v)

lemma exists_order (e : Fin k ↪ Fin a) (p : Total a n) :
    ∃ c ∈ centers k n, ∃ ρ : Perm k, 0 < coordinate (columns e p) c ρ := by
  by_contra! h
  have u : (∑ c ∈ centers k n, ∑ ρ : Perm k, coordinate (columns e p) c ρ) ≤ 0 :=
    Finset.sum_nonpos fun c hc => Finset.sum_nonpos fun ρ _ => h c hc ρ
  rw [partition] at u
  norm_num at u

end Frames

open JointGeometry.StableExcision JointGeometry.StableExcision.Specs
open JointGeometry.StableModels.Specs (suspendedSpectrum)

theorem Torsion.suspended {E : Spectrum.{0}} (a : Torsion S E) :
    Torsion S (suspendedSpectrum E) := by
  intro j
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, j = i+1 := ⟨j-1,by omega⟩
  obtain ⟨e,_⟩ := stableSuspensionComparison.{0}
  exact torsionIso (e E i) (a i)

theorem Torsion.cofiber {X Y : Spectrum.{0}} (f : X ⟶ Y)
    (a : Torsion S X) (b : Torsion S Y) : Torsion S (mappingCofiber f) := by
  intro j x
  let δ := (stablePiMap (cofiberBoundary f) j).hom
  let i := (stablePiMap (cofiberInclusion f) j).hom
  obtain ⟨v,hv⟩ := a.suspended j (δ x)
  obtain ⟨y,hy⟩ := ((stableCofiber_exact_at_cone f j) (v.val • x)).mp
    ((map_zsmul δ v.val x).trans hv)
  obtain ⟨u,hu⟩ := b j y
  refine ⟨u*v,?_⟩
  rw [Submonoid.coe_mul,mul_smul,← hy]
  exact (map_zsmul i u.val y).symm.trans ((congrArg i hu).trans (map_zero i))

namespace Double
open private run restTime run_zero run_bottom from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LocalizationFiltration

/-- A reduced double mapping cylinder, presented by its pieces and the
gluing property for continuous based families. -/
structure Level {X Y Z W : BasedSpace.{0}} (f : BasedMap X Y) (g : BasedMap X Z)
    (l : BasedMap Y W) (r : BasedMap Z W) where
  path : C(I × X,W)
  start : ∀ x, path (0,x) = l (f x)
  finish : ∀ x, path (1,x) = r (g x)
  base : ∀ t, path (t,X.point) = W.point
  cover : ∀ w : W, (∃ y, w = l y) ∨ (∃ z, w = r z) ∨ ∃ t x, w = path (t,x)
  glue : ∀ (B : BasedSpace.{0}) (a : C(I × Y,B)) (b : C(I × Z,B)) (c : C(I × I × X,B)),
    (∀ u, a (u,Y.point) = B.point) → (∀ u, b (u,Z.point) = B.point) →
    (∀ u t, c (u,t,X.point) = B.point) →
    (∀ u x, c (u,0,x) = a (u,f x)) → (∀ u x, c (u,1,x) = b (u,g x)) →
    ∃ H : C(I × W,B), (∀ u y, H (u,l y) = a (u,y)) ∧
      (∀ u z, H (u,r z) = b (u,z)) ∧ ∀ u t x, H (u,path (t,x)) = c (u,t,x)

section
variable {X Y Z W : BasedSpace.{0}} {f : BasedMap X Y} {g : BasedMap X Z}
    {l : BasedMap Y W} {r : BasedMap Z W} (D : Level f g l r)
include D

lemma rightHEP : hep r := by
  intro B _ k h h₀ hb
  let c (p : I × I × X) := if p.1.val + 2*p.2.1.val ≤ 2 then
      k (D.path (run p.1 p.2.1,p.2.2)) else h (restTime p.1 p.2.1,g p.2.2)
  have bot (u : I) (x : X) : c (u,0,x) = k (l (f x)) := by
    unfold c
    rw [ite_eq_left (by simp; linarith [u.property.2]),run_bottom,D.start]
  have top (u : I) (x : X) : c (u,1,x) = h (u,g x) := by
    unfold c
    split
    · next h' =>
      have hu : u = 0 := Subtype.ext (by simp at h'; exact le_antisymm h' u.property.1)
      rw [hu,run_zero,D.finish,h₀]
    · have e : restTime u 1 = u := by
        unfold restTime
        rw [show (1:I).val = 1 by rfl,show u.val + 2 * 1 - 2 = u.val by ring,Set.projIcc_val]
      rw [e]
  have cc : Continuous c := by
    unfold c
    refine Continuous.if_le (k.hom.continuous.comp (D.path.continuous.comp
      (Continuous.prodMk ?_ continuous_snd.snd)))
      (h.continuous.comp (Continuous.prodMk ?_ (g.hom.continuous.comp continuous_snd.snd)))
      ?_ continuous_const ?_
    · unfold run
      fun_prop
    · unfold restTime
      fun_prop
    · fun_prop
    · rintro ⟨u,t,x⟩ eq
      change u.val + 2*t.val = 2 at eq
      have hr : run u t = 1 := Set.projIcc_of_right_le _
        (le_min (by linarith [u.property.2]) (by linarith))
      have ht : restTime u t = 0 := Set.projIcc_of_le_left _ (by linarith)
      change k (D.path (run u t,x)) = h (restTime u t,g x)
      rw [hr,ht,D.finish,h₀]
  obtain ⟨H,hl,hr,hm⟩ := D.glue B
    ⟨fun p => k (l p.2),k.hom.continuous.comp (l.hom.continuous.comp continuous_snd)⟩ h
    ⟨c,cc⟩ (fun _ => (congrArg k.hom l.point_eq).trans k.point_eq) hb
    (by
      intro u t
      change c (u,t,X.point) = _
      unfold c
      split
      · rw [D.base,k.point_eq]
      · rw [g.point_eq,hb]) bot top
  refine ⟨H,?_,hr⟩
  intro w
  rcases D.cover w with ⟨y,rfl⟩|⟨z,rfl⟩|⟨t,x,rfl⟩
  · exact hl 0 y
  · exact (hr 0 z).trans (h₀ z)
  · rw [hm]
    change c (0,t,x) = _
    unfold c
    rw [ite_eq_left (by simp; linarith [t.property.2]),run_zero]

omit D in
def π (r : BasedMap Z W) : BasedMap W (quotientSpace r) :=
  ⟨⟨Quot.mk _,continuous_quot_mk⟩,rfl⟩

omit D in
lemma π_right (z : Z) : π r (r z) = (quotientSpace r).point :=
  Quot.sound ⟨⟨z,rfl⟩,⟨_,r.point_eq⟩⟩

def coneMap : BasedMap (mappingCone f) (quotientSpace r) := by
  let p := Sum.elim (fun y => π r (l y)) (fun v => π r (D.path v))
  have c : Continuous p := continuous_sum_dom.mpr
    ⟨(π r).hom.continuous.comp l.hom.continuous,(π r).hom.continuous.comp D.path.continuous⟩
  refine ⟨⟨Quot.lift p ?_,continuous_quot_lift _ c⟩,(congrArg (π r).hom l.point_eq).trans (π r).point_eq⟩
  intro a b e
  cases e with
  | bottom x => exact congrArg (π r).hom (D.start x)
  | top x =>
    change π r (D.path (1,x)) = π r (l Y.point)
    rw [D.finish,π_right,l.point_eq,BasedMap.point_eq]
  | base t => exact congrArg (π r).hom ((D.base t).trans l.point_eq.symm)

lemma section_exists : ∃ s : BasedMap (quotientSpace r) (mappingCone f),
    ∀ x, coneMap D (s x) = x := by
  obtain ⟨H,hl,hr,hm⟩ := D.glue (mappingCone f)
    ⟨fun p => coneInclusion f p.2,(coneInclusion f).hom.continuous.comp continuous_snd⟩
    (ContinuousMap.const _ (mappingCone f).point)
    ⟨fun p => coneCylinder f p.2,(coneCylinder f).continuous.comp continuous_snd⟩
    (fun _ => rfl) (fun _ => rfl) (fun _ => coneCylinder_point f)
    (fun _ => coneCylinder_zero f) (fun _ => coneCylinder_one f)
  have hp : H (0,W.point) = (mappingCone f).point := by rw [← r.point_eq,hr]; rfl
  let s : BasedMap (quotientSpace r) (mappingCone f) :=
    ⟨⟨Quot.lift (fun w => H (0,w)) (by
      rintro _ _ ⟨⟨z,rfl⟩,⟨z',rfl⟩⟩
      exact (hr 0 z).trans (hr 0 z').symm),
      continuous_quot_lift _ (H.continuous.comp (continuous_const.prodMk continuous_id))⟩,hp⟩
  refine ⟨s,?_⟩
  rintro ⟨w⟩
  change coneMap D (H (0,w)) = π r w
  rcases D.cover w with ⟨y,rfl⟩|⟨z,rfl⟩|⟨t,x,rfl⟩
  · rw [hl]; rfl
  · rw [hr,π_right]
    exact (coneMap D).point_eq
  · rw [hm]; rfl
end

theorem level_sections {E F : Spectrum.{0}} (f : E ⟶ F)
    (h : ∀ n, ∃ s : BasedMap (F.stage n) (E.stage n), ∀ x, f.level n (s x) = x)
    (j : ℤ) : Function.Surjective (stablePiMap f j) := by
  intro x
  obtain ⟨m,u,rfl⟩ := Concrete.colimit_exists_rep (stablePiDiagram F j) x
  obtain ⟨a⟩ := u
  obtain ⟨s,hs⟩ := h (tailStart j + m)
  refine ⟨colimit.ι (stablePiDiagram E j) m (Quotient.mk' (mapLoop s a)),?_⟩
  unfold stablePiMap
  erw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply]
  apply congrArg (colimit.ι (stablePiDiagram F j) m)
  apply congrArg Quotient.mk'
  exact GenLoop.ext _ _ fun v => hs (a v)

variable {X Y : Spectrum.{0}} {Z W : ConvenientSpectrum.{0}}
    {f : X ⟶ Y} {g : X ⟶ Z.obj} {l : Y ⟶ W.obj} {r : Z ⟶ W}
    (D : ∀ n, Level (f.level n) (g.level n) (l.level n) (r.hom.level n))
    (bond : ∀ n (u t : I) (x : X.stage n),
      (D (n+1)).path (t,X.structureMap n (suspMk _ u x)) =
        W.obj.structureMap n (suspMk _ u ((D n).path (t,x))))

def comparisonMap (bond : ∀ n (u t : I) (x : X.stage n),
      (D (n+1)).path (t,X.structureMap n (suspMk _ u x)) =
        W.obj.structureMap n (suspMk _ u ((D n).path (t,x)))) :
    mappingCofiber f ⟶ strictCofiber r.hom where
  level n := coneMap (D n)
  commute n u z := by
    refine Quot.inductionOn z ?_
    rintro (y|⟨t,x⟩)
    · exact congrArg (π (r.hom.level (n+1))).hom (l.commute n u y)
    · exact congrArg (π (r.hom.level (n+1))).hom (bond n u t x)

include bond in
theorem torsion (a : Torsion S X) (b : Torsion S Y) (c : Torsion S Z.obj) :
    Torsion S W.obj := by
  apply Torsion.extend r (fun n => rightHEP (D n)) c
  exact Torsion.of_surjective (comparisonMap D bond) (Torsion.cofiber f a b)
    (level_sections _ (fun n => section_exists (D n)))
end Double

namespace Orbit
open Topology
open private compactlyGenerated_quot weakHausdorff_quotient isClosed_point from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

/-- Left action by structure-preserving level maps. -/
structure Rep (Γ : Type) [Group Γ] where
  E : ConvenientSpectrum.{0}
  act : Γ → (E.obj ⟶ E.obj)
  unit : act 1 = 𝟙 E.obj
  mul : ∀ a b, act (a*b) = act b ≫ act a

variable {Γ : Type} [Group Γ] (R : Rep Γ)
abbrev X (n : ℕ) := R.E.obj.stage n
abbrev move (a : Γ) (n : ℕ) := (R.act a).level n

lemma mul_move (a b : Γ) (n : ℕ) (x : X R n) :
    move R (a*b) n x = move R a n (move R b n x) := by
  unfold move
  rw [R.mul]
  rfl
lemma one_move (n : ℕ) (x : X R n) : move R 1 n x = x := by
  unfold move
  rw [R.unit]
  rfl

variable (K : Type) [TopologicalSpace K] [MulAction Γ K] [Nonempty K]
def rel (n : ℕ) (x y : K × X R n) : Prop :=
  (x.2 = (X R n).point ∧ y.2 = (X R n).point) ∨
    ∃ a : Γ, y.1 = a • x.1 ∧ y.2 = move R a n x.2

def stage (n : ℕ) : BasedSpace.{0} :=
  based (Quot (rel R K n)) (Quot.mk _ (Classical.arbitrary K,(X R n).point))

def tag (n : ℕ) (k : K) (x : X R n) : stage R K n := Quot.mk _ (k,x)

lemma tag_point (n : ℕ) (k : K) : tag R K n k (X R n).point = (stage R K n).point :=
  Quot.sound (Or.inl ⟨rfl,rfl⟩)

lemma tag_act (n : ℕ) (a : Γ) (k : K) (x : X R n) :
    tag R K n (a • k) (move R a n x) = tag R K n k x :=
  (Quot.sound (r := rel R K n) (Or.inr ⟨a,rfl,rfl⟩)).symm

lemma tag_q (n : ℕ) :
    IsQuotientMap (fun p : K × X R n => tag R K n p.1 p.2) := isQuotientMap_quot_mk

lemma tag_cases (n : ℕ) (z : stage R K n) : ∃ k x, z = tag R K n k x := by
  obtain ⟨⟨k,x⟩⟩ := z
  exact ⟨k,x,rfl⟩

omit [Nonempty K] [TopologicalSpace K] in
lemma rel_equiv (n : ℕ) : Equivalence (rel R K n) where
  refl p := Or.inr ⟨1,(one_smul Γ p.1).symm,(one_move R n p.2).symm⟩
  symm := by
    rintro p q (e|⟨a,h,k⟩)
    · exact Or.inl e.symm
    · right
      refine ⟨a⁻¹,by rw [h,inv_smul_smul],?_⟩
      rw [k,← mul_move,inv_mul_cancel,one_move]
  trans := by
    rintro p q z (e|⟨a,h,k⟩) (e'|⟨b,h',k'⟩)
    · exact Or.inl ⟨e.1,e'.2⟩
    · exact Or.inl ⟨e.1,by rw [k',e.2,BasedMap.point_eq]⟩
    · left
      refine ⟨?_,e'.2⟩
      have v := congrArg (move R a⁻¹ n).hom (k.symm.trans e'.1)
      rwa [← mul_move,inv_mul_cancel,one_move,BasedMap.point_eq] at v
    · exact Or.inr ⟨b*a,by rw [h',h,mul_smul],by rw [k',k,mul_move]⟩

lemma tag_eq (n : ℕ) (p q : K × X R n) :
    tag R K n p.1 p.2 = tag R K n q.1 q.2 ↔ rel R K n p q := by
  refine ⟨fun e => ?_,Quot.sound⟩
  have he := Quot.eqvGen_exact e
  clear e
  change Relation.EqvGen (rel R K n) p q at he
  induction he with
  | rel _ _ h => exact h
  | refl _ => exact (rel_equiv R K n).refl _
  | symm _ _ _ ih => exact (rel_equiv R K n).symm ih
  | trans _ _ _ _ _ ih ij => exact (rel_equiv R K n).trans ih ij

variable [Finite Γ] [CompactSpace K] [T2Space K] [ContinuousConstSMul Γ K]
theorem stage_good (n : ℕ) : IsCGWH (stage R K n) := by
  have cg : UCompactlyGeneratedSpace.{0} (X R n) := (R.E.property n).1
  have := LevelModel.compactLeft K (X R n)
  have wh : WeakHausdorff.{0} (X R n) := (R.E.property n).2
  refine ⟨compactlyGenerated_quot _,weakHausdorff_quotient (tag_q R K n) ?_⟩
  intro L a b
  have e (g : Γ) : IsClosed {z | (b z).1 = g • (a z).1 ∧
      (b z).2 = move R g n (a z).2} :=
    (isClosed_eq b.continuous.fst (a.continuous.fst.const_smul g)).inter
      (wh L ⟨_,b.continuous.snd⟩ ⟨_,(move R g n).hom.continuous.comp a.continuous.snd⟩)
  convert (((isClosed_point wh _).preimage a.continuous.snd).inter
    ((isClosed_point wh _).preimage b.continuous.snd)).union (isClosed_iUnion_of_finite e) using 1
  ext z
  simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_preimage,Set.mem_iUnion]
  exact tag_eq R K n (a z) (b z)

section
omit [Finite Γ] [CompactSpace K] [T2Space K] [ContinuousConstSMul Γ K]
variable {n : ℕ} {B : BasedSpace.{0}}

def desc (v : C(K × X R n,B)) (b : ∀ k, v (k,(X R n).point) = B.point)
    (e : ∀ a k x, v (a • k,move R a n x) = v (k,x)) : BasedMap (stage R K n) B :=
  ⟨⟨Quot.lift v (by
    rintro ⟨k,x⟩ ⟨l,y⟩ (⟨hx,hy⟩|⟨a,hk,he⟩)
    · exact ((congrArg (fun z => v (k,z)) hx).trans (b k)).trans
        ((congrArg (fun z => v (l,z)) hy).trans (b l)).symm
    · change l = a • k at hk
      change y = move R a n x at he
      subst l y
      exact (e a k x).symm),continuous_quot_lift _ v.continuous⟩,b _⟩

def familyDesc {T : Type} [TopologicalSpace T] [LocallyCompactSpace T]
    (v : C(T × K × X R n,B)) (b : ∀ t k, v (t,k,(X R n).point) = B.point)
    (e : ∀ t a k x, v (t,a • k,move R a n x) = v (t,k,x)) : C(T × stage R K n,B) := by
  let w (t : T) := desc R K
    (n := n) (B := B) ⟨fun p => v (t,p),v.continuous.comp (continuous_const.prodMk continuous_id)⟩
    (b t) (e t)
  exact ⟨fun p => w p.1 p.2,(tag_q R K n).continuous_lift_prod_right v.continuous⟩

def advance (n : ℕ) (t : I) (x : X R n) := R.E.obj.structureMap n (suspMk _ t x)

lemma advance_pt (n : ℕ) (t : I) : advance R n t (X R n).point = (X R (n+1)).point := by
  unfold advance
  rw [suspMk_eq_point (Or.inr (Or.inr rfl)),BasedMap.point_eq]

def bonding (n : ℕ) : C(I × stage R K n,stage R K (n+1)) :=
  familyDesc R K (n := n) (B := stage R K (n+1))
    ⟨fun p => tag R K (n+1) p.2.1 (advance R n p.1 p.2.2),
      (tag_q R K _).continuous.comp (continuous_snd.fst.prodMk
        ((R.E.obj.structureMap n).hom.continuous.comp
          ((continuous_suspMk _).comp (continuous_fst.prodMk continuous_snd.snd))))⟩
    (fun t k => (congrArg (tag R K (n+1) k) (advance_pt R n t)).trans (tag_point R K _ k))
    (fun t a k x => (congrArg (tag R K (n+1) (a • k)) ((R.act a).commute n t x).symm).trans
      (tag_act R K _ _ _ _))

def spectrum : Spectrum.{0} where
  stage := stage R K
  structureMap n := suspDesc (bonding R K n) (by
    rintro ⟨t,z⟩ h
    change t = 0 ∨ t = 1 ∨ z = (stage R K n).point at h
    rcases or_assoc.mpr h with ht|rfl
    · obtain ⟨k,x,rfl⟩ := tag_cases R K n z
      change tag R K (n+1) k (R.E.obj.structureMap n (suspMk _ t x)) = _
      rw [suspMk_eq_point (ht.imp_right Or.inl),BasedMap.point_eq,tag_point]
    · exact (congrArg (tag R K (n+1) (Classical.arbitrary K)) (advance_pt R n t)).trans
        (tag_point R K _ _))

variable {K} {L : Type} [TopologicalSpace L] [MulAction Γ L] [Nonempty L]

def map (u : K → L) (c : Continuous u) (e : ∀ (a : Γ) k, u (a • k) = a • u k) :
    spectrum R K ⟶ spectrum R L where
  level n := desc R K (B := stage R L n)
    ⟨fun p => tag R L n (u p.1) p.2,
      (tag_q R L n).continuous.comp ((c.comp continuous_fst).prodMk continuous_snd)⟩
    (fun k => tag_point R L n (u k)) (by
      intro a k x
      change tag R L n (u (a • k)) (move R a n x) = _
      rw [e,tag_act]; rfl)
  commute n t z := by obtain ⟨k,x,rfl⟩ := tag_cases R K n z; rfl

theorem map_surj (u : K → L) (c : Continuous u) (e : ∀ (a : Γ) k, u (a • k) = a • u k)
    (v : L → K) (d : Continuous v) (h : ∀ (a : Γ) l, v (a • l) = a • v l)
    (s : Function.RightInverse v u) (j : ℤ) : Function.Surjective (stablePiMap (map R u c e) j) := by
  apply Double.level_sections
  intro n
  refine ⟨(map R v d h).level n,?_⟩
  intro z
  obtain ⟨k,x,rfl⟩ := tag_cases R L n z
  exact congrArg (fun y => tag R L n y x) (s k)

end

def obj : ConvenientSpectrum.{0} := ⟨spectrum R K,stage_good R K⟩

section Free
variable [TopologicalSpace Γ] [DiscreteTopology Γ]
    (T : Type) [TopologicalSpace T] [DiscreteTopology T] [MulAction Γ T] [Nonempty T]

def summand (t : T) : R.E.obj ⟶ spectrum R (Γ × T) where
  level n := ⟨⟨tag R _ n (1,t),(tag_q R (Γ × T) n).continuous.comp
    (continuous_const.prodMk continuous_id)⟩,tag_point R _ _ _⟩
  commute _ _ _ := rfl

def freeCover : wedge (fun _ : T => R.E.obj) ⟶ spectrum R (Γ × T) :=
  rawWedgeDesc (summand R T)

def invLabel (n : ℕ) (p : (Γ × T) × X R n) :=
  wedgeInclusion (fun _ : T => X R n) (p.1.1⁻¹ • p.1.2) (move R p.1.1⁻¹ n p.2)

def freeSection (n : ℕ) : BasedMap (stage R (Γ × T) n) ((wedge (fun _ : T => R.E.obj)).stage n) :=
  desc R _ (n := n) ⟨invLabel R T n,by
    apply continuous_prod_of_discrete_left.mpr
    intro p
    exact (wedgeInclusion (fun _ : T => X R n) (p.1⁻¹ • p.2)).hom.continuous.comp
      (move R p.1⁻¹ n).hom.continuous⟩ (by
      intro p
      change invLabel R T n (p,(X R n).point) = _
      unfold invLabel
      rw [BasedMap.point_eq,BasedMap.point_eq]; rfl) (by
      rintro a ⟨b,t⟩ x
      change wedgeInclusion (fun _ : T => X R n) ((a*b)⁻¹ • (a • t))
        (move R (a*b)⁻¹ n (move R a n x)) = invLabel R T n ((b,t),x)
      rw [← mul_move,← mul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
      rfl)

lemma free_split (n : ℕ) (z : stage R (Γ × T) n) :
    (freeCover R T).level n (freeSection R T n z) = z := by
  obtain ⟨⟨b,t⟩,x,rfl⟩ := tag_cases R _ n z
  change tag R (Γ × T) n (1,b⁻¹ • t) (move R b⁻¹ n x) = tag R _ n (b,t) x
  have h := tag_act R (Γ × T) n b⁻¹ (b,t) x
  simpa only [Prod.smul_mk,smul_eq_mul,inv_mul_cancel] using h

lemma free_torsion (t : Torsion S R.E.obj) : Torsion S (spectrum R (Γ × T)) := by
  refine Torsion.of_surjective (freeCover R T) (Torsion.wedges _ ?_ (fun _ => t))
    (Double.level_sections _ (fun n => ⟨freeSection R T n,free_split R T n⟩))
  intro _ n
  have := (R.E.property n).1
  exact ⟨isClosed_point (R.E.property n).2⟩
end Free

/-- A join of a regular orbit with K. We use quotient coordinates with
time zero on the regular orbit and time one on K. -/
structure Join (Γ K L : Type) [Group Γ] [TopologicalSpace Γ] [TopologicalSpace K]
    [TopologicalSpace L] [MulAction Γ K] [MulAction Γ L] where
  left : C(Γ,L)
  right : C(K,L)
  line : C(I × Γ × K,L)
  start : ∀ a k, line (0,a,k) = left a
  finish : ∀ a k, line (1,a,k) = right k
  equiv : ∀ (b : Γ) t a k, line (t,b*a,b • k) = b • line (t,a,k)
  surj : Function.Surjective line
  kernel : ∀ t a k u b l, line (t,a,k) = line (u,b,l) →
    t = u ∧ (t = 1 ∨ a = b) ∧ (t = 0 ∨ k = l)

namespace Join
variable [TopologicalSpace Γ] [DiscreteTopology Γ]
    {K} {L : Type} [TopologicalSpace L] [MulAction Γ L] [Nonempty L]
    (P : Join Γ K L)
    (T : Type) [TopologicalSpace T] [MulAction Γ T] [Nonempty T]
include P in
lemma left_act (b a : Γ) : P.left (b*a) = b • P.left a := by
  simpa only [P.start] using P.equiv b 0 a (Classical.arbitrary K)

include P in
lemma right_act (b : Γ) (k : K) : P.right (b • k) = b • P.right k := by
  simpa only [P.finish] using P.equiv b 1 1 k

def bottom : spectrum R (K × Γ × T) ⟶ spectrum R (Γ × T) :=
  map R Prod.snd continuous_snd (fun _ _ => rfl)

def top : spectrum R (K × Γ × T) ⟶ spectrum R (K × T) :=
  map R (fun p => (p.1,p.2.2)) (continuous_fst.prodMk continuous_snd.snd) (fun _ _ => rfl)

def low : spectrum R (Γ × T) ⟶ spectrum R (L × T) :=
  map R (fun p => (P.left p.1,p.2)) ((P.left.continuous.comp continuous_fst).prodMk continuous_snd)
    (fun a p => Prod.ext (P.left_act a p.1) rfl)

def high : spectrum R (K × T) ⟶ spectrum R (L × T) :=
  map R (fun p => (P.right p.1,p.2)) ((P.right.continuous.comp continuous_fst).prodMk continuous_snd)
    (fun a p => Prod.ext (P.right_act a p.1) rfl)

def path (n : ℕ) : C(I × stage R (K × Γ × T) n,stage R (L × T) n) :=
  familyDesc R _ (n := n) (B := stage R (L × T) n)
    ⟨fun p => tag R _ n (P.line (p.1,p.2.1.2.1,p.2.1.1),p.2.1.2.2) p.2.2,
      (tag_q R (L × T) n).continuous.comp (((P.line.continuous.comp (continuous_fst.prodMk
        (continuous_snd.fst.snd.fst.prodMk continuous_snd.fst.fst))).prodMk
        continuous_snd.fst.snd.snd).prodMk continuous_snd.snd)⟩
    (fun _ _ => tag_point R _ _ _) (by
      rintro t a ⟨k,b,z⟩ x
      change tag R (L × T) n (P.line (t,a*b,a • k),a • z) (move R a n x) = _
      rw [P.equiv]
      exact tag_act R _ _ a (P.line (t,b,k),z) x)

variable [T2Space L]
lemma descendLine {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (c : C(U × I × Γ × K,V))
    (h₀ : ∀ u a k l, c (u,0,a,k) = c (u,0,a,l))
    (h₁ : ∀ u a b k, c (u,1,a,k) = c (u,1,b,k)) :
    ∃ d : C(U × L,V), ∀ u t a k, d (u,P.line (t,a,k)) = c (u,t,a,k) := by
  let v := Function.surjInv P.surj
  have hv : Function.RightInverse v P.line := Function.rightInverse_surjInv P.surj
  let d := fun p : U × L => c (p.1,v p.2)
  have e (u : U) (t : I) (a : Γ) (k : K) : d (u,P.line (t,a,k)) = c (u,t,a,k) := by
    change c (u,v (P.line (t,a,k))) = _
    generalize eq : v (P.line (t,a,k)) = p
    obtain ⟨s,b,l⟩ := p
    have h := hv (P.line (t,a,k))
    rw [eq] at h
    obtain ⟨rfl,ha,hk⟩ := P.kernel _ _ _ _ _ _ h
    rcases ha with rfl|rfl
    · rw [hk.resolve_left one_ne_zero]
      exact h₁ _ _ _ _
    rcases hk with rfl|rfl
    · exact h₀ _ _ _ _
    · rfl
  have cd : Continuous d := by
    apply Letter.compact_prod_test (P.line.continuous.isProperMap.isClosedMap.isQuotientMap
      P.line.continuous P.surj)
    exact c.continuous.congr (by rintro ⟨u,t,a,k⟩; exact (e u t a k).symm)
  exact ⟨⟨d,cd⟩,e⟩

def double (n : ℕ) : Double.Level ((bottom R (K := K) T).level n)
    ((top R (K := K) T).level n) ((low R P T).level n) ((high R P T).level n) where
  path := path R P T n
  start z := by
    obtain ⟨⟨k,a,w⟩,x,rfl⟩ := tag_cases R (K × Γ × T) n z
    exact congrArg (fun l => tag R (L × T) n (l,w) x) (P.start a k)
  finish z := by
    obtain ⟨⟨k,a,w⟩,x,rfl⟩ := tag_cases R (K × Γ × T) n z
    exact congrArg (fun l => tag R (L × T) n (l,w) x) (P.finish a k)
  base t := by
    let p := Classical.arbitrary (K × Γ × T)
    exact tag_point R (L × T) n (P.line (t,p.2.1,p.1),p.2.2)
  cover z := by
    obtain ⟨⟨l,w⟩,x,rfl⟩ := tag_cases R (L × T) n z
    obtain ⟨⟨s,a,k⟩,rfl⟩ := P.surj l
    exact .inr (.inr ⟨s,tag R (K × Γ × T) n (k,a,w) x,rfl⟩)
  glue B a b c ha hb hc h₀ h₁ := by
    let v : C((I × T × X R n) × I × Γ × K,B) :=
      ⟨fun p => c (p.1.1,p.2.1,tag R (K × Γ × T) n (p.2.2.2,p.2.2.1,p.1.2.1) p.1.2.2),
       c.continuous.comp (continuous_fst.fst.prodMk (continuous_snd.fst.prodMk
         ((tag_q R (K × Γ × T) n).continuous.comp ((continuous_snd.snd.snd.prodMk
           (continuous_snd.snd.fst.prodMk continuous_fst.snd.fst)).prodMk continuous_fst.snd.snd))))⟩
    obtain ⟨d,hd⟩ := P.descendLine v (by
      rintro ⟨u,w,x⟩ y k l
      exact (h₀ u (tag R _ n (k,y,w) x)).trans (h₀ u (tag R _ n (l,y,w) x)).symm) (by
      rintro ⟨u,w,x⟩ y z k
      exact (h₁ u (tag R _ n (k,y,w) x)).trans (h₁ u (tag R _ n (k,z,w) x)).symm)
    let V : C(I × (L × T) × X R n,B) :=
      ⟨fun p => d ((p.1,p.2.1.2,p.2.2),p.2.1.1),
        d.continuous.comp ((continuous_fst.prodMk
          (continuous_snd.fst.snd.prodMk continuous_snd.snd)).prodMk continuous_snd.fst.fst)⟩
    have line_eq (u t : I) (y : Γ) (k : K) (w : T) (x : X R n) :
        V (u,(P.line (t,y,k),w),x) = c (u,t,tag R (K × Γ × T) n (k,y,w) x) :=
      hd (u,w,x) t y k
    have base (u : I) (p : L × T) : V (u,p,(X R n).point) = B.point := by
      obtain ⟨l,w⟩ := p
      obtain ⟨⟨t,y,k⟩,rfl⟩ := P.surj l
      rw [line_eq,tag_point]
      exact hc u t
    have act (u : I) (g : Γ) (p : L × T) (x : X R n) :
        V (u,g • p,move R g n x) = V (u,p,x) := by
      obtain ⟨l,w⟩ := p
      obtain ⟨⟨t,y,k⟩,rfl⟩ := P.surj l
      rw [Prod.smul_mk,← P.equiv,line_eq,line_eq]
      exact congrArg (fun z => c (u,t,z)) (tag_act R _ _ g (k,y,w) x)
    refine ⟨familyDesc R (L × T) (n := n) (B := B) V base act,?_,?_,?_⟩
    · intro u z
      obtain ⟨⟨y,w⟩,x,rfl⟩ := tag_cases R (Γ × T) n z
      let k := Classical.arbitrary K
      change V (u,(P.left y,w),x) = _
      rw [← P.start y k,line_eq]
      exact h₀ _ _
    · intro u z
      obtain ⟨⟨k,w⟩,x,rfl⟩ := tag_cases R (K × T) n z
      change V (u,(P.right k,w),x) = _
      rw [← P.finish 1 k,line_eq]
      exact h₁ _ _
    · intro u t z
      obtain ⟨⟨k,y,w⟩,x,rfl⟩ := tag_cases R (K × Γ × T) n z
      exact line_eq u t y k w x

end Join

variable [TopologicalSpace Γ] [DiscreteTopology Γ]

def Good (S : Submonoid ℤ) : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [Finite T] [DiscreteTopology T] [MulAction Γ T] [Nonempty T],
    Torsion S (spectrum R (K × T))

lemma start_good (a : Torsion S R.E.obj) : Good R Γ S := by
  intro T _ _ _ _ _
  exact free_torsion R T a

lemma join_good {L : Type} [TopologicalSpace L] [CompactSpace L] [T2Space L] [MulAction Γ L]
    [ContinuousConstSMul Γ L] [Nonempty L] (P : Join Γ K L)
    (a : Torsion S R.E.obj) (b : Good R K S) : Good R L S := by
  intro T _ _ _ _ _
  let _ : ContinuousConstSMul Γ T := ⟨fun _ => continuous_of_discreteTopology⟩
  let r : obj R (K × T) ⟶ obj R (L × T) := ObjectProperty.homMk (Join.high R P T)
  refine Double.torsion (r := r) (f := Join.bottom R (K := K) T)
    (g := Join.top R (K := K) T) (l := Join.low R P T) (Join.double R P T)
    ?_ (b (Γ × T)) (free_torsion R T a) (b T)
  intro n u t z
  obtain ⟨p,x,rfl⟩ := tag_cases R (K × Γ × T) n z
  rfl

lemma Good.torsion (h : Good R K S) : Torsion S (spectrum R K) := by
  letI : MulAction Γ Unit := {
    smul := fun _ _ => ()
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  exact Torsion.of_surjective (map R (Prod.fst : K × Unit → K) continuous_fst (fun _ _ => rfl))
    (h Unit) (map_surj R _ _ _ (fun x => (x,())) (continuous_id.prodMk continuous_const)
      (fun _ _ => rfl) (fun _ => rfl))

end Orbit

namespace Weights
open Topology
variable (Γ : Type) [Group Γ] [Fintype Γ]

/-- The finite join with n+1 copies of the regular orbit. -/
def Space (n : ℕ) := {x : Fin (n+1) → Γ → ℝ //
  (∀ i a, 0 ≤ x i a) ∧
  (∀ i a b, 0 < x i a → 0 < x i b → a = b) ∧
  ∑ i, ∑ a, x i a = 1}

instance (n : ℕ) : TopologicalSpace (Space Γ n) := by unfold Space; infer_instance
instance (n : ℕ) : T2Space (Space Γ n) := by unfold Space; infer_instance

variable {Γ} {n : ℕ}
abbrev val (x : Space Γ n) : Fin (n+1) → Γ → ℝ := x.val

lemma ext {x y : Space Γ n} (h : ∀ i a, val x i a = val y i a) : x = y :=
  Subtype.ext (funext fun i => funext (h i))

lemma cont {B : Type} [TopologicalSpace B] {f : B → Space Γ n}
    (h : ∀ i a, Continuous fun b => val (f b) i a) : Continuous f :=
  (continuous_pi fun i => continuous_pi (h i)).subtype_mk _

lemma eval_cont (i : Fin (n+1)) (a : Γ) : Continuous (fun x : Space Γ n => val x i a) :=
  (continuous_apply a).comp ((continuous_apply i).comp continuous_subtype_val)

instance : MulAction Γ (Space Γ n) where
  smul g x := ⟨fun i a => val x i (g⁻¹*a),fun i a => x.property.1 i _,
    fun i a b ha hb => mul_left_cancel (x.property.2.1 i _ _ ha hb),by
      refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) x.property.2.2
      exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (val x i)⟩
  one_smul x := ext fun i a => congrArg (val x i) (by simp)
  mul_smul g h x := ext fun i a => congrArg (val x i) (by simp [mul_assoc])

lemma act (g : Γ) (x : Space Γ n) (i a) : val (g • x) i a = val x i (g⁻¹*a) := rfl

instance : ContinuousConstSMul Γ (Space Γ n) :=
  ⟨fun g => cont fun i a => eval_cont i (g⁻¹*a)⟩

open Classical in
def spike (a : Γ) (u : ℝ) (b : Γ) := if a = b then u else 0

lemma spike_sum (a : Γ) (u : ℝ) : ∑ b, spike a u b = u := by
  classical
  simp [spike]

lemma spike_at (a : Γ) (u : ℝ) : spike a u a = u := by simp [spike]

lemma spike_pos {a b : Γ} {u : ℝ} (h : 0 < spike a u b) : a = b := by
  by_contra ne
  simp [spike,ne] at h

lemma spike_nonneg (a b : Γ) {u : ℝ} (h : 0 ≤ u) : 0 ≤ spike a u b := by
  unfold spike
  split <;> simp [h]

lemma spike_smul (g a b : Γ) (u : ℝ) : spike (g*a) u b = spike a u (g⁻¹*b) := by
  unfold spike
  split <;> split <;> first | rfl | exfalso; grind [eq_inv_mul_iff_mul_eq]

def vertex (n : ℕ) (a : Γ) : Space Γ n :=
  ⟨Fin.cons (spike a 1) (fun _ => fun _ => 0),
    by
      intro i b
      cases i using Fin.cases
      · exact spike_nonneg _ _ zero_le_one
      · exact le_rfl
    ,by
      intro i b c
      cases i using Fin.cases
      · exact fun h k => (spike_pos h).symm.trans (spike_pos k)
      · simp
    ,by simp [Fin.sum_univ_succ,spike_sum]⟩

instance : Nonempty (Space Γ n) := ⟨vertex n 1⟩

def line (t : I) (a : Γ) (x : Space Γ n) : Space Γ (n+1) :=
  ⟨Fin.cons (spike a (1-t.val)) (fun i b => t.val * val x i b),
    by
      intro i b
      cases i using Fin.cases
      · exact spike_nonneg _ _ (sub_nonneg.mpr t.property.2)
      · exact mul_nonneg t.property.1 (x.property.1 _ _)
    ,by
      intro i b c
      cases i using Fin.cases
      · exact fun h k => (spike_pos h).symm.trans (spike_pos k)
      · intro h k
        exact x.property.2.1 _ b c (pos_of_mul_pos_right h t.property.1)
          (pos_of_mul_pos_right k t.property.1)
    ,by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,spike_sum,← Finset.mul_sum,val,x.property.2.2]
      ring⟩

lemma first (t : I) (a : Γ) (x : Space Γ n) (b : Γ) :
    val (line t a x) 0 b = spike a (1-t.val) b := rfl
lemma later (t : I) (a : Γ) (x : Space Γ n) (i : Fin (n+1)) (b : Γ) :
    val (line t a x) i.succ b = t.val * val x i b := rfl

lemma row (x : Space Γ n) (i : Fin (n+1)) :
    ∃ a, ∀ b, val x i b = spike a (∑ g, val x i g) b := by
  classical
  by_cases h : ∃ a, 0 < val x i a
  · obtain ⟨a,ha⟩ := h
    have z (b : Γ) (hb : b ≠ a) : val x i b = 0 :=
      le_antisymm (not_lt.mp fun h => hb (x.property.2.1 i b a h ha)) (x.property.1 i b)
    refine ⟨a,fun b => ?_⟩
    rw [Finset.sum_eq_single a (fun b _ hb => z b hb) (by simp)]
    by_cases e : a = b
    · rw [e,spike_at]
    · rw [z b (Ne.symm e)]
      simp [spike,e]
  · push Not at h
    have e (b : Γ) := le_antisymm (h b) (x.property.1 i b)
    exact ⟨1,fun b => by simp [e,spike]⟩

lemma line_surj (z : Space Γ (n+1)) : ∃ t a x, line t a x = z := by
  let u := ∑ i : Fin (n+1), ∑ b, val z i.succ b
  have hu : 0 ≤ u := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => z.property.1 _ _
  have sum : (∑ a, val z 0 a) + u = 1 := by
    have h := z.property.2.2
    rw [Fin.sum_univ_succ] at h
    exact h
  have ub : u ≤ 1 := by
    have : 0 ≤ ∑ a, val z 0 a := Finset.sum_nonneg fun _ _ => z.property.1 _ _
    linarith
  have tail (i : Fin (n+1)) (b : Γ) : val z i.succ b ≤ u :=
    le_trans (Finset.single_le_sum (f := val z i.succ) (fun a _ => z.property.1 _ a)
      (Finset.mem_univ b)) (Finset.single_le_sum (f := fun j : Fin (n+1) => ∑ a, val z j.succ a)
        (fun j _ => Finset.sum_nonneg fun a _ => z.property.1 _ a) (Finset.mem_univ i))
  obtain ⟨a,ha⟩ := row z 0
  have rem : ∃ x : Space Γ n, ∀ i b, u * val x i b = val z i.succ b := by
    rcases hu.eq_or_lt with h|h
    · refine ⟨vertex n 1,fun i b => ?_⟩
      rw [← h,zero_mul]
      exact le_antisymm (z.property.1 _ _) ((tail i b).trans h.ge)
    · let x : Space Γ n := ⟨fun i b => val z i.succ b / u,
        fun _ _ => div_nonneg (z.property.1 _ _) hu,
        fun i b c hb hc => z.property.2.1 i.succ b c
          ((div_pos_iff_of_pos_right h).mp hb) ((div_pos_iff_of_pos_right h).mp hc),by
            simp only [← Finset.sum_div]
            exact div_self h.ne'⟩
      exact ⟨x,fun i b => mul_div_cancel₀ _ h.ne'⟩
  obtain ⟨x,hx⟩ := rem
  refine ⟨⟨u,hu,ub⟩,a,x,ext ?_⟩
  intro i b
  cases i using Fin.cases with
  | zero =>
    rw [first,ha,show (∑ a, val z 0 a) = 1-u by linarith]
  | succ i => exact hx i b

lemma kernel (t u : I) (a b : Γ) (x y : Space Γ n)
    (e : line t a x = line u b y) :
    t = u ∧ (t = 1 ∨ a = b) ∧ (t = 0 ∨ x = y) := by
  have he := congrArg (fun z : Space Γ (n+1) => ∑ g, val z 0 g) e
  simp only [first,spike_sum] at he
  obtain rfl : t = u := Subtype.ext (by linarith)
  refine ⟨rfl,or_iff_not_imp_left.mpr ?_,or_iff_not_imp_left.mpr ?_⟩
  · intro h
    have q : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h' => h (Subtype.ext h'))
    have hb := congrArg (fun z : Space Γ (n+1) => val z 0 b) e
    rw [first,first,spike_at] at hb
    exact spike_pos (hb.symm ▸ sub_pos.mpr q : 0 < spike a (1-t.val) b)
  · intro h
    have q : t.val ≠ 0 := fun h' => h (Subtype.ext h')
    apply ext
    intro i c
    exact mul_left_cancel₀ q (congrArg (fun z : Space Γ (n+1) => val z i.succ c) e)

lemma left (a : Γ) (x : Space Γ n) : line 0 a x = vertex (n+1) a := by
  apply ext
  intro i b
  cases i using Fin.cases
  · rw [first]; simp [val,vertex]
  · rw [later]; simp [val,vertex]

lemma right (a : Γ) (x : Space Γ n) : line 1 a x = line 1 1 x := by
  apply ext
  intro i b
  cases i using Fin.cases
  · rw [first,first]; simp [spike]
  · rw [later,later]

lemma equiv (g : Γ) (t : I) (a : Γ) (x : Space Γ n) :
    line t (g*a) (g • x) = g • line t a x := by
  apply ext
  intro i b
  rw [act]
  cases i using Fin.cases
  · rw [first,first,spike_smul]
  · rw [later,later,act]

lemma start_bij : Function.Bijective (vertex 0 : Γ → Space Γ 0) := by
  constructor
  · intro a b h
    have e : spike a 1 b = spike b 1 b := congrArg (fun z : Space Γ 0 => val z 0 b) h
    exact spike_pos (by rw [e,spike_at]; norm_num)
  · intro x
    obtain ⟨a,h⟩ := row x 0
    have s : (∑ b, val x 0 b) = 1 := by simpa [val] using x.property.2.2
    refine ⟨a,ext ?_⟩
    intro i b
    rw [show i = 0 by omega,h,s]
    rfl

variable [TopologicalSpace Γ] [DiscreteTopology Γ]
lemma line_cont : Continuous (fun p : I × Γ × Space Γ n => line p.1 p.2.1 p.2.2) := by
  classical
  apply cont
  intro i b
  cases i using Fin.cases with
  | zero =>
    simp only [first]
    have h : Continuous (fun p : I × Γ × Space Γ n => spike p.2.1 1 b) :=
      (continuous_of_discreteTopology (f := fun a => spike a 1 b)).comp continuous_snd.fst
    refine (h.mul (continuous_const (y := (1:ℝ)) |>.sub
      (continuous_subtype_val.comp continuous_fst))).congr ?_
    intro p
    unfold spike
    split <;> simp_all
  | succ i =>
    exact (continuous_subtype_val.comp continuous_fst).mul
      ((eval_cont i b).comp continuous_snd.snd)

instance compact (n : ℕ) : CompactSpace (Space Γ n) := by
  induction n with
  | zero => exact start_bij.surjective.compactSpace continuous_of_discreteTopology
  | succ n ih =>
    have h : Function.Surjective (fun p : I × Γ × Space Γ n => line p.1 p.2.1 p.2.2) := by
      intro z
      obtain ⟨t,a,x,e⟩ := line_surj z
      exact ⟨(t,a,x),e⟩
    exact h.compactSpace line_cont

def stepJoin (n : ℕ) : Orbit.Join Γ (Space Γ n) (Space Γ (n+1)) where
  left := ⟨vertex _,continuous_of_discreteTopology⟩
  right := ⟨line 1 1,line_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩
  line := ⟨fun p => line p.1 p.2.1 p.2.2,line_cont⟩
  start := left
  finish := right
  equiv := equiv
  surj z := by obtain ⟨t,a,x,e⟩ := line_surj z; exact ⟨(t,a,x),e⟩
  kernel t a x u b y := kernel t u a b x y

lemma vertex_act (g a : Γ) : vertex 0 (g*a) = g • vertex 0 a := by
  apply ext
  intro i b
  rw [show i = 0 by omega,act]
  exact spike_smul g a b 1

lemma good (R : Orbit.Rep Γ) (h : Torsion S R.E.obj) (n : ℕ) :
    Orbit.Good R (Space Γ n) S := by
  induction n with
  | zero =>
    intro T _ _ _ _ _
    let e : Γ ≃ Space Γ 0 := Equiv.ofBijective _ start_bij
    have he : Continuous e := continuous_of_discreteTopology
    have hd : Continuous e.symm := by
      apply (he.isClosedMap.isQuotientMap he e.surjective).continuous_iff.mpr
      simpa only [Equiv.symm_comp_self] using (continuous_id : Continuous (id : Γ → Γ))
    have se (a : Γ) (x : Space Γ 0) : e.symm (a • x) = a * e.symm x := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (congrArg (a • ·) (e.apply_symm_apply x).symm).trans (vertex_act a _).symm
    exact Torsion.of_surjective _ (Orbit.free_torsion R T h)
      (Orbit.map_surj R (fun p : Γ × T => (e p.1,p.2))
        ((he.comp continuous_fst).prodMk continuous_snd)
        (fun a p => Prod.ext (vertex_act a p.1) rfl)
        (fun p : Space Γ 0 × T => (e.symm p.1,p.2))
        ((hd.comp continuous_fst).prodMk continuous_snd)
        (fun a p => Prod.ext (se a p.1) rfl)
        (fun p => Prod.ext (e.apply_symm_apply p.1) rfl))
  | succ n ih => exact Orbit.join_good R _ (stepJoin n) h ih

end Weights

/-- The torsion source can depend on the level carrying a representative.
There is no required compatibility between the sections at different levels. -/
theorem Torsion.of_stage_sections (F : Spectrum.{0})
    (h : ∀ n, ∃ (E : Spectrum.{0}) (f : E ⟶ F) (s : BasedMap (F.stage n) (E.stage n)),
      Torsion S E ∧ ∀ x, f.level n (s x) = x) : Torsion S F := by
  intro j x
  obtain ⟨m,u,rfl⟩ := Concrete.colimit_exists_rep (stablePiDiagram F j) x
  obtain ⟨a⟩ := u
  obtain ⟨E,f,s,t,hs⟩ := h (tailStart j + m)
  let y := colimit.ι (stablePiDiagram E j) m (Quotient.mk' (mapLoop s a))
  obtain ⟨z,hz⟩ := t j y
  have H : stablePiMap f j y =
      colimit.ι (stablePiDiagram F j) m (Quotient.mk' a) := by
    unfold stablePiMap y
    erw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply]
    apply congrArg (colimit.ι (stablePiDiagram F j) m)
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun v => hs (a v)
  refine ⟨z,?_⟩
  erw [← H]
  let g := (stablePiMap f j).hom
  exact (map_zsmul g z.val y).symm.trans ((congrArg g hz).trans (map_zero g))

namespace Orbit
open Topology
variable {Γ : Type} [Group Γ] [Fintype Γ] (R : Rep Γ) {F : Spectrum.{0}}
    (p : R.E.obj ⟶ F)
    (inv : ∀ n a (x : X R n), p.level n (move R a n x) = p.level n x)

def project (K : Type) [TopologicalSpace K] [MulAction Γ K] [Nonempty K]
    (inv : ∀ n a (x : X R n), p.level n (move R a n x) = p.level n x) :
    spectrum R K ⟶ F where
  level n := desc R K (B := F.stage n) (n := n)
    ⟨fun z => p.level n z.2,(p.level n).hom.continuous.comp continuous_snd⟩
    (fun _ => (p.level n).point_eq) (fun a _ x => inv n a x)
  commute n t z := by
    obtain ⟨k,x,rfl⟩ := tag_cases R K n z
    exact p.commute n t x

/-- The raw parameters can retain a frame even over the collapsed locus.
Only nonbased collisions have to respect the simultaneous group action. -/
structure Chart (n : ℕ) where
  A : Type
  [top : TopologicalSpace A]
  lift : C(A,X R n)
  quotient : IsQuotientMap (fun a => p.level n (lift a))
  based : ∀ a, p.level n (lift a) = (F.stage n).point → lift a = (X R n).point
  size : ℕ
  order : C(A,Weights.Space Γ size)
  fibers : ∀ a b, p.level n (lift a) = p.level n (lift b) →
    p.level n (lift a) ≠ (F.stage n).point →
    ∃ g : Γ, order b = g • order a ∧ lift b = move R g n (lift a)

attribute [instance] Chart.top

lemma local_section (n : ℕ) (C : Chart R p n) :
    ∃ s : BasedMap (F.stage n) (stage R (Weights.Space Γ C.size) n),
      ∀ x, (project R p (Weights.Space Γ C.size) inv).level n (s x) = x := by
  let u (a : C.A) := p.level n (C.lift a)
  let v (a : C.A) := tag R _ n (C.order a) (C.lift a)
  have cv : Continuous v := (tag_q R (Weights.Space Γ C.size) n).continuous.comp
    (C.order.continuous.prodMk C.lift.continuous)
  have zero (a : C.A) (h : u a = (F.stage n).point) :
      v a = (stage R (Weights.Space Γ C.size) n).point := by
    unfold v
    rw [C.based a h,tag_point]
  have eq (a b : C.A) (h : u a = u b) : v a = v b := by
    by_cases ha : u a = (F.stage n).point
    · exact (zero a ha).trans (zero b (h.symm.trans ha)).symm
    obtain ⟨g,e,f⟩ := C.fibers a b h ha
    unfold v
    rw [e,f,tag_act]
  let choose : F.stage n → C.A := Function.surjInv C.quotient.surjective
  have right : Function.RightInverse choose u := Function.rightInverse_surjInv C.quotient.surjective
  have cont : Continuous (fun z => v (choose z)) :=
    C.quotient.continuous_iff.mpr (cv.congr fun a => eq a (choose (u a)) (right _).symm)
  exact ⟨⟨⟨_,cont⟩,zero _ (right _)⟩,right⟩

include inv in
/-- Torsion descends from an ordered spectrum along a finite orbit projection
with local orderings at each level. No group order is inverted. -/
theorem descend (h : Torsion S R.E.obj) (cover : ∀ n, Nonempty (Chart R p n)) :
    Torsion S F := by
  letI : TopologicalSpace Γ := ⊥
  letI : DiscreteTopology Γ := ⟨rfl⟩
  apply Torsion.of_stage_sections
  intro n
  obtain ⟨C⟩ := cover n
  obtain ⟨s,hs⟩ := local_section R p inv n C
  exact ⟨_,project R p (Weights.Space Γ C.size) inv,s,
    Good.torsion R _ (Weights.good R h C.size),hs⟩

end Orbit

namespace Frames
variable {k n a : ℕ}

lemma positive (k n : ℕ) : 0 < Fintype.card ↥(centers k n) := by
  obtain ⟨x,hx,_⟩ := (net k n).choose_spec 0 (Metric.mem_closedBall_self zero_le_one)
  exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩

def slots (k n : ℕ) := Fintype.card ↥(centers k n) - 1

def enumerate (k n : ℕ) : Fin (slots k n + 1) ≃ ↥(centers k n) :=
  (finCongr (show slots k n + 1 = Fintype.card ↥(centers k n) from Nat.sub_add_cancel
    (positive k n))).trans (Fintype.equivFin _).symm

def ordering (e : Fin k ↪ Fin a) (p : Total a n) : Weights.Space (Perm k) (slots k n) :=
  ⟨fun i g => coordinate (columns e p) (enumerate k n i).val g,
    fun _ _ => coordinate_nonneg _ _ _ _,
    fun _ _ _ hu hv => coordinate_unique _ _ _ hu hv,by
      rw [Equiv.sum_comp (enumerate k n) (fun c => ∑ g, coordinate (columns e p) c.val g)]
      simpa only [Finset.attach_eq_univ,Finset.sum_attach] using
        (Finset.sum_attach (centers k n) (fun c => ∑ g, coordinate (columns e p) c g)).trans
        (partition e p)⟩

lemma ordering_cont (e : Fin k ↪ Fin a) : Continuous (ordering (n := n) e) :=
  Weights.cont fun i g => coordinate_cont e _ g

lemma ordering_act (e : Fin k ↪ Fin a) (p q : Total a n) (g : Perm k)
    (h : columns e q = columns e p ∘ g.symm) : ordering e q = g • ordering e p := by
  apply Weights.ext
  intro i b
  rw [Weights.act]
  change coordinate (columns e q) _ b = coordinate (columns e p) _ _
  rw [h,equivariant]
  rfl

end Frames

namespace Factor
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    {A : Sp.{0}} [MonObj A] (G : FilteredFree d s A S) (r : ℕ)

lemma small (n : ℕ) (hn : n ≤ r) : Subsingleton ((target G r).stage n) := by
  have old (x : stageAt G (r+1) n) : embed G (r+1) n x ∈ Set.range (embed G r n) := by
    obtain ⟨w,_,he⟩ := (G.image (r+1) n _).mp ⟨x,rfl⟩
    rcases weight_bound (d := d) (s := s) w with hw|hw
    · exact (G.image r n _).mpr ⟨w,hw.trans hn,he⟩
    · have hv := (congrArg (ev d G.model n) hw).trans (ev_point d G.model n)
      rw [← he]
      exact ⟨_,(embed G r n).point_eq.trans hv.symm⟩
  have all (x : stageAt G (r+1) n) : x ∈ Set.range (up G r n).hom := by
    obtain ⟨y,hy⟩ := old x
    exact ⟨y,G.injective (r+1) n ((embed_up G r y).trans hy)⟩
  constructor
  rintro ⟨x⟩ ⟨y⟩
  exact Quot.sound ⟨all x,all y⟩

open Topology in
structure Presentation (R : Orbit.Rep (Frames.Perm (r+1))) (p : R.E.obj ⟶ target G r)
    (n : ℕ) where
  B : Type
  [top : TopologicalSpace B]
  arity : ℕ
  columns : Fin (r+1) ↪ Fin arity
  frame : C(B, Total arity n)
  lift : C(B,Orbit.X R n)
  quotient : IsQuotientMap (fun b => p.level n (lift b))
  based : ∀ b, p.level n (lift b) = ((target G r).stage n).point → lift b = (Orbit.X R n).point
  fibers : ∀ b c, p.level n (lift b) = p.level n (lift c) →
    p.level n (lift b) ≠ ((target G r).stage n).point →
    ∃ g : Frames.Perm (r+1), Frames.columns columns (frame c) =
      Frames.columns columns (frame b) ∘ g.symm ∧ lift c = Orbit.move R g n (lift b)

attribute [instance] Presentation.top

def Presentation.chart {R : Orbit.Rep (Frames.Perm (r+1))} {p : R.E.obj ⟶ target G r}
    {n : ℕ} (C : Presentation G r R p n) : Orbit.Chart R p n where
  A := C.B
  lift := C.lift
  quotient := C.quotient
  based := C.based
  size := Frames.slots (r+1) n
  order := ⟨fun b => Frames.ordering C.columns (C.frame b),
    (Frames.ordering_cont C.columns).comp C.frame.continuous⟩
  fibers a b h e := by
    obtain ⟨g,he,hg⟩ := C.fibers a b h e
    exact ⟨g,Frames.ordering_act _ _ _ _ he,hg⟩

theorem orbit_torsion (R : Orbit.Rep (Frames.Perm (r+1))) (p : R.E.obj ⟶ target G r)
    (inv : ∀ n a (x : Orbit.X R n), p.level n (Orbit.move R a n x) = p.level n x)
    (h : Torsion S R.E.obj)
    (present : ∀ n, r < n → Nonempty (Presentation G r R p n)) :
    Torsion S (target G r) := by
  apply Orbit.descend R p inv h
  intro n
  rcases lt_or_ge r n with hn|hn
  · obtain ⟨C⟩ := present n hn
    exact ⟨Presentation.chart G r C⟩
  · have := small G r n hn
    refine ⟨{
      A := (target G r).stage n
      lift := ContinuousMap.const _ (Orbit.X R n).point
      quotient := ?_
      based := fun _ _ => rfl
      size := 0
      order := ContinuousMap.const _ (Weights.vertex 0 1)
      fibers := fun a b _ ha => (ha (Subsingleton.elim _ _)).elim }⟩
    convert Topology.IsQuotientMap.id (X := (target G r).stage n) using 1

end Factor

namespace Ordered
open Topology
open private collapse_isCGWH weakHausdorff_prod isClosed_point compactlyGenerated_prod_compact from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private wedgeSpace_isCGWH rawWedgeDesc from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

variable {k : ℕ} (q : Fin k → Den S)

instance labelsCompact : CompactSpace (Labels q) := by
  let _ : ∀ i, CompactSpace (Y (q i).val) := fun i => (cylinderTopology _).1
  exact inferInstanceAs (CompactSpace (∀ i, Y (q i).val))

instance labelsHausdorff : T2Space (Labels q) := by
  let _ : ∀ i, T2Space (Y (q i).val) := fun i => (cylinderTopology _).2.1
  exact inferInstanceAs (T2Space (∀ i, Y (q i).val))


lemma edge_closed : IsClosed {y | edge q y} := by
  simp only [edge,Set.setOf_exists]
  exact isClosed_iUnion_of_finite fun i => (track_closed _).isClosed_range.preimage (continuous_apply i)

variable (X : BasedSpace.{0})
def null (z : X × Labels q) := z.1 = X.point ∨ edge q z.2
def space := based (Quot (collapseRel (null q X)))
  (Quot.mk _ (X.point,fun i => (Y (q i).val).point))
def mk (x : X) (y : Labels q) : space q X := Quot.mk _ (x,y)
lemma mk_q : IsQuotientMap (fun z : X × Labels q => mk q X z.1 z.2) := isQuotientMap_quot_mk
lemma kill {x : X} {y : Labels q} (h : x = X.point ∨ edge q y) :
    mk q X x y = (space q X).point := Quot.sound ⟨h,Or.inl rfl⟩

lemma good (h : IsCGWH X) : IsCGWH (space q X) := by
  have := h.1
  have : UCompactlyGeneratedSpace.{0} (X × Labels q) := compactlyGenerated_prod_compact _
  exact collapse_isCGWH (s := null q X) (weakHausdorff_prod h.2 weakHausdorff_of_t2)
    (((isClosed_point h.2 X.point).preimage continuous_fst).union
      ((edge_closed q).preimage continuous_snd))

def desc {Z : BasedSpace.{0}} (f : C(X × Labels q,Z))
    (h : ∀ x y, x = X.point ∨ edge q y → f (x,y) = Z.point) :
    BasedMap (space q X) Z :=
  ⟨⟨Quot.lift f (fun a b e => (h a.1 a.2 e.1).trans (h b.1 b.2 e.2).symm),
    continuous_quot_lift _ f.continuous⟩,h _ _ (Or.inl rfl)⟩

variable (E : Spectrum.{0})

def bond (n : ℕ) : C(I × space q (E.stage n),space q (E.stage (n+1))) := by
  let f : C(I × (E.stage n × Labels q),space q (E.stage (n+1))) :=
    ⟨fun p => mk q _ (E.structureMap n (suspMk _ p.1 p.2.1)) p.2.2,
      (mk_q q _).continuous.comp (((E.structureMap n).hom.continuous.comp
        ((continuous_suspMk _).comp (continuous_fst.prodMk continuous_snd.fst))).prodMk
        continuous_snd.snd)⟩
  have h (t : I) (z : E.stage n × Labels q) (e : null q (E.stage n) z) :
      f (t,z) = (space q (E.stage (n+1))).point := by
    apply kill
    exact e.imp_left (fun hx => (congrArg (E.structureMap n).hom
      (suspMk_eq_point (Or.inr (Or.inr hx)))).trans (E.structureMap n).point_eq)
  exact liftInterval f (fun t a b e => (h t a e.1).trans (h t b e.2).symm)

def tensor : Spectrum.{0} where
  stage n := space q (E.stage n)
  structureMap n := suspDesc (bond q E n) (by
    rintro ⟨t,z⟩ h
    change t = 0 ∨ t = 1 ∨ z = (space q (E.stage n)).point at h
    rcases or_assoc.mpr h with ht|rfl
    · obtain ⟨⟨x,y⟩⟩ := z
      change mk q _ (E.structureMap n (suspMk _ t x)) y = _
      rw [suspMk_eq_point (ht.imp_right Or.inl),BasedMap.point_eq]
      exact kill _ _ (Or.inl rfl)
    · change mk q _ (E.structureMap n (suspMk _ t (E.stage n).point)) _ = _
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)),BasedMap.point_eq]
      exact kill _ _ (Or.inl rfl))

lemma tensor_mk (n : ℕ) (t : I) (x : E.stage n) (y : Labels q) :
    (tensor q E).structureMap n (suspMk _ t (mk q _ x y)) =
      mk q _ (E.structureMap n (suspMk _ t x)) y := rfl

section
variable (w : Fin (k+1) → Den S)
abbrev tail := fun i : Fin k => w i.succ
abbrev Y₀ := Y (w 0).val
def add (y : Y₀ w) (z : Labels (tail w)) : Labels w := Fin.cons y z

lemma add_cont : Continuous (fun p : Y₀ w × Labels (tail w) => add w p.1 p.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_fst
  | succ i => exact (continuous_apply i).comp continuous_snd

lemma edge_add (y : Y₀ w) (z : Labels (tail w)) :
    edge w (add w y z) ↔ y ∈ Set.range (track (w 0).val 1).hom ∨ edge (tail w) z := by
  unfold edge
  exact Fin.exists_fin_succ

def put (y : Y₀ w) : BasedMap (space (tail w) X) (space w X) :=
  desc (tail w) X ⟨fun p => mk w X p.1 (add w y p.2),
    (mk_q w X).continuous.comp (continuous_fst.prodMk
      ((add_cont w).comp (continuous_const.prodMk continuous_snd)))⟩
    (fun x z h => kill _ _ (h.imp_right fun e => (edge_add w y z).mpr (Or.inr e)))

lemma put_cont : Continuous (fun p : space (tail w) X × Y₀ w => put X w p.2 p.1) := by
  have : CompactSpace (Y₀ w) := (cylinderTopology _).1
  have : T2Space (Y₀ w) := (cylinderTopology _).2.1
  apply (mk_q (tail w) X).continuous_lift_prod_left
  exact (mk_q w X).continuous.comp (continuous_fst.fst.prodMk
    ((add_cont w).comp (continuous_snd.prodMk continuous_fst.snd)))

def flatten : BasedMap (Letter.reduced (w 0).val (space (tail w) X)) (space w X) := by
  let f (z : space (tail w) X × Y₀ w) := put X w z.2 z.1
  have vanish (p) (h : Letter.dead (w 0).val (space (tail w) X) p) : f p = (space w X).point := by
    rcases p with ⟨a,y⟩
    change a = (space (tail w) X).point ∨ y ∈ Set.range (track (w 0).val 1).hom at h
    rcases h with rfl|h
    · exact (put X w y).point_eq
    obtain ⟨⟨x,z⟩⟩ := a
    exact kill w X (x := x) (y := add w y z) (Or.inr ((edge_add w _ _).mpr (Or.inl h)))
  exact ⟨⟨Quot.lift f (fun a b h => (vanish a h.1).trans (vanish b h.2).symm),
    continuous_quot_lift _ (put_cont X w)⟩,(put X w _).point_eq⟩

def separate : BasedMap (space w X) (Letter.reduced (w 0).val (space (tail w) X)) := by
  refine desc w X ⟨fun p => Letter.mk (w 0).val _
    (mk (tail w) X p.1 (Fin.tail p.2)) (p.2 0),continuous_quot_mk.comp
      (((mk_q (tail w) X).continuous.comp (continuous_fst.prodMk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))).prodMk
        ((continuous_apply 0).comp continuous_snd))⟩ ?_
  intro x y h
  apply Letter.kill
  have e : edge w y ↔ y 0 ∈ Set.range (track (w 0).val 1).hom ∨ edge (tail w) (Fin.tail y) :=
    Fin.exists_fin_succ
  rcases h with h|h
  · exact Or.inl (kill _ _ (Or.inl h))
  rcases e.mp h with h|h
  · exact Or.inr h
  · exact Or.inl (kill _ _ (Or.inr h))

def combine : Letter.tensor (w 0).val (tensor (tail w) E) ⟶ tensor w E where
  level n := flatten (E.stage n) w
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro ⟨⟨⟨x,v⟩⟩,y⟩
    change flatten (E.stage (n+1)) w ((Letter.tensor (w 0).val (tensor (tail w) E)).structureMap n
      (suspMk _ t (Letter.mk _ _ (mk (tail w) _ x v) y))) = _
    rw [Letter.tensor_mk]
    rfl

theorem tensor_torsion : Torsion S (tensor w E) := by
  apply Torsion.of_surjective (combine E w)
    (Letter.tensor_torsion _ _ (w 0).property)
  apply Double.level_sections
  intro n
  refine ⟨separate (E.stage n) w,?_⟩
  rintro ⟨⟨x,y⟩⟩
  exact congrArg (mk w (E.stage n) x) (Fin.cons_self_tail y)

end

variable (R : Orbit.Rep (Frames.Perm k))

def permute (g : Frames.Perm k) :
    tensor q R.E.obj ⟶ tensor (q ∘ g.symm) R.E.obj where
  level n := by
    refine desc q (R.E.obj.stage n) ⟨fun z =>
      mk (q ∘ g.symm) _ (Orbit.move R g n z.1) (fun i => z.2 (g.symm i)),
      (mk_q _ _).continuous.comp (((Orbit.move R g n).hom.continuous.comp continuous_fst).prodMk
        (continuous_pi fun i => (continuous_apply (g.symm i)).comp continuous_snd))⟩ ?_
    intro x y h
    apply kill
    rcases h with rfl|⟨j,hj⟩
    · exact .inl (BasedMap.point_eq _)
    · right
      refine ⟨g j,?_⟩
      exact (show ∀ i, i = j → y i ∈ Set.range (track (q i).val 1).hom from
        fun i e => e.symm ▸ hj) _ (g.symm_apply_apply j)
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro ⟨x,y⟩
    exact congrArg (fun a => mk (q ∘ g.symm) _ a (fun i => y (g.symm i))) ((R.act g).commute n t x)

def allTuples (S : Submonoid ℤ) : ConvenientSpectrum.{0} :=
  ⟨wedge (fun w : Fin k → Den S => tensor w R.E.obj),
    fun n => wedgeSpace_isCGWH (fun w => space w (R.E.obj.stage n))
      (fun w => good w _ (R.E.property n))⟩

def tagged (n : ℕ) (x : R.E.obj.stage n) (y : Labels q) : ((allTuples R S).obj.stage n) :=
  (wedgeSummand (fun w : Fin k → Den S => tensor w R.E.obj) q).level n (mk q _ x y)

def action (S : Submonoid ℤ) (g : Frames.Perm k) :
    (allTuples R S).obj ⟶ (allTuples R S).obj :=
  rawWedgeDesc (fun q => permute q R g ≫ wedgeSummand
    (fun w : Fin k → Den S => tensor w R.E.obj) (q ∘ g.symm))

lemma action_tagged (g : Frames.Perm k) (n : ℕ) (x : R.E.obj.stage n) (y : Labels q) :
    (action R S g).level n (tagged q R n x y) =
      tagged (q ∘ g.symm) R n (Orbit.move R g n x) (fun i => y (g.symm i)) := rfl

lemma tagged_ext {F : Spectrum.{0}} {f g : (allTuples R S).obj ⟶ F}
    (h : ∀ (q : Fin k → Den S) n x y,
      f.level n (tagged q R n x y) = g.level n (tagged q R n x y)) : f = g := by
  apply SpectrumMap.ext
  intro n z
  refine Quot.inductionOn z ?_
  rintro (⟨⟨⟩⟩|⟨⟨q,⟨⟨x,y⟩⟩⟩⟩)
  · exact (f.level n).point_eq.trans (g.level n).point_eq.symm
  · exact h q n x y

def rep (S : Submonoid ℤ) : Orbit.Rep (Frames.Perm k) where
  E := allTuples R S
  act := action R S
  unit := by
    apply tagged_ext
    intro q n x y
    rw [action_tagged,Orbit.one_move]
    rfl
  mul g h := by
    apply tagged_ext
    intro q n x y
    change (action R S (g*h)).level n (tagged q R n x y) =
      (action R S g).level n ((action R S h).level n (tagged q R n x y))
    rw [action_tagged,action_tagged,action_tagged,Orbit.mul_move]
    rfl

theorem torsion {r : ℕ} (R : Orbit.Rep (Frames.Perm (r+1))) :
    Torsion S (rep R S).E.obj := by
  apply Torsion.wedges (fun w : Fin (r+1) → Den S => tensor w R.E.obj)
  · intro w n
    have h : IsCGWH ((tensor w R.E.obj).stage n) := good w _ (R.E.property n)
    have := h.1
    exact ⟨isClosed_point h.2⟩
  · intro w
    exact tensor_torsion R.E.obj w

/-- An evaluation of tuples in a target spectrum, specified before quotienting
the basepoint and the attaching faces. -/
structure Evaluation (S : Submonoid ℤ) (F : Spectrum.{0}) where
  value : ∀ (q : Fin k → Den S) (n : ℕ), C(R.E.obj.stage n × Labels q,F.stage n)
  collapse : ∀ q n x y, x = (R.E.obj.stage n).point ∨ edge q y →
    value q n (x,y) = (F.stage n).point
  natural : ∀ q n t x y, value q (n+1) (R.E.obj.structureMap n (suspMk _ t x),y) =
    F.structureMap n (suspMk _ t (value q n (x,y)))
  invariant : ∀ (g : Frames.Perm k) q n x y,
    value (q ∘ g.symm) n (Orbit.move R g n x,fun i => y (g.symm i)) = value q n (x,y)

namespace Evaluation
variable {R} {F : Spectrum.{0}} (e : Evaluation R S F)
def component (q : Fin k → Den S) : tensor q R.E.obj ⟶ F where
  level n := desc _ _ (e.value q n) (e.collapse q n)
  commute n t z := by
    refine Quot.inductionOn z ?_
    rintro ⟨x,y⟩
    exact e.natural q n t x y

def project : (rep R S).E.obj ⟶ F := rawWedgeDesc (component e)

lemma project_tag (w : Fin k → Den S) (n : ℕ) (x : R.E.obj.stage n) (y : Labels w) :
    e.project.level n (tagged w R n x y) = e.value w n (x,y) := rfl

lemma project_inv (n : ℕ) (a : Frames.Perm k) (z : Orbit.X (rep R S) n) :
    e.project.level n (Orbit.move (rep R S) a n z) = e.project.level n z := by
  have eq : action R S a ≫ e.project = e.project := by
    apply tagged_ext
    intro w m x y
    exact e.invariant a w m x y
  exact congrArg (fun f : (rep R S).E.obj ⟶ F => f.level n z) eq
end Evaluation
end Ordered

namespace Factor
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    {A : Sp.{0}} [MonObj A] (G : FilteredFree d s A S) (r : ℕ)

theorem ordered_torsion (R : Orbit.Rep (Frames.Perm (r+1)))
    (e : Ordered.Evaluation R S (target G r))
    (present : ∀ n, r < n → Nonempty (Presentation G r (Ordered.rep R S) e.project n)) :
    Torsion S (target G r) :=
  orbit_torsion G r _ e.project e.project_inv (Ordered.torsion R) present
end Factor

namespace Normal
open Ordered (Den Labels)
open Factor (prod)
open IndexGeometry.TOP05.Convolution (re un unRe)
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    {A : Sp.{0}} [MonObj A] (h : Coherent d s) (M : Model s A S)
    {n k m : ℕ}


lemma length (v : Fin k → Label S) : weight (word s A k v) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [word,weight,ih,weight]

variable (d)
def value (v : Fin k → Label S) (x : A.val.level m) :=
  (prod d M.X).pair k m (interpret d M (word s A k v))
    ((show Map _ _ from M.k).level m x)

variable {d}
include h
lemma reassoc (x : M.X.val.level k) (y : M.X.val.level 1) (z : M.X.val.level m) :
    (prod d M.X).pair k (1+m) x ((prod d M.X).pair 1 m y z) =
      M.X.val.act (un k 1 m)
        ((prod d M.X).pair (k+1) m ((prod d M.X).pair k 1 x y) z) := by
  obtain ⟨_,rfl,eq⟩ := Factor.assoc h M.X k 1 m
  rw [eq,← M.X.property.composition,unRe,M.X.property.identity]

lemma add_letter (v : Fin k → Label S) (x : A.val.level m) (a : Label S) :
    ∃ j : J (k+1+m) (1+(k+m)),
      (prod d M.X).pair 1 (k+m) (M.attach a.1.val a.1.property a.2) (value d M v x) =
        M.X.val.act j (value d M (Fin.snoc v a) x) := by
  obtain ⟨i,h1⟩ := Factor.swap h M.X 1 (k+m)
  obtain ⟨j,h2⟩ := Factor.swap h M.X m 1
  obtain ⟨l,_,h3⟩ := Factor.assoc h M.X k m 1
  refine ⟨compose i (compose l (compose (directSum (unit k) j) (un k 1 m))),?_⟩
  let b := interpret d M (word s A k v)
  let y := M.attach a.1.val a.1.property a.2
  let z := (show Map _ _ from M.k).level m x
  let P := prod d M.X
  have H := P.nat (unit k) j b (P.pair 1 m y z)
  rw [M.X.property.identity] at H
  have e : value d M (Fin.snoc v a) x = P.pair (k+1) m (P.pair k 1 b y) z := by
    unfold value
    rw [word,Fin.init_snoc]
    let f (u : Label S) := P.pair (k+1) m (P.pair k 1 b (M.attach _ u.1.property u.2)) z
    exact congrArg f (Fin.snoc_last (α := fun _ : Fin (k+1) => Label S) a v)
  rw [e,h1]
  change M.X.val.act i (P.pair (k+m) 1 (P.pair k m b z) y) = _
  rw [h3,h2,H,reassoc h M,M.X.property.composition,M.X.property.composition,
    M.X.property.composition]

lemma old (w : Word A S n) (hw : weight w = 0) :
    ∃ x, (show Map _ _ from M.k).level n x = interpret d M w := by
  let z : Part d s A S 0 n := ⟨wordClass (d := d) (s := s) w,w,hw.le,rfl⟩
  obtain ⟨x,hx⟩ := stageZero_surj (A := A) (S := S) h n z
  exact ⟨x,congrArg (fun y => ev d M n (forgetPoint (d := d) (s := s)
    (A := A) (S := S) (r := 0) y)) hx⟩

theorem form (w : Word A S n) (hw : weight w = k) :
    ∃ (m : ℕ) (i : J (k+m) n) (v : Fin k → Label S) (x : A.val.level m),
      interpret d M w = M.X.val.act i (value d M v x) := by
  induction k generalizing n with
  | zero =>
    obtain ⟨x,hx⟩ := old h M w hw
    obtain ⟨i,hi⟩ := Factor.swap h M.X n 0
    refine ⟨n,i,Fin.elim0,x,?_⟩
    have e : interpret d M (.old (generator s A)) = generator s M.X :=
      congrArg (fun f : 𝟙_ Sp.{0} ⟶ M.X => (show Map _ _ from f).level 0
        (s 0 ⟨unit 0⟩)) (IsMonHom.one_hom M.k)
    unfold value
    rw [word,e,← hi,Factor.right h,hx]
  | succ k ih =>
    obtain ⟨q,hq,y,l,w',i,hv,he⟩ := Factor.splitWord h M w (by omega)
    obtain ⟨m,j,v,x,ex⟩ := ih w' (by omega)
    obtain ⟨u,hu⟩ := add_letter h M v x ⟨⟨q,hq⟩,y⟩
    refine ⟨m,compose i (compose (directSum (unit 1) j) u),Fin.snoc v ⟨⟨q,hq⟩,y⟩,x,?_⟩
    have H := (prod d M.X).nat (unit 1) j (M.attach q hq y) (value d M v x)
    rw [M.X.property.identity] at H
    rw [he,ex,H,hu,M.X.property.composition,M.X.property.composition]

omit h
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
variable (d)

def block (q : Fin k → Den S) (y : Labels q) :=
  interpret d M (word s A k (assemble q y))

lemma block_step (q : Fin (k+1) → Den S) (y : Labels q) :
    block d M q y = (prod d M.X).pair k 1
      (block d M (fun i => q i.castSucc) (fun i => y i.castSucc))
      (M.attach _ (q (Fin.last k)).property (y (Fin.last k))) := rfl

lemma block_cont (q : Fin k → Den S) : Continuous (block d M q) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    let q' : Fin k → Den S := fun i => q i.castSucc
    have c : Continuous (fun y : Labels q => block d M q' (fun i => y i.castSucc)) :=
      (ih q').comp (continuous_pi fun i => continuous_apply i.castSucc)
    have b := (M.attach _ (q (Fin.last k)).property).hom.continuous.comp
      (show Continuous (fun y : Labels q => y (Fin.last k)) from continuous_apply _)
    exact ((prod d M.X).cont k 1).comp (@intoK.{0} (Labels q)
      (M.X.val.level k × M.X.val.level 1) _ instTopologicalSpaceProd _ _ (c.prodMk b))

lemma edge_lower (q : Fin k → Den S) (y : Labels q) (hy : Ordered.edge q y) :
    ∃ v : Word A S k, weight v < k ∧ interpret d M v = block d M q y := by
  induction k with
  | zero => exact Fin.elim0 hy.choose
  | succ k ih =>
    let q' : Fin k → Den S := fun i => q i.castSucc
    let y' : Labels q' := fun i => y i.castSucc
    let l := Fin.last k
    rw [block_step]
    obtain ⟨j,hj⟩ := hy
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i,rfl⟩|rfl
    · obtain ⟨v,hv,he⟩ := ih q' y' ⟨i,hj⟩
      refine ⟨.mul v (.letter _ (q l).property (y l)),Nat.succ_lt_succ hv,?_⟩
      exact congrArg (fun u => (prod d M.X).pair k 1 u (M.attach _ (q l).property (y l))) he
    · obtain ⟨x,hx⟩ := hj
      refine ⟨.mul (word s A k (assemble q' y')) (.old (unitCircle s A x)),?_,?_⟩
      · rw [weight,length,weight]
        omega
      have e := congrArg (fun f : BasedMap Attachment.K (M.X.val.level 1) => f x)
        (M.edge _ (q l).property)
      change M.attach _ (q l).property (track _ 1 x) = _ at e
      rw [hx] at e
      exact congrArg ((prod d M.X).pair k 1 (block d M q' y')) e.symm

variable {d} (G : FilteredFree d s A S) (r : ℕ)
open Factor
abbrev Parameters (A : Sp.{0}) (q : Fin k → Den S) (m n : ℕ) :=
  J (k+m) n × Labels q × A.val.level m

def eval (q : Fin k → Den S) (m n : ℕ) (z : Parameters A q m n) : G.model.X.val.level n :=
  G.model.X.val.act z.1 (value d G.model (assemble q z.2.1) z.2.2)

lemma eval_mem (q : Fin k → Den S) (m n : ℕ) (z : Parameters A q m n) :
    eval G q m n z ∈ Set.range (embed G k n) := by
  apply (G.image k n _).mpr
  refine ⟨.move z.1 (.mul (word s A k (assemble q z.2.1)) (.old z.2.2)),?_,rfl⟩
  rw [weight,weight,length,weight,add_zero]

lemma eval_cont (q : Fin k → Den S) (m n : ℕ) : Continuous (eval G q m n) := by
  have := (A.property.convenient m).1
  have := LevelModel.compactLeft (Labels q) (A.val.level m)
  have c : Continuous (fun z : Labels q × A.val.level m =>
      value d G.model (assemble q z.1) z.2) :=
    ((prod d G.model.X).cont k m).comp (@intoK.{0} (Labels q × A.val.level m)
      (G.model.X.val.level k × G.model.X.val.level m) _ instTopologicalSpaceProd _ _
      (((block_cont d G.model q).comp continuous_fst).prodMk
        (((show Map _ _ from G.model.k).level m).hom.continuous.comp continuous_snd)))
  exact (G.model.X.property.continuous _ _).comp (continuous_fst.prodMk (c.comp continuous_snd))

def raw (q : Fin (r+1) → Den S) (m n : ℕ) (z : Parameters A q m n) : layer G r n :=
  project G r (eval G q m n z)

lemma raw_cont (q : Fin (r+1) → Den S) (m n : ℕ) : Continuous (raw G r q m n) := by
  have := (A.property.convenient m).1
  have := LevelModel.compactLeft (Labels q) (A.val.level m)
  have := LevelModel.compactLeft (J (r+1+m) n) (Labels q × A.val.level m)
  exact continuous_quot_mk.comp (retract_cont G _ (eval_cont G q m n) (eval_mem G q m n))

lemma raw_edge (q : Fin (r+1) → Den S) (i : J (r+1+m) n) (y : Labels q)
    (x : A.val.level m) (hy : Ordered.edge q y) :
    raw G r q m n (i,y,x) = (layer G r n).point := by
  obtain ⟨v,hv,he⟩ := edge_lower d G.model q y hy
  apply project_old
  apply (G.image r n _).mpr
  refine ⟨.move i (.mul v (.old x)),?_,?_⟩
  · rw [weight,weight,weight]
    omega
  exact congrArg (fun z => G.model.X.val.act i ((prod d G.model.X).pair _ m z
    ((show Map _ _ from G.model.k).level m x))) he

include h in
lemma raw_cover (z : layer G r n) (hz : z ≠ (layer G r n).point) :
    ∃ (q : Fin (r+1) → Den S) (m : ℕ) (i : Total (r+1+m) n)
      (y : Labels q) (x : A.val.level m),
      raw G r q m n (OnePoint.some i,y,x) = z := by
  obtain ⟨u⟩ := z
  obtain ⟨w,hw,e⟩ := (G.image (r+1) n _).mp ⟨u,rfl⟩
  have ep : project G r (interpret d G.model w) = (Quot.mk _ u : layer G r n) := by
    unfold project
    rw [e,retract_embed]
  have len : weight w = r+1 := by
    by_contra ne
    exact hz (ep.symm.trans (project_old G r ((G.image r n _).mpr
      ⟨w,by omega,rfl⟩)))
  obtain ⟨m,i,v,x,ev⟩ := form h G.model w len
  rw [ev] at ep
  cases i with
  | none =>
    erw [G.model.X.property.infinity] at ep
    exact False.elim (hz (ep.symm.trans (project_old G r ⟨_,(embed G r n).point_eq⟩)))
  | some i =>
    refine ⟨fun j => (v j).1,m,i,fun j => (v j).2,x,?_⟩
    exact ep

end Normal

namespace Coefficient
open IndexGeometry.TOP05.Convolution (jext sends sUnit)
variable {n k m : ℕ}


lemma perm_sends (g : Frames.Perm k) (v : V k) :
    sends (perm g) v (axes g v) := ⟨_,rfl,zero_add _⟩

lemma perm_mul (a b : Frames.Perm k) : perm (a*b) = compose (perm b) (perm a) := by
  apply jext
  intro v
  refine ⟨_,perm_sends _ _,?_⟩
  have e : axes (a*b) v = axes b (axes a v) := by
    ext i
    rfl
  rw [e]
  exact (perm_sends a v).comp (perm_sends b _)

lemma perm_one : perm (1 : Frames.Perm k) = unit k := by
  apply jext
  intro v
  refine ⟨_,perm_sends _ _,?_⟩
  have e : axes 1 v = v := by ext i; rfl
  rw [e]
  exact sUnit _

def two : Spaces.Objects.{0} :=
  ⟨based Bool false,inferInstanceAs (UCompactlyGeneratedSpace.{0} Bool),
    weakHausdorff_of_t2 (A := Bool)⟩
abbrev free (k : ℕ) := Enriched.F two k
def gen (k : ℕ) : (free k).val.level k := Enriched.cell two (unit k) true

def changeBasis (g : Frames.Perm k) : Map (free k) (free k) :=
  Enriched.freeLift (K := two) (a := k) (X := free k)
    ⟨⟨fun b => Enriched.cell two (perm g) b,
      (Enriched.cellQ two).continuous.comp (continuous_const.prodMk continuous_id)⟩,
      Enriched.cellBase two _ _ (Or.inr rfl)⟩

lemma basis_cell (g : Frames.Perm k) (i : J k n) (b : two.val) :
    (changeBasis g).level n (Enriched.cell two i b) = Enriched.cell two (compose i (perm g)) b := rfl

lemma basis_one : (show free k ⟶ free k from changeBasis 1) = 𝟙 (free k) := by
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro z
  obtain ⟨⟨i,b⟩,rfl⟩ := (Enriched.cellQ (a := k) (b := n) two).surjective z
  exact congrArg (fun j => Enriched.cell two j b) (by rw [perm_one,compose_unit] :
    compose i (perm 1) = i)

lemma basis_mul (a b : Frames.Perm k) : (show free k ⟶ free k from changeBasis (a*b)) =
    (show free k ⟶ free k from changeBasis b) ≫ (show free k ⟶ free k from changeBasis a) := by
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro z
  obtain ⟨⟨i,y⟩,rfl⟩ := (Enriched.cellQ (a := k) (b := n) two).surjective z
  exact congrArg (fun j => Enriched.cell two j y) (by rw [perm_mul,compose_assoc] :
    compose i (perm (a*b)) = compose (compose i (perm b)) (perm a))

variable [MonoidalCategory Sp.{0}] (A : Sp.{0})

def rep (k : ℕ) : Orbit.Rep (Frames.Perm k) where
  E := restrict (free k ⊗ A)
  act a := (restriction.map ((show free k ⟶ free k from changeBasis a) ▷ A)).hom
  unit := by rw [basis_one,id_whiskerRight]; rfl
  mul a b := by rw [basis_mul,comp_whiskerRight]; rfl

open Topology LevelModel
open IndexGeometry.TOP05.Convolution (onCell pairing actP iq)
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

def readFrame (k n : ℕ) : (free k).val.level n → J k n :=
  onCell two ∞ (fun j b => if (show Bool from b) then j else ∞) (by
    intro j b h
    rcases h with rfl|rfl
    · simp
    · rfl)

omit [MonoidalCategory Sp.{0}] in
lemma read_cont (k n : ℕ) : Continuous (readFrame k n) := by
  apply (Enriched.cellQ (a := k) (b := n) two).continuous_iff.mpr
  let : DiscreteTopology two.val := inferInstanceAs (DiscreteTopology Bool)
  apply continuous_prod_of_discrete_right.mpr
  intro b
  change Bool at b
  cases b
  · exact continuous_const
  · exact continuous_id

omit [MonoidalCategory Sp.{0}] in
lemma read_act (x : (free k).val.level n) :
    (free k).val.act (readFrame k n x) (gen k) = x := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (Enriched.cellQ (a := k) (b := n) two).surjective x
  change Bool at b
  cases b
  · exact ((free k).property.infinity _ _ (gen k)).trans (Enriched.cellBase two i false (.inr rfl)).symm
  · exact congrArg (fun j => Enriched.cell two j true) (compose_unit i)

variable (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))

def point (i : J (k+m) n) (x : A.val.level m) : (free k ⊗ A).val.level n :=
  (free k ⊗ A).val.act i ((d _ _).p k m (gen k) x)

lemma point_cont (k m n : ℕ) :
    Continuous (fun z : J (k+m) n × A.val.level m => point A d z.1 z.2) := by
  have := (A.property.convenient m).1
  have c : Continuous (fun x : A.val.level m => (d (free k) A).p k m (gen k) x) :=
    ((pairing (d (free k) A)).cont k m).comp
      (@intoK.{0} _ ((free k).val.level k × A.val.level m) _ instTopologicalSpaceProd _ _
        (continuous_const.prodMk continuous_id))
  exact ((free k ⊗ A).property.continuous _ _).comp (continuous_fst.prodMk (c.comp continuous_snd))

abbrev Params (k n : ℕ) := Σ m, J (k+m) n × A.val.level m
def collect (k n : ℕ) (p : Params A k n) := point A d (k := k) p.2.1 p.2.2

omit [MonoidalCategory Sp.{0}] in
def compress (k n : ℕ) (z : ConvolutionSpec.Terms (free k) A n) : Params A k n :=
  ⟨z.2.1,compose z.2.2.1 (directSum (readFrame k z.1 z.2.2.2.1) (unit z.2.1)),z.2.2.2.2⟩

omit [MonoidalCategory Sp.{0}] in
lemma compress_cont (k n : ℕ) : Continuous (compress A k n) := by
  apply continuous_sigma
  intro a
  apply continuous_sigma
  intro b
  have v := rawPair ((free k).val.level a) (A.val.level b)
  exact continuous_sigmaMk.comp ((Enriched.compC.comp (continuous_fst.prodMk
    (Enriched.dsC.comp (((read_cont k a).comp (v.fst.comp continuous_snd)).prodMk
      (continuous_const (y := unit b)))))).prodMk (v.snd.comp continuous_snd))

theorem collect_q (k n : ℕ) : IsQuotientMap (collect A d k n) := by
  refine IsQuotientMap.of_comp (compress_cont A k n)
    (continuous_sigma fun m => point_cont A d k m n) ?_
  have e : collect A d k n ∘ compress A k n =
      (d (free k) A).equiv n ∘ inj (free k) A n := by
    funext z
    rcases z with ⟨a,b,j,x,y⟩
    have H := (pairing (d (free k) A)).nat (readFrame k a x) (unit b) (gen k) y
    rw [read_act,A.property.identity] at H
    change (free k ⊗ A).val.act (compose j (directSum (readFrame k a x) (unit b)))
      ((pairing (d _ _)).pair k b (gen k) y) = _
    rw [(free k ⊗ A).property.composition,← H]
    exact actP (d _ _) j x y
  rw [e]
  exact ((d _ _).equiv n).isQuotientMap.comp (iq _ _ _)

variable {d} {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    [SymmetricCategory Sp.{0}] (h : Coherent d s)
include h in
theorem move_point (g : Frames.Perm k) (i : J (k+m) n) (x : A.val.level m) :
    Orbit.move (rep A k) g n (point A d i x) =
      point A d (compose i (directSum (perm g) (unit m))) x := by
  let f : Map (free k ⊗ A) (free k ⊗ A) := (show free k ⟶ free k from changeBasis g) ▷ A
  have H := h.2.2.1 (free k) A (free k) A (changeBasis g) (show Map A A from 𝟙 A)
    k m (gen k) x
  have e : (changeBasis g).level k (gen k) = (free k).val.act (perm g) (gen k) :=
    congrArg (fun j => Enriched.cell two j true) ((unit_compose _).trans (compose_unit _).symm)
  have v := (pairing (d (free k) A)).nat (perm g) (unit m) (gen k) x
  rw [A.property.identity] at v
  rw [tensorHom_id,e] at H
  change f.level n ((free k ⊗ A).val.act i _) = _
  rw [f.natural]
  unfold f
  rw [H]
  unfold point
  rw [(free k ⊗ A).property.composition]
  exact congrArg ((free k ⊗ A).val.act i) v

variable [MonObj A] (G : FilteredFree d s A S)

def pick (k : ℕ) (z : G.model.X.val.level k) : Map (free k) G.model.X := by
  let : DiscreteTopology two.val := inferInstanceAs (DiscreteTopology Bool)
  exact Enriched.freeLift (a := k) (K := two) (X := G.model.X)
    ⟨⟨fun b => if (show Bool from b) then z else (G.model.X.val.level k).point,
      continuous_of_discreteTopology⟩,rfl⟩

lemma pick_gen (z : G.model.X.val.level k) : (pick A G k z).level k (gen k) = z :=
  G.model.X.property.identity k z

open Ordered (Den Labels)
open Factor (project layer target)
open scoped MonObj
def evaluate (q : Fin k → Den S) (y : Labels q) : Map (free k ⊗ A) G.model.X :=
  ((show free k ⟶ G.model.X from pick A G k (Normal.block d G.model q y)) ⊗ₘ G.model.k) ≫ μ[G.model.X]

include h
theorem evaluate_point (q : Fin k → Den S) (y : Labels q) (i : J (k+m) n) (x : A.val.level m) :
    (evaluate A G q y).level n (point A d i x) = Normal.eval G q m n (i,y,x) := by
  unfold point
  rw [Map.natural]
  have H := h.2.2.1 _ _ _ _ (pick A G k (Normal.block d G.model q y))
    (show Map A G.model.X from G.model.k) k m (gen k) x
  rw [pick_gen] at H
  exact congrArg (G.model.X.val.act i)
    (congrArg ((show Map _ _ from μ[G.model.X]).level _).hom H)

lemma evaluate_mem (q : Fin k → Den S) (y : Labels q) (z : (free k ⊗ A).val.level n) :
    (evaluate A G q y).level n z ∈ Set.range (embed G k n) := by
  obtain ⟨⟨m,i,x⟩,rfl⟩ := (collect_q A d k n).surjective z
  change (evaluate A G q y).level n (point A d i x) ∈ _
  rw [evaluate_point A h]
  exact Normal.eval_mem G q m n _

variable (r : ℕ)
omit h in
def output (q : Fin (r+1) → Den S) (n : ℕ) (p : (free (r+1) ⊗ A).val.level n × Labels q) :
    layer G r n := project G r ((evaluate A G q p.2).level n p.1)

lemma output_point (q : Fin (r+1) → Den S) (i : J (r+1+m) n) (x : A.val.level m)
    (y : Labels q) :
    output A G r q n (point A d i x,y) = Normal.raw G r q m n (i,y,x) :=
  congrArg (project G r) (evaluate_point A h G q y i x)

lemma output_cont (q : Fin (r+1) → Den S) (n : ℕ) : Continuous (output A G r q n) := by
  apply (collect_q A d (r+1) n).continuous_lift_prod_left
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro m
  have c : Continuous (fun z : (J (r+1+m) n × A.val.level m) × Labels q =>
      Normal.raw G r q m n (z.1.1,z.2,z.1.2)) :=
    (Normal.raw_cont G r q m n).comp
      (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))
  exact c.congr (fun z => (output_point A h G r q z.1.1 z.1.2 z.2).symm)

lemma output_null (q : Fin (r+1) → Den S) (n : ℕ) (x : (free (r+1) ⊗ A).val.level n)
    (y : Labels q) (e : x = ((free (r+1) ⊗ A).val.level n).point ∨ Ordered.edge q y) :
    output A G r q n (x,y) = (layer G r n).point := by
  rcases e with rfl|e
  · unfold output
    rw [BasedMap.point_eq]
    exact Factor.project_old G r ⟨_,(embed G r n).point_eq⟩
  obtain ⟨⟨m,i,z⟩,rfl⟩ := (collect_q A d (r+1) n).surjective x
  exact (output_point A h G r q i z y).trans (Normal.raw_edge G r q i y z e)

lemma output_natural (q : Fin (r+1) → Den S) (n : ℕ) (t : I)
    (x : (free (r+1) ⊗ A).val.level n) (y : Labels q) :
    output A G r q (n+1) ((free (r+1) ⊗ A).val.act (circle n t) x,y) =
      (target G r).structureMap n (suspMk _ t (output A G r q n (x,y))) := by
  let f := evaluate A G q y
  let u := retract G (r+1) n (f.level n x)
  have e : retract G (r+1) (n+1) (f.level (n+1) ((free (r+1) ⊗ A).val.act (circle n t) x)) =
      (G.F (r+1)).val.act (circle n t) u := by
    apply G.injective (r+1) (n+1)
    rw [(G.inc (r+1)).natural]
    exact (embed_retract G _ (evaluate_mem A h G q y _)).trans
      ((f.natural _ _).trans (congrArg (G.model.X.val.act (circle n t))
        (embed_retract G _ (evaluate_mem A h G q y x)).symm))
  exact congrArg (fun z : stageAt G (r+1) (n+1) => (Quot.mk _ z : layer G r (n+1))) e

end Coefficient

/- The adjacent swaps generate every change of order. Their actions on
the source coordinates are determined by the two block decompositions. -/
namespace Coefficient
variable {k : ℕ}
lemma jl (x : V k) (y : V 1) (i : Fin k) :
    joinV x y i.castSucc = x i := by
  have e := (OrthogonalSpec.split k 1).apply_symm_apply (WithLp.toLp 2 (x,y))
  exact congrArg (fun z : WithLp 2 (V k × V 1) => z.ofLp.1 i) e
lemma jr (x : V k) (y : V 1) :
    joinV x y (Fin.last k) = y 0 := by
  have e := (OrthogonalSpec.split k 1).apply_symm_apply (WithLp.toLp 2 (x,y))
  exact congrArg (fun z : WithLp 2 (V k × V 1) => z.ofLp.2 0) e

def adj (i : Fin k) := Equiv.swap i.castSucc i.succ
lemma prefSwap (i : Fin k) (j : Fin (k+1)) :
    adj i.castSucc j.castSucc = (adj i j).castSucc := by
  simp [adj, Equiv.swap_apply_def, ← Fin.castSucc_succ, apply_ite Fin.castSucc]
lemma fixed (i : Fin k) : adj i.castSucc (Fin.last _) = Fin.last _ := by
  rw [adj, Fin.succ_castSucc, Equiv.swap_apply_of_ne_of_ne] <;> exact (Fin.castSucc_ne_last _).symm
lemma back (i : Fin k) :
    adj (Fin.last k) i.castSucc.castSucc = i.castSucc.castSucc := by
  simp [adj, Equiv.swap_apply_def]
lemma axes_prefSwap (i : Fin k) (x : V (k+1)) (y : V 1) :
    axes (adj i.castSucc) (joinV x y) = joinV (axes (adj i) x) y := by
  ext j
  change joinV x y (adj i.castSucc j) = _
  cases j using Fin.lastCases with
  | last => rw [fixed,jr,jr]
  | cast j => rw [prefSwap,jl,jl]; rfl

lemma axes_end (x : V k) (y z : V 1) :
    axes (adj (Fin.last k)) (joinV (joinV x y) z) = joinV (joinV x z) y := by
  ext j
  change joinV (joinV x y) z (adj _ j) = _
  cases j using Fin.lastCases with
  | last => simp [adj,jl,jr]
  | cast j =>
    cases j using Fin.lastCases with
    | last => simp [adj,jl,jr]
    | cast j => rw [back,jl,jl,jl,jl]

open IndexGeometry.TOP05.Convolution (jext sUnit sRe sSw re sw ofReal)
open Factor (prod)
open IndexGeometry.TOP05.StrictBordismLocalization.Extension.Normal (Label word)
open scoped MonObj
lemma perm_pref (i : Fin k) :
    perm (adj i.castSucc) = directSum (perm (adj i)) (unit 1) := by
  apply jext
  intro w
  obtain ⟨x,y,rfl⟩ := Convolution.decomp w
  refine ⟨_,perm_sends _ _,?_⟩
  rw [axes_prefSwap]
  exact (perm_sends _ _).ds (sUnit _)

lemma perm_end (k : ℕ) :
    compose (perm (adj (Fin.last k))) (re k 1 1) =
    compose (re k 1 1) (directSum (unit k) (sw 1 1)) := by
  apply jext
  intro w
  obtain ⟨x,w,rfl⟩ := Convolution.decomp w
  obtain ⟨y,z,rfl⟩ := Convolution.decomp w
  refine ⟨_,(sRe x y z).comp (perm_sends _ _),?_⟩
  rw [axes_end]
  exact ((sUnit _).ds (sSw _ _)).comp (sRe _ _ _)

variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    {A : Sp.{0}} [MonObj A] (h : Coherent d s) (M : Model s A S)
include h
lemma exactSwap (R : Sp.{0}) [MonObj R] [IsCommMonObj R] (a b : ℕ) :
    ∀ x y,
      (prod d R).pair a b x y = R.val.act (sw b a) ((prod d R).pair b a y x) := by
  obtain ⟨i,hr,hi⟩ := h.2.2.2.2.1 a b
  have e : i = sw b a := by
    apply jext
    intro v
    obtain ⟨x,y,rfl⟩ := Convolution.decomp v
    exact ⟨_,ofReal (hr x y),sSw x y⟩
  subst i
  intro x y
  let m : Map (R ⊗ R) R := μ[R]
  change m.level _ ((d R R).p a b x y) = R.val.act (sw b a) (m.level _ ((d R R).p b a y x))
  rw [← m.natural,← hi]
  change _ = (show Map _ _ from (β_ R R).hom ≫ MonObj.mul).level _ _
  rw [IsCommMonObj.mul_comm]

omit h in
def attached (z : Label S) := M.attach z.1.val z.1.property z.2

omit h in
lemma word_step (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)) (v : Fin (k+1) → Label S) :
    interpret d M (word s A _ v) =
      (prod d M.X).pair k 1 (interpret d M (word s A k (fun i => v i.castSucc)))
        (attached M (v (Fin.last k))) := by
  rw [word,interpret,interpret]
  rfl

lemma word_adj (i : Fin k) (v : Fin (k+1) → Label S) :
    interpret d M (word s A _ (v ∘ adj i)) =
      M.X.val.act (perm (adj i)) (interpret d M (word s A _ v)) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.lastCases with
    | cast i =>
      rw [word_step,word_step M d v,perm_pref]
      simp only [Function.comp_apply,prefSwap,fixed]
      rw [← (prod d M.X).nat,M.X.property.identity,← ih i]; rfl
    | last =>
      rw [word_step,word_step M d v,word_step,word_step M d (fun i => v i.castSucc)]
      simp only [Function.comp_apply,back]
      have l : adj (Fin.last k) (Fin.last k).castSucc = Fin.last (k+1) := by simp [adj]
      have r : adj (Fin.last k) (Fin.last (k+1)) = (Fin.last k).castSucc := by simp [adj]
      rw [l,r]
      obtain ⟨_,rfl,e⟩ := Factor.assoc h M.X k 1 1
      rw [e,e,← M.X.property.composition,perm_end,M.X.property.composition,
        ← (prod d M.X).nat,M.X.property.identity,← exactSwap h]

lemma word_perm (g : Frames.Perm (k+1)) (v : Fin (k+1) → Label S) :
    interpret d M (word s A _ (v ∘ g)) =
      M.X.val.act (perm g) (interpret d M (word s A _ v)) := by
  have hg : g ∈ Submonoid.closure (Set.range (adj (k := k))) := by
    rw [show Submonoid.closure (Set.range (adj (k := k))) = ⊤ from
      Equiv.Perm.mclosure_swap_castSucc_succ k]
    trivial
  induction hg using Submonoid.closure_induction generalizing v with
  | mem g hg => obtain ⟨i,rfl⟩ := hg; exact word_adj h M i v
  | one => rw [perm_one,M.X.property.identity]; rfl
  | mul a b _ _ ha hb =>
    rw [perm_mul,M.X.property.composition,← ha]
    exact hb (v ∘ a)
end Coefficient
namespace Layer
variable {A : Sp.{0}} {r n : ℕ}
def first (k m : ℕ) : V k →ₗᵢ[ℝ] V (k+m) :=
  LinearMap.isometryOfInner
    { toFun := fun x => joinV x (0 : V m)
      map_add' := by
        intro x y
        unfold joinV
        rw [← map_add]
        congr 1
        apply WithLp.ofLp_injective
        simp
      map_smul' := by
        intro a x
        change joinV (a • x) (0 : V m) = a • joinV x (0 : V m)
        unfold joinV
        rw [← map_smul]
        congr 1
        apply WithLp.ofLp_injective
        simp } (by intros; simp [Convolution.innerJoin])

def frame (b : D A S r n) : Total (r+1) n :=
  ⟨b.2.2.1.emb.comp (first _ b.1),0,by simp⟩

lemma frame_cont : Continuous (frame (A := A) (S := S) (r := r) (n := n)) := by
  apply continuous_sigma
  intro m
  apply continuous_sigma
  intro q
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro x
  exact ((continuous_apply (joinV x (0 : V m))).comp
    (@closed_coords (r+1+m) n).continuous.fst).comp continuous_fst
end Layer

/- Balance in the second Day variable identifies the presentations
with a common complementary frame. -/
namespace Coefficient
open Ordered (Den Labels)
open Factor (prod)
open IndexGeometry.TOP05.Convolution (pairing)
variable [MonoidalCategory Sp.{0}] (A : Sp.{0})
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)) {k m n a : ℕ}

lemma absorb (j : J (k+a) n) (t : J m a) (x : A.val.level m) :
    point A d (compose j (directSum (unit k) t)) x = point A d j (A.val.act t x) := by
  have e := (pairing (d (free k) A)).nat (unit k) t (gen k) x
  rw [(free k).property.identity] at e
  unfold point
  rw [(free k ⊗ A).property.composition]
  exact congrArg ((free k ⊗ A).val.act j) e.symm

lemma point_base (i : J (k+m) n) :
    point A d i (A.val.level m).point = ((free k ⊗ A).val.level n).point := by
  unfold point
  exact (congrArg ((free k ⊗ A).val.act i) ((pairing (d (free k) A)).right k m (gen k))).trans
    ((free k ⊗ A).property.based i)

variable {d} [SymmetricCategory Sp.{0}]
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    (h : Coherent d s) [MonObj A] (G : FilteredFree d s A S) (r : ℕ)

include h
lemma shifted (g : Frames.Perm (r+1)) (v : Fin (r+1) → Normal.Label S) (x : A.val.level m) :
    G.model.X.val.act (directSum (perm g) (unit m))
      (Normal.value d G.model (v ∘ g.symm) x) = Normal.value d G.model v x := by
  unfold Normal.value
  rw [← (prod d G.model.X).nat,G.model.X.property.identity,← word_perm h]
  simp [Function.comp_def]

lemma output_invariant (g : Frames.Perm (r+1)) (q : Fin (r+1) → Den S) (n : ℕ)
    (x : (free (r+1) ⊗ A).val.level n) (y : Labels q) :
    output A G r (q ∘ g.symm) n (Orbit.move (rep A (r+1)) g n x,fun i => y (g.symm i)) =
      output A G r q n (x,y) := by
  obtain ⟨⟨m,i,z⟩,rfl⟩ := (collect_q A d (r+1) n).surjective x
  unfold collect
  dsimp only
  rw [move_point A h,output_point A h,output_point A h]
  apply congrArg (Factor.project G r)
  change G.model.X.val.act (compose i (directSum (perm g) (unit m)))
    (Normal.value d G.model (Normal.assemble q y ∘ g.symm) z) =
    G.model.X.val.act i (Normal.value d G.model (Normal.assemble q y) z)
  rw [G.model.X.property.composition,shifted A h]

def evaluation (h : Coherent d s) : Ordered.Evaluation (rep A (r+1)) S (Factor.target G r) where
  value q n := ⟨output A G r q n,output_cont A h G r q n⟩
  collapse := output_null A h G r
  natural := output_natural A h G r
  invariant := output_invariant A h G r
end Coefficient

namespace Layer
open Coefficient (point rep)
variable [MonoidalCategory Sp.{0}] (A : Sp.{0})
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)) {r n k : ℕ}

def packed (v : Fin k → Normal.Label S) (x : (Coefficient.free k ⊗ A).val.level n) :
    Orbit.X (Ordered.rep (rep A k) S) n :=
  Ordered.tagged (fun j => (v j).1) (rep A k) n x (fun j => (v j).2)

def lift (b : D A S r n) : Orbit.X (Ordered.rep (rep A (r+1)) S) n :=
  packed A (v b) (point A d (u b) b.2.2.2.2)

lemma lift_cont : Continuous (lift A d (S := S) (r := r) (n := n)) := by
  apply continuous_sigma
  intro m
  apply continuous_sigma
  intro q
  let R := rep A (r+1)
  let w := wedgeSummand (fun w : Fin (r+1) → Ordered.Den S => Ordered.tensor w R.E.obj) q
  have e : Continuous (fun z : Total (r+1+m) n × Ordered.Labels q × A.val.level m =>
      point A d (OnePoint.some z.1) z.2.2) :=
    (Coefficient.point_cont A d _ _ _).comp
      ((OnePoint.continuous_coe.comp continuous_fst).prodMk continuous_snd.snd)
  exact (w.level n).hom.continuous.comp ((Ordered.mk_q q (R.E.obj.stage n)).continuous.comp
    (e.prodMk continuous_snd.fst))

variable {d} [SymmetricCategory Sp.{0}]
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    (h : Coherent d s) [MonObj A] (G : FilteredFree d s A S)

include h in
lemma lift_eval (b : D A S r n) :
    (Coefficient.evaluation A G r h).project.level n (lift A d b) = eval G r n b := by
  obtain ⟨m,q,i,y,x⟩ := b
  refine (Coefficient.output_point A h G r q (OnePoint.some i) x y).trans ?_
  rfl

lemma lift_base (H : Fibers G r n) (b : D A S r n)
    (e : eval G r n b = (Factor.layer G r n).point) :
    lift A d b = (Orbit.X (Ordered.rep (rep A (r+1)) S) n).point := by
  let R := rep A (r+1)
  let w := wedgeSummand (fun w : Fin (r+1) → Ordered.Den S => Ordered.tensor w R.E.obj) b.2.1
  refine Eq.trans ?_ (w.level n).point_eq
  apply congrArg (w.level n).hom
  apply Ordered.kill
  rcases H.1 b e with edge | ⟨a,j,t,eq,hx⟩
  · exact Or.inr edge
  left
  change point A d (u b) b.2.2.2.2 = _
  rw [eq,Coefficient.absorb,hx,Coefficient.point_base]
  rfl

include h in
lemma lift_move (b : D A S r n) (g : Frames.Perm (r+1)) :
    Orbit.move (Ordered.rep (rep A (r+1)) S) g n (lift A d b) =
      packed A (v b ∘ g.symm)
        (point A d (compose (u b) (directSum (Coefficient.perm g) (unit b.1))) b.2.2.2.2) := by
  rw [← Coefficient.move_point A h]
  rfl

def presentation (h : Coherent d s) (Q : Final G r n) (H : Fibers G r n) :
    Factor.Presentation G r (Ordered.rep (rep A (r+1)) S)
      (Coefficient.evaluation A G r h).project n where
  B := D A S r n
  arity := r+1
  columns := Function.Embedding.refl _
  frame := ⟨frame,frame_cont⟩
  lift := ⟨lift A d,lift_cont A d⟩
  quotient := by
    change Topology.IsQuotientMap (fun b : D A S r n =>
      (Coefficient.evaluation A G r h).project.level n (lift A d b))
    simp only [lift_eval A h]
    exact Q
  based := by
    intro b e
    exact lift_base A G H b ((lift_eval A h G b).symm.trans e)
  fibers := by
    intro b b' e ne
    have eb := lift_eval A h G b
    have eb' := lift_eval A h G b'
    obtain ⟨g,a,j,t,t',hv,hc,hi,hi',hx⟩ := H.2 b b' (eb.symm.trans (e.trans eb'))
      (fun z => ne (eb.trans z))
    refine ⟨g,hc,?_⟩
    change lift A d b' = Orbit.move _ g n (lift A d b)
    rw [lift_move A h]
    unfold lift
    rw [hv,hi,hi',Coefficient.absorb,Coefficient.absorb,hx]
end Layer

theorem filteredTorsion_of_presentation : filteredTorsionOfPresentationType := by
  intro _ _ d s h A _ _ p hp G r Q H
  apply filteredTorsionOfStrict d s h A p hp G r
  exact Factor.ordered_torsion G r _ (Coefficient.evaluation A G r h)
    (fun n hn => ⟨Layer.presentation A G h (Q n hn) (H n hn)⟩)
end IndexGeometry.TOP05.StrictBordismLocalization.Extension
