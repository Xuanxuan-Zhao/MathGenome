import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Limits
import Mathlib.Algebra.Colimit.Ring
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaHenselStages
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaStrict
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Unramified.Finite
import MathGenome.Internal.AlgebraCore.P103.Ch07.CompletedNoetherian

open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
noncomputable section
namespace GeoVolumeTwo.EtaHenselStages
open EtaStrict
variable {R H T : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [HenselianLocalRing H]
  [CommRing T] [HenselianLocalRing T] {f : R →+* H} [IsLocalHom f]

lemma Ordinary.lift (hf : Ordinary f) (b : R →+* T) [IsLocalHom b] :
    ∃ g : H →+* T, IsLocalHom g ∧ g.comp f = b := by
  let e := RingEquiv.ofBijective _ hf.2
  let d := (ResidueField.map b).comp e.symm.toRingHom
  obtain ⟨g,⟨hg,he⟩,_⟩ := hf.1 T b d (by
    ext x
    change ResidueField.map b (e.symm (e x)) = _
    rw [e.symm_apply_apply])
  refine ⟨g, ((local_hom_TFAE g).out 4 1).mp ?_, hg⟩
  intro x hx
  change g x ∈ maximalIdeal T
  rw [← residue_eq_zero_iff, ← RingHom.comp_apply, he, RingHom.comp_apply,
    (residue_eq_zero_iff _).mpr hx, map_zero]

lemma Ordinary.ext (hf : Ordinary f) (g h : H →+* T) [IsLocalHom g] [IsLocalHom h]
    (e : g.comp f = h.comp f) : g = h := by
  refine (hf.1 T (h.comp f) (ResidueField.map h)
    (ResidueField.map_comp f h).symm).unique ⟨e, ?_⟩ ⟨rfl, rfl⟩
  have he : ResidueField.map g = ResidueField.map h := by
    ext x
    obtain ⟨y,rfl⟩ := hf.2.2 x
    obtain ⟨z,rfl⟩ := residue_surjective y
    exact congrArg (residue T) (DFunLike.congr_fun e z)
  rw [← he, ResidueField.map_comp_residue]


omit [IsLocalRing R] [HenselianLocalRing H] [HenselianLocalRing T] in
lemma flatStage {S : Type u} [CommRing S] (a : R →+* S) (b : S →+* H)
    (he : a.EssFiniteType) (hu : a.FormallyUnramified)
    [Algebra R T] [Module.Flat R T] [Algebra H T]
    (eq : (algebraMap H T).comp (b.comp a) = algebraMap R T) :
    letI := ((algebraMap H T).comp b).toAlgebra
    Module.Flat S T := by
  algebraize [a]
  let := ((algebraMap H T).comp b).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun x =>
    DFunLike.congr_fun eq.symm x
  exact Algebra.FormallyUnramified.flat_of_restrictScalars R S T

omit [HenselianLocalRing H] [HenselianLocalRing T] in
lemma noethDescend [Algebra H T] [Module.FaithfullyFlat H T] [IsNoetherianRing T] :
    IsNoetherianRing H := by
  let e : Ideal H ↪o Ideal T :=
    { toFun := Ideal.map (algebraMap H T)
      inj' := Ideal.map_injective_of_faithfullyFlat
      map_rel_iff' := by
        intro I J
        change I.map _ ≤ J.map _ ↔ I ≤ J
        rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_eq_self_of_faithfullyFlat] }
  exact isNoetherian_iff.mpr (e.wellFoundedGT)

lemma noethPresentation {X : Scheme.{u}} (x : X) [IsNoetherianRing (X.presheaf.stalk x)]
    (M : Presentation (K := X.residueField x) (X.fromSpecResidueField x) x) :
    IsNoetherianRing M.ring := by
  have := M.henselian
  let D := X.presheaf.stalk x
  let C := AdicCompletion (maximalIdeal D) D
  have : IsNoetherianRing C := P103.Ch07.CompletedNoetherian.completed_noetherian D _
  have : HenselianLocalRing C := by
    constructor
    intro p hp z hz hd
    exact HenselianRing.is_henselian p hp z hz (hd.map (Ideal.Quotient.mk (maximalIdeal C)))
  have hf : Ordinary M.f := ⟨M.universal, Presentation.ordinary_residue X x M⟩
  obtain ⟨g,hg,eg⟩ := hf.lift (algebraMap D C)
  let := g.toAlgebra
  have : IsLocalHom (algebraMap M.ring C) := hg
  suffices Module.Flat M.ring C by
    have : Module.FaithfullyFlat M.ring C := Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact noethDescend (T := C)
  apply Module.Flat.of_forall_isTrivialRelation
  intro n r v hv
  obtain ⟨S,_,a,b,_,_,_,he,hu,eq,_,hs⟩ := M.factor r
  have hf' := flatStage (T := C) a b he hu (eq ▸ eg)
  let := ((algebraMap M.ring C).comp b).toAlgebra
  choose w hw using hs
  have rel : ∑ i, w i • v i = 0 := by
    have sm (s : S) (z : C) : s • z = b s • z := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
    simpa only [sm, hw] using hv
  obtain ⟨k,d,y,hy,hd⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero rel
  refine ⟨k,fun i j => b (d i j),y,hy,fun j => ?_⟩
  simpa only [map_sum,map_mul,hw,map_zero] using congrArg b (hd j)

local instance equivLocal {U V : Type u} [CommRing U] [CommRing V] (e : U ≃+* V) :
    IsLocalHom e.toRingHom := ⟨fun x h => by simpa using h.map e.symm⟩

lemma Ordinary.precomp {D : Type u} [CommRing D] [IsLocalRing D]
    (hf : Ordinary f) (e : D ≃+* R) : Ordinary (f.comp e.toRingHom) := by
  have hb : Function.Bijective (ResidueField.map (f.comp e.toRingHom)) := by
    rw [ResidueField.map_comp]
    refine hf.2.comp ⟨(ResidueField.map e.toRingHom).injective, fun x => ?_⟩
    obtain ⟨r,rfl⟩ := residue_surjective x
    exact ⟨residue D (e.symm r), by simp⟩
  refine ⟨?_,hb⟩
  intro B _ _ b _ d hd
  obtain ⟨g,_,hg⟩ := hf.lift (b.comp e.symm.toRingHom)
  have eg : g.comp (f.comp e.toRingHom) = b := by
    rw [← RingHom.comp_assoc,hg]
    ext z
    simp
  refine ⟨g,⟨eg,?_⟩,?_⟩
  · have he : ResidueField.map g = d := by
      ext z
      obtain ⟨w,rfl⟩ := hb.2 z
      rw [← RingHom.comp_apply d,hd]
      obtain ⟨v,rfl⟩ := residue_surjective w
      exact congrArg (residue B) (DFunLike.congr_fun eg v)
    rw [← he,ResidueField.map_comp_residue]
  · rintro k ⟨hk,hk'⟩
    have : IsLocalHom k := by
      refine ((local_hom_TFAE k).out 4 1).mp ?_
      intro z hz
      change k z ∈ maximalIdeal B
      rw [← residue_eq_zero_iff, ← RingHom.comp_apply, hk', RingHom.comp_apply,
        (residue_eq_zero_iff _).mpr hz, map_zero]
    apply hf.ext
    ext z
    obtain ⟨v,rfl⟩ := e.surjective z
    exact DFunLike.congr_fun (hk.trans eg.symm) v

lemma existsOrdinary (D : Type u) [CommRing D] [IsLocalRing D] [IsNoetherianRing D] :
    ∃ (B : CommRingCat.{u}) (_ : HenselianLocalRing B) (_ : IsNoetherianRing B)
      (b : D →+* B) (_ : IsLocalHom b), Ordinary b := by
  let X := Spec (.of D)
  let x : X := closedPoint D
  let e : D ≃+* X.presheaf.stalk x := (stalkClosedPointIso (.of D)).symm.commRingCatIsoToRingEquiv
  have : IsNoetherianRing (X.presheaf.stalk x) := isNoetherianRing_of_ringEquiv D e
  obtain ⟨M⟩ := presentation_exists (K := X.residueField x) (s := X.fromSpecResidueField x)
    x (Scheme.fromSpecResidueField_apply _ _)
  have := M.henselian
  have hf : Ordinary M.f := ⟨M.universal, Presentation.ordinary_residue X x M⟩
  exact ⟨M.ring,M.henselian,noethPresentation x M,M.f.comp e.toRingHom,inferInstance,hf.precomp e⟩

theorem noetherian : Specs.GeoVolumeTwo.EtaHenselStages.noetherian.{u} := by
  intro D B _ _ _ _ _ b _ hb
  obtain ⟨C,_,_,c,_,hc⟩ := existsOrdinary D
  obtain ⟨g,_,hg⟩ := hc.lift b
  obtain ⟨k,_,hk⟩ := hb.lift c
  have e : g.comp k = RingHom.id B := hb.ext _ _ (by rw [RingHom.comp_assoc,hk,hg]; rfl)
  exact isNoetherianRing_of_surjective C B g (fun x => ⟨k x, DFunLike.congr_fun e x⟩)

variable {A : Type u} [CommRing A] [HenselianLocalRing A]
namespace Stage
variable {i j k : Finset A}

lemma existsStage (A : Type u) [CommRing A] [HenselianLocalRing A] (i : Finset A) :
    Nonempty (Stage A i) := by
  have : IsNoetherianRing (sub A i) := isNoetherianRing_of_fg ⟨i,rfl⟩
  have : IsNoetherianRing (loc A i) :=
    IsLocalization.isNoetherianRing (prime A i).primeCompl _ inferInstance
  let a := (sub A i).val.toRingHom
  have ha (y : (prime A i).primeCompl) : IsUnit (a y.val) := not_not.mp y.property
  let b : loc A i →+* A := IsLocalization.lift ha
  have hb (x : sub A i) : b (inc A i x) = x.val := IsLocalization.lift_eq ha x
  have : IsLocalHom b := by
    apply ((local_hom_TFAE b).out 3 1).mp
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (prime A i), Ideal.map_map]
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change b (inc A i x) ∈ maximalIdeal A
    rw [hb]
    exact hx
  obtain ⟨B,_,_,u,_,hu⟩ := existsOrdinary (loc A i)
  obtain ⟨g,_,hg⟩ := hu.lift b
  exact ⟨{ B := B, unit := u, ordinary := hu, leg := g,
           extendsSub := fun x => (DFunLike.congr_fun hg _).trans (hb x) }⟩

omit [HenselianLocalRing A] in
lemma subLE (h : i ≤ j) : sub A i ≤ sub A j :=
  Algebra.adjoin_mono (show (i : Set A) ⊆ j from h)

def incl (h : i ≤ j) : sub A i →+* sub A j :=
  (Subalgebra.inclusion (subLE h)).toRingHom

lemma incl_val (h : i ≤ j) (x : sub A i) : (incl h x).val = x.val :=
  Subalgebra.coe_inclusion (subLE h) x

lemma comap_inclusion {S U : Subalgebra ℤ A} (h : S ≤ U) :
    (maximalIdeal A).comap S.val.toRingHom =
      ((maximalIdeal A).comap U.val.toRingHom).comap (Subalgebra.inclusion h).toRingHom := by
  ext x
  exact Iff.rfl

lemma prime_eq (h : i ≤ j) : prime A i = (prime A j).comap (incl h) :=
  comap_inclusion (subLE h)

def changeLoc (h : i ≤ j) : loc A i →+* loc A j :=
  Localization.localRingHom (prime A i) (prime A j) (incl h) (prime_eq h)

instance (h : i ≤ j) : IsLocalHom (changeLoc h) :=
  Localization.isLocalHom_localRingHom (prime A i) (prime A j) (incl h) (prime_eq h)

variable (D : ∀ i, Stage A i)

def arrow (h : i ≤ j) : (D i).B →+* (D j).B :=
  ((D i).ordinary.lift ((D j).unit.comp (changeLoc h))).choose

instance (h : i ≤ j) : IsLocalHom (arrow D h) :=
  ((D i).ordinary.lift ((D j).unit.comp (changeLoc h))).choose_spec.1

lemma natural (h : i ≤ j) (x : sub A i) :
    arrow D h ((D i).unit (inc A i x)) = (D j).unit (inc A j (incl h x)) := by
  have e : (arrow D h).comp (D i).unit = (D j).unit.comp (changeLoc h) :=
    ((D i).ordinary.lift ((D j).unit.comp (changeLoc h))).choose_spec.2
  exact (DFunLike.congr_fun e _).trans
    (congrArg (D j).unit (Localization.localRingHom_to_map (prime A i) (prime A j) (incl h) (prime_eq h) x))

lemma extSub {B : Type u} [CommRing B] [HenselianLocalRing B]
    (g l : (D i).B →+* B) [IsLocalHom g] [IsLocalHom l]
    (h : ∀ x : sub A i, g ((D i).unit (inc A i x)) = l ((D i).unit (inc A i x))) :
    g = l := (D i).ordinary.ext g l
      (IsLocalization.ringHom_ext (prime A i).primeCompl (RingHom.ext h))

lemma comm (h : i ≤ j) : (D j).leg.comp (arrow D h) = (D i).leg := by
  apply extSub D
  intro x
  rw [RingHom.comp_apply,natural,extendsSub,extendsSub]
  exact incl_val h x

lemma ident (i : Finset A) : arrow D (le_refl i) = RingHom.id _ := by
  apply extSub D
  intro x
  rw [natural]
  exact congrArg (fun z => (D i).unit (inc A i z)) (Subtype.ext (incl_val _ x))

lemma comp (h : i ≤ j) (g : j ≤ k) :
    (arrow D g).comp (arrow D h) = arrow D (h.trans g) := by
  apply extSub D
  intro x
  rw [RingHom.comp_apply,natural,natural,natural]
  exact congrArg (fun z => (D k).unit (inc A k z)) (Subtype.ext (by simp only [incl_val]))

open Ring.DirectLimit Polynomial

abbrev rings (i : Finset A) : Type u := (D i).B
abbrev maps (i j : Finset A) (h : i ≤ j) : rings D i →+* rings D j := arrow D h
abbrev L := Ring.DirectLimit (rings D) (fun i j h => maps D i j h)
abbrev ι (i : Finset A) : (D i).B →+* L D :=
  Ring.DirectLimit.of (rings D) (fun i j h => maps D i j h) i

lemma compat (h : i ≤ j) (x : (D i).B) : ι D j (arrow D h x) = ι D i x :=
  Ring.DirectLimit.of_f (G := rings D) (f := fun i j h => maps D i j h) h x

def proj : L D →+* A :=
  Ring.DirectLimit.lift (rings D) (fun i j h => maps D i j h) A (fun i => (D i).leg)
    fun _ _ h x => DFunLike.congr_fun (comm D h) x

lemma proj_ι (i : Finset A) (x : (D i).B) : proj D (ι D i x) = (D i).leg x :=
  by unfold proj ι; rw [Ring.DirectLimit.lift_of]

instance : IsLocalHom (proj D) where
  map_nonunit z hz := by
    obtain ⟨i,x,rfl⟩ := Ring.DirectLimit.exists_of z
    rw [proj_ι] at hz
    exact ((isUnit_map_iff (D i).leg _).mp hz).map (ι D i)

instance (i : Finset A) : IsLocalHom (ι D i) where
  map_nonunit x hx := by
    have h := hx.map (proj D)
    rw [proj_ι] at h
    exact (isUnit_map_iff (D i).leg _).mp h

lemma localL : IsLocalRing (L D) := by
  have : Nontrivial (L D) := (proj D).domain_nontrivial
  constructor
  intro a b h
  have e := congrArg (proj D) h
  rw [map_add,map_one] at e
  simpa only [isUnit_map_iff] using IsLocalRing.isUnit_or_isUnit_of_add_one e

lemma hensL : HenselianLocalRing (L D) := by
  have := localL D
  constructor
  intro p hp z hz hd
  obtain ⟨i,q,hq⟩ := Ring.DirectLimit.Polynomial.exists_of
    (G := rings D) (f' := maps D) p
  obtain ⟨j,w,hw⟩ := Ring.DirectLimit.exists_of z
  obtain ⟨k,hi,hj⟩ := exists_ge_ge i j
  have hl : p ∈ Polynomial.lifts (ι D k) := by
    refine (Polynomial.mem_lifts _).mpr ⟨q.map (arrow D hi), ?_⟩
    rw [Polynomial.map_map,show (ι D k).comp (arrow D hi) = ι D i from RingHom.ext (compat D hi)]
    exact hq
  obtain ⟨r,rfl,_,hr⟩ := lifts_and_degree_eq_and_monic hl hp
  have ez : ι D k (arrow D hj w) = z := (compat D hj w).trans hw
  rw [← ez,eval_map,eval₂_at_apply] at hz
  rw [← ez,derivative_map,eval_map,eval₂_at_apply,isUnit_map_iff] at hd
  obtain ⟨a,ha,he⟩ := HenselianLocalRing.is_henselian r hr (arrow D hj w)
    (by simpa only [mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff] using hz) hd
  refine ⟨ι D k a, ?_, ?_⟩
  · rw [IsRoot.def,eval_map,eval₂_at_apply, show r.eval a = 0 from ha,map_zero]
  · rw [← ez,← map_sub]
    exact map_nonunit (ι D k) _ he

def small (i : Finset A) : sub A i →+* L D :=
  (ι D i).comp ((D i).unit.comp (inc A i))

lemma small_eq (x : sub A i) (y : sub A j) (e : x.val = y.val) :
    small D i x = small D j y := by
  obtain ⟨k,h,g⟩ := exists_ge_ge i j
  have aux {l : Finset A} (a : l ≤ k) (z : sub A l) :
      small D l z = small D k (incl a z) := by
    simp only [small, RingHom.comp_apply]
    rw [← compat D a,natural]
  rw [aux h,aux g,show incl h x = incl g y from Subtype.ext (by rw [incl_val,incl_val,e])]

def rep (a : A) : sub A {a} := ⟨a,Algebra.subset_adjoin (Finset.mem_singleton_self a)⟩

omit [HenselianLocalRing A] in
lemma glue {B : Type u} [CommRing B] (U : Finset A → Subalgebra ℤ A)
    (m : ∀ i, U i →+* B)
    (agree : ∀ {i j} (x : U i) (y : U j), x.val = y.val → m i x = m j y)
    (cover : ∀ a b : A, ∃ i, a ∈ U i ∧ b ∈ U i) :
    ∃ g : A →+* B, ∀ i (x : U i), g x.val = m i x := by
  choose idx h using fun a => cover a a
  let f (a : A) := m (idx a) ⟨a,(h a).1⟩
  have hf (i) (z : U i) : f z.val = m i z := agree _ _ rfl
  refine ⟨{ toFun := f
            map_zero' := (hf ∅ 0).trans (map_zero _)
            map_one' := (hf ∅ 1).trans (map_one _)
            map_add' := ?_
            map_mul' := ?_ },hf⟩
  · intro a b
    obtain ⟨i,ha,hb⟩ := cover a b
    let x : U i := ⟨a,ha⟩
    let y : U i := ⟨b,hb⟩
    exact (hf i (x*y)).trans ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) (hf i x).symm (hf i y).symm))
  · intro a b
    obtain ⟨i,ha,hb⟩ := cover a b
    let x : U i := ⟨a,ha⟩
    let y : U i := ⟨b,hb⟩
    exact (hf i (x+y)).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (hf i x).symm (hf i y).symm))

lemma backExists : ∃ g : A →+* L D, ∀ i (x : sub A i), g x.val = small D i x := by
  classical
  apply glue _ _ (fun x y => small_eq D x y)
  intro a b
  exact ⟨{a,b},Algebra.subset_adjoin (by simp),Algebra.subset_adjoin (by simp)⟩

def back := (backExists D).choose

instance : IsLocalHom (back D) where
  map_nonunit a h := by
    have he : proj D (back D a) = a := by
      have h' (i) (x : sub A i) : proj D (back D x.val) = x.val := by
        rw [show back D x.val = small D i x from (backExists D).choose_spec i x]
        simp only [small,RingHom.comp_apply,proj_ι,extendsSub]
      exact h' {a} (rep a)
    simpa only [he] using h.map (proj D)

lemma eventual (i : Finset A) (x y : (D i).B) (e : (D i).leg x = (D i).leg y) :
    ∃ j, ∃ h : i ≤ j, arrow D h x = arrow D h y := by
  have := hensL D
  have he : (back D).comp (D i).leg = ι D i := by
    apply extSub D
    intro z
    rw [RingHom.comp_apply,extendsSub]
    exact (backExists D).choose_spec i z
  have eq : ι D i (x-y) = 0 := by
    rw [← he, RingHom.comp_apply, map_sub, e, sub_self, map_zero]
  have : DirectedSystem (rings D) (fun i j h => maps D i j h) :=
    ⟨fun i z => DFunLike.congr_fun (ident D i) z, fun _ _ _ h g z =>
      DFunLike.congr_fun (comp D h g) z⟩
  obtain ⟨j,h,hz⟩ := Ring.DirectLimit.of.zero_exact (G := rings D) (f' := maps D) eq
  exact ⟨j,h,sub_eq_zero.mp ((map_sub (maps D i j h) x y).symm.trans hz)⟩

end Stage

theorem stages : Specs.GeoVolumeTwo.EtaHenselStages.stages.{u} := by
  intro A _ _
  let D := fun i => Classical.choice (Stage.existsStage A i)
  have onto (a : A) : ∃ i x, (D i).leg x = a :=
    ⟨{a},_, (D {a}).extendsSub (Stage.rep a)⟩
  refine ⟨{ obj := D
            map := fun h => Stage.arrow D h
            identity := Stage.ident D
            composition := fun h g => Stage.comp D h g
            natural := ?_
            comm := fun h => Stage.comm D h
            onto := onto
            eventual := Stage.eventual D
            resComm := ?_
            resOnto := ?_
            resEventual := ?_ }⟩
  · intro i j h x y e
    rw [Stage.natural, show Stage.incl h x = y from Subtype.ext ((Stage.incl_val h x).trans e)]
  · intro i j h
    ext z
    obtain ⟨a,rfl⟩ := residue_surjective z
    exact congrArg (residue A) (DFunLike.congr_fun (Stage.comm D h) a)
  · intro a
    obtain ⟨b,rfl⟩ := residue_surjective a
    obtain ⟨i,x,rfl⟩ := onto b
    exact ⟨i,residue (D i).B x,rfl⟩
  · intro i x y e
    exact ⟨i,le_rfl,congrArg _ ((ResidueField.map (D i).leg).injective e)⟩

end GeoVolumeTwo.EtaHenselStages

open CategoryTheory.Limits GeoVolumeTwo GeoVolumeTwo.Approximation
namespace GeoVolumeTwo.EtaHenselStages
open GeoVolumeTwo.Limits
set_option backward.isDefEq.respectTransparency false
lemma factorFinite {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S)
    [IsFinite f] [LocallyOfFinitePresentation f] :
    ∃ (T : Scheme.{u}) (p : T ⟶ S) (q : X ⟶ T), finiteFreeProperty p ∧
      IsClosedImmersion q ∧ LocallyOfFinitePresentation q ∧ q ≫ p = f := by
  let A := Γ(S, ⊤)
  let B := Γ(X, ⊤)
  let _alg : Algebra A B := f.appTop.hom.toAlgebra
  have : Module.Finite A B := RingHom.finite_algebraMap.mp (IsFinite.finite_app f ⊤ (isAffineOpen_top S))
  have : Algebra.FinitePresentation A B := RingHom.finitePresentation_algebraMap.mp
    (HasRingHomProperty.appTop @LocallyOfFinitePresentation f inferInstance)
  obtain ⟨C,_,_,_,_,_,g,hg⟩ := Module.Finite.exists_free_surjective A B
  let a := CommRingCat.ofHom (algebraMap A C)
  let b := CommRingCat.ofHom g.toRingHom
  have ha : IsFinite (Spec.map a) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have ht : Flat (Spec.map a) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hp : LocallyOfFinitePresentation (Spec.map a) :=
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have hc : IsClosedImmersion (Spec.map b) := IsClosedImmersion.spec_of_surjective b hg
  have hq : LocallyOfFinitePresentation (Spec.map b) := by
    apply (LocallyOfFinitePresentation.SpecMap_iff _).mpr
    exact RingHom.FinitePresentation.of_surjective g.toRingHom hg
      (Algebra.FinitePresentation.ker_fG_of_surjective g hg)
  refine ⟨_,Spec.map a ≫ S.isoSpec.inv,X.isoSpec.hom ≫ Spec.map b,
    ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩,inferInstance,inferInstance,?_⟩
  have e : a ≫ b = f.appTop := CommRingCat.hom_ext g.comp_algebraMap
  rw [Category.assoc,← Category.assoc (Spec.map b),← Spec.map_comp,e,
    ← Category.assoc,Scheme.isoSpec_hom_naturality,Category.assoc,Iso.hom_inv_id,Category.comp_id]

lemma finiteSpread : AffineSpread.{u} @IsFinite := by
  intro I _ _ D _ c hc X hf hx
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  have : IsAffine X.left := isAffine_of_isAffineHom X.hom
  have := hx.2.2
  obtain ⟨T,p,q,hp,hq,hq',e⟩ := factorFinite X.hom
  have := hp.1.1
  have := hp.2
  obtain ⟨i,Y,hy,_,⟨a⟩⟩ := finiteFreeSpread D c hc (Over.mk p) hp
    (show FP p from ⟨inferInstance,inferInstance,inferInstance⟩)
  have : IsFinite Y.hom := hy.1.1
  have : LocallyOfFinitePresentation Y.hom := hy.2
  let r := q ≫ a.inv.left
  have : IsClosedImmersion r := by unfold r; infer_instance
  have : LocallyOfFinitePresentation r := by unfold r; infer_instance
  have (j : Over i) : IsAffine ((GeoVolumeTwo.Limits.stages D Y).obj j) :=
    isAffine_of_isAffineHom (pullback.snd Y.hom (D.map j.hom))
  obtain ⟨j,Z,hz,hfp,⟨b⟩⟩ := closedSpread _ _ (stageLimit D c Y hc) (Over.mk r)
    (show IsClosedImmersion r from inferInstance) (show FP r from ⟨inferInstance,inferInstance,inferInstance⟩)
  let u := structureMap Y (c.π.app i)
  let v := structureMap Y (D.map j.hom)
  have : IsFinite v := by unfold v structureMap baseChange; change IsFinite (pullback.snd _ _); infer_instance
  have : LocallyOfFinitePresentation v := by
    change LocallyOfFinitePresentation (pullback.snd Y.hom (D.map j.hom))
    infer_instance
  have := hfp.2.2
  refine ⟨j.left,(Over.map v).obj Z,?_,?_,⟨(overPullbackIso (stageSquare D c Y j) Z).symm ≪≫
    (Over.map u).mapIso b ≪≫ Over.isoMk (Iso.refl _) ?_⟩⟩
  · change IsFinite (Z.hom ≫ v)
    infer_instance
  · change FP (Z.hom ≫ v)
    exact ⟨inferInstance,inferInstance,inferInstance⟩
  · change 𝟙 X.left ≫ X.hom = (q ≫ a.inv.left) ≫ ((baseChange (c.π.app i)).obj Y).hom
    rw [Category.id_comp,Category.assoc,Over.w]
    exact e.symm

lemma finiteModels {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    (c : Cone D) (hc : IsLimit c) (X : Over c.pt) (hx : FP X.hom) (hf : IsFinite X.hom) :
    ∃ (i : I) (Y : Over (D.obj i)), IsFinite Y.hom ∧ FP Y.hom ∧
      Nonempty ((baseChange (c.π.app i)).obj Y ≅ X) := by
  obtain ⟨i,Y,hy,⟨e⟩⟩ := objects D c hc X hx
  let E := Over.forget i ⋙ D
  let d := c.whisker (Over.forget i)
  let t : E ⟶ (Functor.const _).obj (D.obj i) :=
    { app := fun j => D.map j.hom
      naturality := by intros; simp [E,← D.map_comp] }
  have hd : IsLimit d := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  have {j k : Over i} (a : j ⟶ k) : IsAffineHom (E.map a) := by
    change IsAffineHom (D.map a.left)
    infer_instance
  have (j : Over i) : CompactSpace (E.obj j) := by change CompactSpace (D.obj j.left); infer_instance
  have (j : Over i) : QuasiSeparatedSpace (E.obj j) := by
    change QuasiSeparatedSpace (D.obj j.left); infer_instance
  obtain ⟨j,hj⟩ := propertyOverDiagram @IsFinite E d hd Y hy t (c.π.app i)
    (fun j => c.w j.hom) finiteSpread (propertyIso @IsFinite e hf)
  exact ⟨j.left,_,hj,fp_baseChange hy (D.map j.hom),⟨refineModel D c j.hom Y ≪≫ e⟩⟩

namespace System
variable {A : Type u} [CommRing A] [HenselianLocalRing A] (D : System A)
def diagram : Finset A ⥤ CommRingCat.{u} where
  obj i := (D.obj i).B
  map h := CommRingCat.ofHom (D.map (leOfHom h))
  map_id i := CommRingCat.hom_ext (D.identity i)
  map_comp h g := CommRingCat.hom_ext (D.composition (leOfHom h) (leOfHom g)).symm

def cone : Cocone D.diagram where
  pt := .of A
  ι.app i := CommRingCat.ofHom (D.obj i).leg
  ι.naturality i j h := by
    exact CommRingCat.hom_ext (D.comm (leOfHom h))

def colimit : IsColimit D.cone := by
  have := reflectsColimit_of_reflectsIsomorphisms D.diagram (forget CommRingCat)
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro a
    obtain ⟨i,x,h⟩ := D.onto a
    exact ⟨i,x,h.symm⟩
  · intro i x y e
    obtain ⟨j,h,hj⟩ := D.eventual i x y e
    exact ⟨j,homOfLE h,hj⟩
end System


lemma lineSquare {R B : Type u} [CommRing R] [CommRing B]
    (p : Spec (.of R) ⟶ Spec (.of B)) :
    ∃ g, IsPullback g (line R).hom (line B).hom p := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (.of B)) 1
  obtain ⟨E⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (.of R)) 1
  obtain ⟨_,g,_,_,_,_,hg,_⟩ := SchemeFoundations.RelativeProjectiveSpace.baseChange p 1 C E
  exact ⟨g,hg⟩

lemma relativeFinite {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    (c : Cone D) (hc : IsLimit c) {i : I} (P : Over (D.obj i))
    [QuasiCompact P.hom] [QuasiSeparated P.hom]
    {Y U : Scheme.{u}} (f : Y ⟶ U) [IsFinite f] [LocallyOfFinitePresentation f]
    (u : U ⟶ c.pt) (a : U ⟶ P.left) (ha : IsPullback a u P.hom (c.π.app i)) :
    ∃ (j : Over i) (Z : Scheme.{u}) (g : Z ⟶ (GeoVolumeTwo.Limits.stages D P).obj j)
      (q : Y ⟶ Z) (l : U ⟶ (GeoVolumeTwo.Limits.stages D P).obj j),
      IsFinite g ∧ LocallyOfFinitePresentation g ∧
      IsPullback l u (structureMap P (D.map j.hom)) (c.π.app j.left) ∧ IsPullback q f g l := by
  let e := ha.isoPullback
  let X : Over (stageCone D c P).pt := Over.mk (f ≫ e.hom)
  obtain ⟨j,Z,hz,hfp,⟨b⟩⟩ := finiteModels _ _ (stageLimit D c P hc) X
    (show FP (f ≫ e.hom) from ⟨inferInstance,inferInstance,inferInstance⟩)
    (show IsFinite (f ≫ e.hom) from inferInstance)
  let p := (stageCone D c P).π.app j
  let q := b.inv.left ≫ projection Z p
  refine ⟨j,Z.left,Z.hom,q,e.hom ≫ p,hz,hfp.2.2,?_,?_⟩
  · refine (stageSquare D c P j).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [p]) ?_ (by simp) (by simp)
    change pullback.snd _ _ ≫ 𝟙 _ = e.inv ≫ u
    rw [Category.comp_id, Iso.eq_inv_comp]
    exact ha.isoPullback_hom_snd
  · have h : IsPullback q (f ≫ e.hom) Z.hom p := by
      refine IsPullback.of_iso_pullback ?_ ((Over.forget _).mapIso b.symm) rfl (Over.w b.inv)
      constructor
      change (b.inv.left ≫ pullback.fst _ _) ≫ Z.hom = X.hom ≫ p
      rw [Category.assoc,pullback.condition,← Category.assoc]
      exact congrArg (· ≫ p) (Over.w b.inv)
    exact h.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp)

open Opposite
theorem models : Specs.GeoVolumeTwo.EtaHenselStages.models.{u} := by
  intro A _ _ D Y f _ _
  let E := D.diagram.op ⋙ Scheme.Spec
  let c := Scheme.Spec.mapCone D.cone.op
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec D.colimit.op
  have (i : (Finset A)ᵒᵖ) : IsAffine (E.obj i) := by
    change IsAffine (Spec (D.obj i.unop).B)
    infer_instance
  let i : (Finset A)ᵒᵖ := op ∅
  let P : Over (E.obj i) := line (D.obj i.unop).B
  have : IsProper P.hom := SchemeFoundations.ProperProjectiveSpace.isProper _ 1
  obtain ⟨a,ha⟩ := lineSquare (R := A) (B := (D.obj i.unop).B) (c.π.app i)
  obtain ⟨j,Z,g,q,l,hg,hp,hl,hq⟩ := relativeFinite E c hc P f (line A).hom a ha
  obtain ⟨b,hb⟩ := lineSquare (R := (D.obj j.left.unop).B) (B := (D.obj i.unop).B) (E.map j.hom)
  let e : (line (D.obj j.left.unop).B).left ≅ (GeoVolumeTwo.Limits.stages E P).obj j :=
    hb.isoPullback
  refine ⟨j.left.unop,Z,g ≫ e.inv,l ≫ e.inv,q,inferInstance,inferInstance,?_,?_⟩
  · refine hl.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      ?_ (by simp; rfl)
    change pullback.snd _ _ ≫ 𝟙 _ = e.inv ≫ _
    rw [Category.comp_id,Iso.eq_inv_comp]
    exact hb.isoPullback_hom_snd
  · exact hq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm
      (by simp) (by simp) (by simp) (by simp)

namespace System
variable {A : Type u} [CommRing A] [HenselianLocalRing A] (D : System A)

def fields : Finset A ⥤ CommRingCat.{u} where
  obj i := .of (ResidueField (D.obj i).B)
  map h := CommRingCat.ofHom (ResidueField.map (D.map (leOfHom h)))
  map_id i := by
    apply CommRingCat.hom_ext
    ext x
    obtain ⟨a,rfl⟩ := residue_surjective x
    exact congrArg (residue (D.obj i).B) (DFunLike.congr_fun (D.identity i) a)
  map_comp {i j k} h g := by
    apply CommRingCat.hom_ext
    ext x
    obtain ⟨a,rfl⟩ := residue_surjective x
    exact congrArg (residue (D.obj k).B)
      (DFunLike.congr_fun (D.composition (leOfHom h) (leOfHom g)).symm a)

def fieldCone : Cocone D.fields where
  pt := .of (ResidueField A)
  ι.app i := CommRingCat.ofHom (ResidueField.map (D.obj i).leg)
  ι.naturality i j h := CommRingCat.hom_ext (D.resComm (leOfHom h))

def fieldColimit : IsColimit D.fieldCone := by
  have := reflectsColimit_of_reflectsIsomorphisms D.fields (forget CommRingCat)
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro a
    obtain ⟨i,x,h⟩ := D.resOnto a
    exact ⟨i,x,h.symm⟩
  · intro i x y e
    obtain ⟨j,h,hj⟩ := D.resEventual i x y e
    exact ⟨j,homOfLE h,hj⟩
end System

universe v
variable {S T W : Scheme.{u}} {M : Type v} [Group M]

lemma fieldMap {K L : Type u} [Field K] [Field L] (f : Spec (.of K) ⟶ Spec (.of L)) :
    Flat f ∧ Surjective f := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective f
  let := a.hom.toAlgebra
  exact (flat_and_surjective_SpecMap_iff a).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

lemma Cover.torsor_of_pullback (E : Cover S M) (F : Cover T M)
    (r : S ⟶ T) [Surjective r] (t : E.X ⟶ F.X)
    (h : IsPullback t E.p F.p r) (he : ∀ m, E.act m ≫ t = t ≫ F.act m)
    (ht : E.Torsor) : F.Torsor := by
  have hs := ht.1
  constructor
  · have : Surjective (t ≫ F.p) := by rw [h.w]; infer_instance
    exact ⟨Function.Surjective.of_comp (Scheme.Hom.surjective (t ≫ F.p))⟩
  intro K _ x y e
  let P := pullback (x ≫ F.p) r
  let p : P ⟶ Spec (.of K) := pullback.fst _ _
  obtain ⟨z,_⟩ := p.surjective (closedPoint K)
  let L := P.residueField z
  let a : Spec (.of L) ⟶ Spec (.of K) := P.fromSpecResidueField z ≫ p
  let b : Spec (.of L) ⟶ S := P.fromSpecResidueField z ≫ pullback.snd _ _
  have ea : (a ≫ x) ≫ F.p = b ≫ r := by
    simp only [a,b,p,Category.assoc,pullback.condition]
  have eb : (a ≫ y) ≫ F.p = b ≫ r := by rw [Category.assoc,← e,← Category.assoc,ea]
  let u := h.lift (a ≫ x) b ea
  let v := h.lift (a ≫ y) b eb
  have u₁ : u ≫ t = a ≫ x := h.lift_fst _ _ _
  have u₂ : u ≫ E.p = b := h.lift_snd _ _ _
  have v₁ : v ≫ t = a ≫ y := h.lift_fst _ _ _
  have v₂ : v ≫ E.p = b := h.lift_snd _ _ _
  obtain ⟨m,hm,uniq⟩ := ht.2 L u v (u₂.trans v₂.symm)
  obtain ⟨_,_⟩ := fieldMap a
  have : Epi a := Flat.epi_of_flat_of_surjective a
  refine ⟨m,(cancel_epi a).mp ?_,fun n hn => uniq n ?_⟩
  · rw [← Category.assoc,← u₁,Category.assoc,← he,← Category.assoc,hm,v₁]
  · apply h.hom_ext
    · rw [Category.assoc,he,← Category.assoc,u₁,Category.assoc,hn,v₁]
    · rw [Category.assoc,E.over,u₂,v₂]

lemma descendActions (E : Cover S M) (r : S ⟶ T) [Flat r] [Surjective r] [QuasiCompact r]
    (p : W ⟶ T) [IsFinite p] (t : E.X ⟶ W) (h : IsPullback t E.p p r)
    (b : M → (W ⟶ W)) (hb : ∀ m, b m ≫ p = p) (he : ∀ m, E.act m ≫ t = t ≫ b m) :
    ∃ F : Cover T M, E.Descends F r := by
  have ht : Etale p := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Etale) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h.flip
    ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ E.etale
  have : Flat t := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  have : Surjective t := MorphismProperty.of_isPullback (P := @Surjective) h.flip inferInstance
  have : Epi t := Flat.epi_of_flat_of_surjective _
  have h1 : b 1 = 𝟙 W := (cancel_epi t).mp (by rw [← he,E.one,Category.id_comp,Category.comp_id])
  have hm (m n) : b (m*n) = b m ≫ b n := by
    apply (cancel_epi t).mp
    rw [← he,E.mul,Category.assoc,he,← Category.assoc,he,Category.assoc]
  let F : Cover T M := ⟨W,p,inferInstance,ht,b,hb,h1,hm⟩
  exact ⟨F,E.torsor_of_pullback F r t h he,t,h,he⟩

variable [Finite M]
omit [Group M] in
lemma finiteWithMaps {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    (c : Cone D) (hc : IsLimit c) (X : Over c.pt) (hx : FP X.hom) (hf : IsFinite X.hom)
    (a : M → (X ⟶ X)) :
    ∃ (j : I) (Z : Over (D.obj j)) (b : M → (Z ⟶ Z)) (t : X.left ⟶ Z.left),
      IsFinite Z.hom ∧ IsPullback t X.hom Z.hom (c.π.app j) ∧
      ∀ m, (a m).left ≫ t = t ≫ (b m).left := by
  obtain ⟨i,Y,hy,hfp,⟨e⟩⟩ := finiteModels D c hc X hx hf
  obtain ⟨k,hk⟩ := finiteRelativeMaps D c hc (fun _ : M => Y) (fun _ => Y)
    (fun _ => hfp) (fun _ => hfp) (fun m => e.hom ≫ a m ≫ e.inv)
  choose b hb using hk
  let Z := (baseChange (D.map k.hom)).obj Y
  let d : X ≅ (baseChange (c.π.app k.left)).obj Z := e.symm ≪≫ stageIso D c Y k
  have hd (m) : a m ≫ d.hom = d.hom ≫ (baseChange (c.π.app k.left)).map (b m) := by
    simp only [d,Iso.trans_hom,Iso.symm_hom,Category.assoc,hb,Iso.inv_hom_id_assoc]
  let p := projection Z (c.π.app k.left)
  refine ⟨k.left,Z,b,d.hom.left ≫ p,propertyBase @IsFinite _ hy,?_,fun m => ?_⟩
  · refine IsPullback.of_iso_pullback ?_ ((Over.forget _).mapIso d) rfl (Over.w d.hom)
    constructor
    change (d.hom.left ≫ pullback.fst _ _) ≫ Z.hom = X.hom ≫ _
    rw [Category.assoc,pullback.condition,← Category.assoc]
    exact congrArg (· ≫ _) (Over.w d.hom)
  · rw [← Category.assoc,← Over.comp_left,hd,Over.comp_left,Category.assoc]
    rw [show ((baseChange (c.π.app k.left)).map (b m)).left ≫ p = p ≫ (b m).left from
      pullback.lift_fst _ _ _,Category.assoc]

lemma relativeCover {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    (c : Cone D) (hc : IsLimit c) {i : I} (P : Over (D.obj i))
    [QuasiCompact P.hom] [QuasiSeparated P.hom]
    {U : Scheme.{u}} (u : U ⟶ c.pt) (a : U ⟶ P.left) (ha : IsPullback a u P.hom (c.π.app i))
    (E : Cover U M) :
    ∃ (j : Over i) (r : U ⟶ (GeoVolumeTwo.Limits.stages D P).obj j),
      IsPullback r u (structureMap P (D.map j.hom)) (c.π.app j.left) ∧
      r ≫ projection P (D.map j.hom) = a ∧
      ∀ {V : Scheme.{u}} (w : V ≅ (GeoVolumeTwo.Limits.stages D P).obj j),
      Flat (r ≫ w.inv) → Surjective (r ≫ w.inv) → QuasiCompact (r ≫ w.inv) →
      ∃ F : Cover V M, E.Descends F (r ≫ w.inv) := by
  let e := ha.isoPullback
  have := E.finite
  have := E.etale
  let X : Over (stageCone D c P).pt := Over.mk (E.p ≫ e.hom)
  let act : M → (X ⟶ X) := fun m => Over.homMk (E.act m)
    (by change E.act m ≫ E.p ≫ e.hom = _; rw [← Category.assoc,E.over]; rfl)
  obtain ⟨j,Z,b,t,hz,h,he⟩ := finiteWithMaps _ _ (stageLimit D c P hc) X
    (show FP (E.p ≫ e.hom) from ⟨inferInstance,inferInstance,inferInstance⟩)
    (show IsFinite (E.p ≫ e.hom) from inferInstance) act
  let p := (stageCone D c P).π.app j
  refine ⟨j,e.hom ≫ p,?_,?_,?_⟩
  · refine (stageSquare D c P j).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [p]) ?_ (by simp) (by simp)
    change pullback.snd _ _ ≫ 𝟙 _ = e.inv ≫ u
    rw [Category.comp_id,Iso.eq_inv_comp]
    exact ha.isoPullback_hom_snd
  · rw [Category.assoc,show p ≫ projection P (D.map j.hom) = pullback.fst _ _ from
      pullback.lift_fst _ _ _]
    exact ha.isoPullback_hom_fst
  · intro V w _ _ _
    refine descendActions E _ (Z.hom ≫ w.inv) t ?_ (fun m => (b m).left)
      (fun m => by rw [← Category.assoc,Over.w]) he
    refine h.of_iso (Iso.refl _) (Iso.refl _) e.symm w.symm (by simp) ?_ (by simp) ?_
    · change (E.p ≫ e.hom) ≫ e.inv = 𝟙 _ ≫ E.p
      simp
    · change p ≫ w.inv = e.inv ≫ (e.hom ≫ p) ≫ w.inv
      simp

abbrev sp {R B : Type u} [CommRing R] [CommRing B] (f : R →+* B) :=
  Spec.map (CommRingCat.ofHom f)

lemma closed_comm {R B : Type u} [CommRing R] [CommRing B] [IsLocalRing R] [IsLocalRing B]
    (f : R →+* B) [IsLocalHom f] :
    closed B ≫ sp f = sp (ResidueField.map f) ≫ closed R := by
  unfold closed sp
  rw [← Spec.map_comp,← Spec.map_comp]
  rfl

lemma closedSquare {R B : Type u} [CommRing R] [CommRing B] [IsLocalRing R] [IsLocalRing B]
    (f : R →+* B) [IsLocalHom f] {Y Z : Scheme.{u}} {u : Y ⟶ Spec (.of B)}
    {v : Z ⟶ Spec (.of R)} {q : Y ⟶ Z} (h : IsPullback q u v (sp f)) :
    ∃ r : pullback u (closed B) ⟶ pullback v (closed R),
      r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q ∧
      IsPullback r (pullback.snd _ _) (pullback.snd _ _) (sp (ResidueField.map f)) := by
  have big := (IsPullback.of_hasPullback u (closed B)).paste_horiz h
  rw [closed_comm] at big
  let r := pullback.lift (pullback.fst u (closed B) ≫ q)
    (pullback.snd u (closed B) ≫ sp (ResidueField.map f))
    (show _ = _ ≫ closed R by rw [Category.assoc]; exact big.w)
  have e : r ≫ pullback.fst v (closed R) = pullback.fst u (closed B) ≫ q :=
    pullback.lift_fst _ _ _
  refine ⟨r,e,IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)⟩
  rw [e]
  exact big

lemma refineSquare {U V W S T R Y Z : Scheme.{u}}
    {l : U ⟶ V} {u : U ⟶ S} {v : V ⟶ T} {w : W ⟶ R}
    {a : S ⟶ T} {b : R ⟶ T} {d : S ⟶ R} (e : d ≫ b = a)
    (hl : IsPullback l u v a) {m : W ⟶ V} (hm : IsPullback m w v b)
    {q : Y ⟶ Z} {f : Y ⟶ U} {g : Z ⟶ V} (hq : IsPullback q f g l) :
    ∃ (l' : U ⟶ W) (q' : Y ⟶ pullback g m), IsPullback l' u w d ∧
      IsPullback q' f (pullback.snd _ _) l' ∧ q' ≫ pullback.fst _ _ = q := by
  subst a
  let l' := hm.lift l (u ≫ d) (by rw [Category.assoc]; exact hl.w)
  have el : l' ≫ m = l := hm.lift_fst _ _ _
  have hw : l' ≫ w = u ≫ d := hm.lift_snd _ _ _
  let q' := pullback.lift q (f ≫ l') (show q ≫ g = _ ≫ m by rw [Category.assoc,el,hq.w])
  have eq : q' ≫ pullback.fst _ _ = q := pullback.lift_fst _ _ _
  refine ⟨l',q',IsPullback.of_right ?_ hw hm,IsPullback.of_right ?_
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _),eq⟩
  · rw [el]; exact hl
  · rw [eq,el]; exact hq


variable {A : Type u} [CommRing A] [HenselianLocalRing A]

lemma fieldCover (D : System A) (i : Finset A) {U V : Scheme.{u}}
    (u : U ⟶ Spec (.of (ResidueField A)))
    (v : V ⟶ Spec (.of (ResidueField (D.obj i).B))) [QuasiCompact v] [QuasiSeparated v]
    (a : U ⟶ V) (ha : IsPullback a u v (sp (ResidueField.map (D.obj i).leg))) (E : Cover U M) :
    ∃ (j : Finset A) (h : i ≤ j)
      (r : U ⟶ pullback v (sp (ResidueField.map (D.map h)))),
      IsPullback r u (pullback.snd _ _) (sp (ResidueField.map (D.obj j).leg)) ∧
      r ≫ pullback.fst _ _ = a ∧
      ∀ {W : Scheme.{u}} (w : W ≅ pullback v (sp (ResidueField.map (D.map h)))),
      ∃ F : Cover W M, E.Descends F (r ≫ w.inv) := by
  let B := D.fields.op ⋙ Scheme.Spec
  let c := Scheme.Spec.mapCone D.fieldCone.op
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec D.fieldColimit.op
  have (j : (Finset A)ᵒᵖ) : IsAffine (B.obj j) := by
    change IsAffine (Spec (.of (ResidueField (D.obj j.unop).B)))
    infer_instance
  let P : Over (B.obj (op i)) := Over.mk v
  have : QuasiCompact P.hom := ‹QuasiCompact v›
  have : QuasiSeparated P.hom := ‹QuasiSeparated v›
  obtain ⟨j,r,hr,er,desc⟩ := relativeCover B c hc P u a ha E
  refine ⟨j.left.unop,leOfHom j.hom.unop,r,hr,er,fun {W} w => ?_⟩
  let d := sp (ResidueField.map (D.obj j.left.unop).leg)
  obtain ⟨hd,hs⟩ := fieldMap (K := ResidueField A) (L := ResidueField (D.obj j.left.unop).B) d
  have : Flat r := MorphismProperty.of_isPullback (P := @Flat) hr.flip hd
  have : Surjective r := MorphismProperty.of_isPullback (P := @Surjective) hr.flip hs
  have : QuasiCompact r := MorphismProperty.of_isPullback (P := @QuasiCompact) hr.flip
    (show QuasiCompact d from inferInstance)
  exact desc w inferInstance inferInstance inferInstance

lemma transportFiber {U V W K L N : Scheme.{u}} {u : U ⟶ K} {v : V ⟶ L} {w : W ⟶ N}
    {b : N ⟶ L} {d : K ⟶ N} {t : W ⟶ V} (ht : IsPullback t w v b)
    {r : U ⟶ pullback v b} (hr : IsPullback r u (pullback.snd v b) d) :
    IsPullback (r ≫ ht.isoPullback.inv) u w d ∧
    (r ≫ ht.isoPullback.inv) ≫ t = r ≫ pullback.fst _ _ := by
  constructor
  · refine hr.of_iso (Iso.refl _) ht.isoPullback.symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) ?_ (by simp)
    rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,Iso.eq_inv_comp]
    exact ht.isoPullback_hom_snd
  · rw [Category.assoc,show ht.isoPullback.inv ≫ t = pullback.fst _ _ by
      rw [Iso.inv_comp_eq]; exact ht.isoPullback_hom_fst.symm]

lemma fiberCompatibility {Y Z W : Scheme.{u}} {R B C : Type u} [CommRing R] [CommRing B]
    [CommRing C] [IsLocalRing B] [IsLocalRing C] {d : R →+* C}
    {l : C →+* B} [IsLocalHom l]
    {u : Y ⟶ Spec (.of B)} {v : Z ⟶ Spec (.of R)}
    {q : Y ⟶ Z} {p : W ⟶ Z} {w : W ⟶ Spec (.of C)}
    {k : Y ⟶ W} (e : k ≫ p = q) (ek : k ≫ w = u ≫ sp l) (hp : IsPullback p w v (sp d))
    {r : pullback u (closed B) ⟶ pullback w (closed C)}
    (er : r ≫ pullback.fst _ _ ≫ p = pullback.fst _ _ ≫ q)
    (es : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ sp (ResidueField.map l)) :
    r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k := by
  apply hp.hom_ext
  · rw [Category.assoc,er,Category.assoc,e]
  · rw [Category.assoc,pullback.condition,← Category.assoc,es,Category.assoc _ k w,ek,
      ← Category.assoc (pullback.fst _ _),pullback.condition,Category.assoc,Category.assoc,
      closed_comm]

set_option maxHeartbeats 800000 in
theorem descent : Specs.GeoVolumeTwo.EtaHenselStages.descent.{u,v} := by
  intro A _ _ D Y f _ _ M _ _ E
  obtain ⟨i,Z,g,l,q,hg,hfp,hl,hq⟩ := models A D f
  let B := (D.obj i).B
  let u := f ≫ (line A).hom
  let v := g ≫ (line B).hom
  have : IsProper (line B).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ 1
  have : IsProper v := by unfold v; infer_instance
  obtain ⟨a,ea,ha⟩ := closedSquare (D.obj i).leg (hq.paste_vert hl)
  obtain ⟨j,h,r,hr,er,desc⟩ := fieldCover D i (pullback.snd u (closed A))
    (pullback.snd v (closed B)) a ha E
  let C := (D.obj j).B
  obtain ⟨m,hm⟩ := lineSquare (sp (D.map h))
  have e : sp (D.obj j).leg ≫ sp (D.map h) = sp (D.obj i).leg := by
    unfold sp
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (D.comm h))
  obtain ⟨l',q',hl',hq',eq⟩ := refineSquare e hl hm hq
  let g' := pullback.snd g m
  let w := g' ≫ (line C).hom
  have hW : IsPullback (pullback.fst g m) w v (sp (D.map h)) :=
    (IsPullback.of_hasPullback g m).paste_vert hm
  obtain ⟨t,et,ht⟩ := closedSquare (D.map h) hW
  obtain ⟨F,hF⟩ := desc ht.isoPullback
  obtain ⟨hr',ert⟩ := transportFiber ht hr
  refine ⟨j,_,g',l',q',r ≫ ht.isoPullback.inv,F,?_,?_,hl',hq',?_,hr',hF⟩
  · unfold g'; infer_instance
  · unfold g'; infer_instance
  · refine fiberCompatibility eq (hq'.paste_vert hl').w hW ?_ hr'.w
    rw [← et,← Category.assoc,ert,er,ea]

end GeoVolumeTwo.EtaHenselStages
