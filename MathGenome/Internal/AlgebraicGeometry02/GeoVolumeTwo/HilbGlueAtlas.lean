import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbGlueAtlas
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbClosed
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.AlgebraicGeometry.Sites.BigZariski
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo.Hilb
open AlgebraicGeometry.Scheme.IdealSheafData
open Specs.GeoVolumeTwo.HilbGlueAtlas
universe u
noncomputable section
namespace GeoVolumeTwo.HilbGlueAtlas
open HilbClosed
set_option backward.isDefEq.respectTransparency false

variable {T U V W : Scheme.{u}}

/- On an affine target we can refine to a finite affine cover. Finite intersections
commute with open restriction, and the pushforwards used here are quasi-compact. -/
lemma restrictInf {ι : Type u} [Finite ι] (J : ι → T.IdealSheafData)
    (g : U ⟶ T) [IsOpenImmersion g] :
    (⨅ i, J i).comap g = ⨅ i, (J i).comap g := by
  apply Scheme.IdealSheafData.ext
  funext A
  simp only [ideal_iInf, ideal_comap_of_isOpenImmersion, iInf_apply, Ideal.comap_iInf]

lemma restrictMap (I : V.IdealSheafData) (f : V ⟶ T) [QuasiCompact f]
    (g : U ⟶ T) [IsOpenImmersion g] :
    (I.map f).comap g = (I.comap (pullback.snd g f)).map (pullback.fst g f) := by
  have sq := (IsPullback.of_hasPullback (pullback.snd g f) I.subschemeι).flip.paste_vert
    (IsPullback.of_hasPullback g f).flip
  rw [map, show I.comap (pullback.snd g f) = (pullback.fst _ I.subschemeι).ker from rfl, map_ker]
  apply Scheme.IdealSheafData.ext
  funext A
  rw [ideal_comap_of_isOpenImmersion, Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _ sq.flip]

lemma idealExt (C : T.OpenCover.{u}) (I J : T.IdealSheafData)
    (h : ∀ i, I.comap (C.f i) = J.comap (C.f i)) : I = J := by
  apply kerExt
  intro S f
  rw [localKer I f (C.pullback₁ f), localKer J f (C.pullback₁ f)]
  apply forall_congr'
  intro i
  rw [← C.pullbackHom_map f i, ← restrictKer, ← restrictKer J, h]

lemma finiteGlue (C : T.OpenCover.{u}) [Finite C.I₀] [∀ i, QuasiCompact (C.f i)]
    (I : ∀ i, (C.X i).IdealSheafData)
    (h : ∀ i j, (I i).comap (pullback.fst (C.f i) (C.f j)) =
      (I j).comap (pullback.snd (C.f i) (C.f j))) :
    ∃ J : T.IdealSheafData, ∀ i, J.comap (C.f i) = I i := by
  refine ⟨⨅ i, (I i).map (C.f i), fun i => le_antisymm ?_ ?_⟩
  · exact le_map_iff_comap_le.mp (iInf_le _ i)
  rw [restrictInf]
  apply le_iInf
  intro j
  rw [restrictMap, le_map_iff_comap_le, h]

section
variable (C : T.OpenCover.{u}) (I : ∀ i, (C.X i).IdealSheafData)

def Matches (f : U ⟶ T) (J : U.IdealSheafData) : Prop :=
  ∀ (i : C.I₀) {S : Scheme.{u}} (a : S ⟶ U) (b : S ⟶ C.X i),
    a ≫ f = b ≫ C.f i → J.comap a = (I i).comap b

lemma uniqueMatch {f : U ⟶ T} {J K : U.IdealSheafData}
    (hj : Matches C I f J) (hk : Matches C I f K) : J = K := by
  apply idealExt (C.pullback₁ f)
  intro i
  exact (hj i _ _ (C.pullbackHom_map f i).symm).trans (hk i _ _ (C.pullbackHom_map f i).symm).symm

lemma matchAffine [IsAffine U] (f : U ⟶ T)
    (h : ∀ i, Matches C I (C.f i) (I i)) : ∃ J, Matches C I f J := by
  let D : U.OpenCover := C.pullback₁ f
  let A := D.affineRefinement.openCover
  let E := A.finiteSubcover
  have r (j : E.I₀) : ∃ (i : C.I₀) (b : E.X j ⟶ C.X i), E.f j ≫ f = b ≫ C.f i := by
    let z : A.I₀ := A.idx j.val
    let a := (D.X z.1).affineCover.f z.2
    refine ⟨z.1, a ≫ C.pullbackHom f z.1, ?_⟩
    change (a ≫ D.f z.1) ≫ f = _
    rw [Category.assoc, Category.assoc, C.pullbackHom_map]
  choose i b hb using r
  have inst (j : E.I₀) : IsAffine (E.X j) := by
    change IsAffine (A.X (A.idx j.val))
    infer_instance
  have qc (j : E.I₀) : QuasiCompact (E.f j) := by infer_instance
  obtain ⟨J,hJ⟩ := finiteGlue E (fun j => (I (i j)).comap (b j)) (by
    intro j k
    rw [← comap_comp, ← comap_comp]
    apply h (i j) (i k)
    rw [Category.assoc, Category.assoc, ← hb, ← hb, pullback.condition_assoc])
  refine ⟨J, ?_⟩
  intro l S a c hc
  apply idealExt (E.pullback₁ a)
  intro j
  rw [← comap_comp, ← E.pullbackHom_map a j, comap_comp, hJ, ← comap_comp, ← comap_comp]
  apply h (i j) l
  rw [Category.assoc, Category.assoc, ← hb, ← hc, ← Category.assoc, E.pullbackHom_map, Category.assoc]

/-- Descend compatible ideals by constructing them first on every affine open. -/
lemma glueIdeals (h : ∀ i, Matches C I (C.f i) (I i)) :
    ∃ J : T.IdealSheafData, ∀ i, J.comap (C.f i) = I i := by
  choose K hk using fun A : T.affineOpens => matchAffine C I A.1.ι h
  obtain ⟨J,hJ⟩ := glue K (by
    intro A B e
    apply uniqueMatch C I _ (hk A)
    intro i S a b hab
    rw [← comap_comp]
    apply hk B
    simpa using hab)
  refine ⟨J, fun i => ?_⟩
  let D := T.affineCover
  apply idealExt (D.pullback₁ (C.f i))
  intro j
  let A : T.affineOpens := ⟨(D.f j).opensRange, isAffineOpen_opensRange _⟩
  let a := D.pullbackHom (C.f i) j ≫ IsOpenImmersion.lift A.1.ι (D.f j) (by simp [A])
  have e : a ≫ A.1.ι = (D.pullback₁ (C.f i)).f j ≫ C.f i := by
    simp [a, D.pullbackHom_map]
  rw [← comap_comp, ← e, comap_comp, hJ]
  exact hk A i _ _ e
end

open Opposite
variable {B : Scheme.{u}} {X : Over B} {d : ℕ}
/-- Include the structure morphism among the data to work on the big Zariski site. -/
def Total (X : Over B) (d : ℕ) (T : Scheme.{u}) := Σ p : T ⟶ B, Family X d (Over.mk p)

def res (s : Total X d T) (f : U ⟶ T) : Total X d U :=
  ⟨f ≫ s.1, inverseIdeal X (Over.homMk f rfl : Over.mk (f ≫ s.1) ⟶ Over.mk s.1) s.2.val,
    (HilbFunctor.laws X d).stable _ s.2⟩

def pack {Y : Over B} (I : Family X d Y) : Total X d Y.left := ⟨Y.hom, I⟩

lemma pack_inj {Y : Over B} {I J : Family X d Y} (h : pack I = pack J) : I = J :=
  eq_of_heq (Sigma.mk.inj h).2

lemma res_pack {R S : Over B} (I : Family X d S) (f : R ⟶ S) :
    res (pack I) f.left =
      pack (Y := R) (X := X) (d := d) ⟨inverseIdeal X f I.val, (HilbFunctor.laws X d).stable f I⟩ := by
  obtain ⟨R,_,p⟩ := R
  obtain ⟨a,_,h⟩ := f
  change R ⟶ S.left at a
  dsimp at h
  rw [Category.comp_id] at h
  subst p
  rfl

lemma res_id (s : Total X d T) : res s (𝟙 T) = s := by
  obtain ⟨p,I⟩ := s
  refine (res_pack I (𝟙 _)).trans ?_
  exact congrArg (pack (Y := Over.mk p) (X := X) (d := d)) (Subtype.ext ((HilbFunctor.laws X d).identity _ _))

lemma res_comp (s : Total X d T) (f : U ⟶ T) (g : V ⟶ U) :
    res s (g ≫ f) = res (res s f) g := by
  obtain ⟨p,I⟩ := s
  let a : Over.mk (f ≫ p) ⟶ Over.mk p := Over.homMk f rfl
  let b : Over.mk (g ≫ f ≫ p) ⟶ Over.mk (f ≫ p) := Over.homMk g rfl
  refine (res_pack I (b ≫ a)).trans ?_
  exact congrArg (pack (Y := Over.mk (g ≫ f ≫ p)) (X := X) (d := d))
    (Subtype.ext ((HilbFunctor.laws X d).composition a b _))

def totalFunctor (X : Over B) (d : ℕ) : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := Total X d T.unop
  map f := TypeCat.ofHom fun s => res s f.unop
  map_id _ := by apply ConcreteCategory.hom_ext; exact res_id
  map_comp f g := by apply ConcreteCategory.hom_ext; exact fun s => res_comp s _ _

def spaceCover (X Y : Over B) (C : Y.left.OpenCover.{u}) :
    (space X Y).OpenCover.{u} where
  I₀ := C.I₀
  X i := space X (Over.mk (C.f i ≫ Y.hom))
  f i := change X (Over.homMk (C.f i) rfl : Over.mk (C.f i ≫ Y.hom) ⟶ Y)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro x
      obtain ⟨i,y,hy⟩ := C.exists_eq (proj X Y x)
      obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback
        (HilbFunctor.changeSquare X (Over.homMk (C.f i) rfl : Over.mk (C.f i ≫ Y.hom) ⟶ Y)) x y hy.symm
      exact ⟨i,z,hz⟩
    · intro i
      exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
        (HilbFunctor.changeSquare X (Over.homMk (C.f i) rfl : Over.mk (C.f i ≫ Y.hom) ⟶ Y)).flip
        (inferInstanceAs (IsOpenImmersion (C.f i)))

lemma degreeLocal (p : V ⟶ T) (C : T.OpenCover.{u})
    (h : ∀ i, Degree (C.pullbackHom p i) d) : Degree p d := by
  have hf : IsFinite p := IsZariskiLocalAtTarget.of_openCover C fun i => (h i).1
  have ht : Flat p := IsZariskiLocalAtTarget.of_openCover C fun i => (h i).2.1
  refine ⟨hf, ht, IsZariskiLocalAtTarget.of_openCover C fun i => (h i).2.2.1, ?_⟩
  intro x
  obtain ⟨i,y,rfl⟩ := C.exists_eq x
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ (IsPullback.of_hasPullback p (C.f i)) y]
  exact (h i).2.2.2 y

lemma degreeInv {Y : Over B} (C : Y.left.OpenCover.{u}) (J : (space X Y).IdealSheafData)
    (h : ∀ i, Degree ((J.comap ((spaceCover X Y C).f i)).subschemeι ≫
      proj X (Over.mk (C.f i ≫ Y.hom))) d) : Degree (J.subschemeι ≫ proj X Y) d := by
  apply degreeLocal _ C
  intro i
  let f : Over.mk (C.f i ≫ Y.hom) ⟶ Y := Over.homMk (C.f i) rfl
  obtain ⟨a,sq⟩ := HilbFunctor.kerSquare J.subschemeι (change X f)
  have big := sq.paste_vert (HilbFunctor.changeSquare X f)
  have hi : Degree ((inverseIdeal X f J).subschemeι ≫ proj X (Over.mk (C.f i ≫ Y.hom))) d := by
    rw [inverseComap]; exact h i
  refine HilbFunctor.pullDegree (a := big.isoPullback.inv) (g := 𝟙 _) ?_ hi
  apply IsPullback.of_horiz_isIso (fst := big.isoPullback.inv)
  exact ⟨by rw [Category.comp_id]; exact big.isoPullback_inv_snd⟩

lemma totalExt (C : T.OpenCover.{u}) (s t : Total X d T)
    (h : ∀ i, res s (C.f i) = res t (C.f i)) : s = t := by
  obtain ⟨p,I⟩ := s
  obtain ⟨q,J⟩ := t
  have e : p = q := C.hom_ext _ _ fun i => congrArg Sigma.fst (h i)
  subst q
  apply congrArg (pack (Y := Over.mk p) (X := X) (d := d))
  apply Subtype.ext
  apply idealExt (spaceCover X (Over.mk p) C)
  intro i
  let f : Over.mk (C.f i ≫ p) ⟶ Over.mk p := Over.homMk (C.f i) rfl
  have e' := (res_pack I f).symm.trans ((h i).trans (res_pack J f))
  have eq := congrArg Subtype.val (pack_inj e')
  dsimp only at eq
  rw [inverseComap, inverseComap] at eq
  exact eq

lemma matchSpace {R S : Over B} (I : Family X d R) (J : Family X d S)
    (a : U ⟶ space X R) (b : U ⟶ space X S)
    (e : a ≫ pullback.fst X.hom R.hom = b ≫ pullback.fst X.hom S.hom)
    (h : res (pack I) (a ≫ proj X R) = res (pack J) (b ≫ proj X S)) :
    I.val.comap a = J.val.comap b := by
  let P := Over.mk ((a ≫ proj X R) ≫ R.hom)
  let f : P ⟶ R := Over.homMk (a ≫ proj X R) rfl
  let g : P ⟶ S := Over.homMk (b ≫ proj X S) (congrArg Sigma.fst h.symm)
  have he := (res_pack I f).symm.trans (h.trans (res_pack J g))
  have eq := congrArg Subtype.val (pack_inj he)
  dsimp only at eq
  rw [inverseComap, inverseComap] at eq
  let l : U ⟶ space X P := pullback.lift (a ≫ pullback.fst _ _) (𝟙 U)
    (by simp [P,proj,pullback.condition])
  have ha : l ≫ change X f = a := by apply pullback.hom_ext <;> simp [l,change,proj,f]
  have hb : l ≫ change X g = b := by apply pullback.hom_ext <;> simp [l,change,proj,g,e]
  rw [← ha, ← hb, comap_comp, comap_comp, eq]


lemma unpack {p : T ⟶ B} (s : Total X d T) (h : s.1 = p) :
    ∃ I : Family X d (Over.mk p), pack I = s := by
  subst p
  exact ⟨s.2,rfl⟩

lemma totalGlue (C : T.OpenCover.{u}) (s : ∀ i, Total X d (C.X i))
    (h : ∀ i j {S : Scheme.{u}} (a : S ⟶ C.X i) (b : S ⟶ C.X j),
      a ≫ C.f i = b ≫ C.f j → res (s i) a = res (s j) b) :
    ∃ t : Total X d T, ∀ i, res t (C.f i) = s i := by
  let p := C.glueMorphisms (fun i => (s i).1) (fun i j =>
    congrArg Sigma.fst (h i j _ _ pullback.condition))
  choose I hi using fun i => unpack (p := C.f i ≫ p) (s i) (by simp [p])
  let D := spaceCover X (Over.mk p) C
  obtain ⟨J,hJ⟩ := glueIdeals D (fun i => (I i).val) (by
    intro i j S a b hab
    apply matchSpace
    · have e := congrArg (fun f => f ≫ pullback.fst X.hom p) hab
      simpa [D,spaceCover,change] using e
    · rw [hi, hi]
      apply h
      have e := congrArg (fun f => f ≫ proj X (Over.mk p)) hab
      simpa [D,spaceCover,change,proj] using e)
  have hd : Degree (J.subschemeι ≫ proj X (Over.mk p)) d := by
    apply degreeInv C
    intro i
    rw [hJ]
    exact (I i).property
  let L : Family X d (Over.mk p) := ⟨J,hd⟩
  refine ⟨pack L, fun i => ?_⟩
  let f : Over.mk (C.f i ≫ p) ⟶ Over.mk p := Over.homMk (C.f i) rfl
  refine (res_pack L f).trans (Eq.trans ?_ (hi i))
  apply congrArg (pack (Y := Over.mk (C.f i ≫ p)) (X := X) (d := d))
  apply Subtype.ext
  dsimp only
  rw [inverseComap]
  exact hJ i

def totalSheaf (X : Over B) (d : ℕ) : Sheaf Scheme.zariskiTopology.{u} (Type u) := by
  refine ⟨totalFunctor X d, ?_⟩
  rw [isSheaf_iff_isSheaf_of_type,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small.{u}]
  intro T C x hx
  obtain ⟨t, ht⟩ := totalGlue C (fun i => x (C.f i) (.mk i)) (by
    intro i j S a b hab
    exact hx a b (.mk i) (.mk j) hab)
  refine ⟨t, ?_, ?_⟩
  · rintro S e ⟨i⟩
    exact ht i
  · intro t' h
    exact totalExt C t' t fun i => (h (C.f i) (.mk i)).trans (ht i).symm

variable {H : Scheme.{u}}
def InImage (j : Total X d H) (s : Total X d T) := ∃ a : T ⟶ H, res j a = s
def Monic (j : Total X d H) := ∀ (S : Scheme.{u}), Function.Injective (res (U := S) j)
def OpenTest (j : Total X d H) := ∀ (S : Scheme.{u}) [IsAffine S] (s : Total X d S),
  ∃ A : S.Opens, ∀ (R : Scheme.{u}) [IsAffine R] (a : R ⟶ S),
    InImage j (res s a) ↔ Set.range a ⊆ A

lemma monic_all (j : Total X d H)
    (h : ∀ (S : Scheme.{u}) [IsAffine S], Function.Injective (res (U := S) j)) :
    Monic j := by
  intro S a b e
  apply S.affineCover.hom_ext
  intro i
  apply h
  rw [res_comp, res_comp j b, e]

lemma imageLocal {j : Total X d H} (hj : Monic j) (s : Total X d T)
    (C : T.OpenCover.{u}) (h : ∀ i, InImage j (res s (C.f i))) : InImage j s := by
  unfold InImage at h
  choose f hf using h
  have hc (i k : C.I₀) : pullback.fst (C.f i) (C.f k) ≫ f i =
      pullback.snd (C.f i) (C.f k) ≫ f k := by
    apply hj
    rw [res_comp, res_comp j (f k), hf, hf, ← res_comp, ← res_comp, pullback.condition]
  refine ⟨C.glueMorphisms f hc, totalExt C _ _ fun i => ?_⟩
  rw [← res_comp, C.ι_glueMorphisms]
  exact hf i

/-- Field probes describe the underlying set of the open chart locus. -/
def locusSet (j : Total X d H) (s : Total X d T) : Set T :=
  {x | ∃ (K : Type u) (_ : Field K) (f : Spec (.of K) ⟶ T),
    x ∈ Set.range f ∧ InImage j (res s f)}

lemma imageRange {j : Total X d H} {s : Total X d T} {f : U ⟶ T}
    (h : InImage j (res s f)) : Set.range f ⊆ locusSet j s := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha⟩ := h
  let g := U.fromSpecResidueField x
  refine ⟨U.residueField x, inferInstance, g ≫ f, ?_, ?_⟩
  · obtain ⟨y,hy⟩ : x ∈ Set.range g := by simp [g]
    exact ⟨y, congrArg (fun z : U => f z) hy⟩
  · exact ⟨g ≫ a, by rw [res_comp, ha, ← res_comp]⟩

lemma rangeAffine {j : Total X d H} (ho : OpenTest j) (s : Total X d T)
    [IsAffine U] (a : U ⟶ T) [IsOpenImmersion a] :
    ∃ A : U.Opens, (∀ x, a x ∈ locusSet j s → x ∈ A) ∧
      ∀ (S : Scheme.{u}) [IsAffine S] (b : S ⟶ U),
        InImage j (res s (b ≫ a)) ↔ Set.range b ⊆ A := by
  obtain ⟨A,hA⟩ := ho U (res s a)
  refine ⟨A, ?_, fun S _ b => by rw [res_comp]; exact hA S b⟩
  rintro x ⟨K,hK,f,⟨y,hy⟩,hf⟩
  have hr : Set.range f ⊆ Set.range a := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z y, hy]
    exact ⟨_,rfl⟩
  let b := IsOpenImmersion.lift a f hr
  have he : b ≫ a = f := IsOpenImmersion.lift_fac _ _ _
  have hx : b y = x := a.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, he, hy])
  exact (hA _ b).mp (by rw [← res_comp, he]; exact hf) ⟨y,hx⟩

lemma imageOnOpen {j : Total X d H} (hj : Monic j) (ho : OpenTest j)
    (s : Total X d T) (f : U ⟶ T) [IsOpenImmersion f]
    (hf : Set.range f ⊆ locusSet j s) : InImage j (res s f) := by
  apply imageLocal hj _ U.affineCover
  intro i
  let a := U.affineCover.f i ≫ f
  obtain ⟨A,hA,h⟩ := rangeAffine ho s a
  rw [← res_comp]
  have e := (h _ (𝟙 _)).mpr (by
    rintro _ ⟨x,rfl⟩
    exact hA _ (hf ⟨U.affineCover.f i x,rfl⟩))
  rwa [Category.id_comp] at e

lemma openLocus {j : Total X d H} (hj : Monic j) (ho : OpenTest j)
    (s : Total X d T) : IsOpen (locusSet j s) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨i,y,rfl⟩ := T.affineCover.exists_eq x
  let a := T.affineCover.f i
  obtain ⟨A,hA,h⟩ := rangeAffine ho s a
  have ht : InImage j (res s (A.ι ≫ a)) := by
    apply imageLocal hj _ A.toScheme.affineCover
    intro k
    rw [← res_comp, ← Category.assoc]
    apply (h _ _).mpr
    rintro _ ⟨z,rfl⟩
    exact (A.toScheme.affineCover.f k z).property
  exact ⟨_, imageRange ht, IsOpenImmersion.isOpen_range _, ⟨⟨y,hA y hx⟩,rfl⟩⟩

def chartMap (j : Total X d H) : yoneda.obj H ⟶ (totalSheaf X d).obj :=
  yonedaEquiv.symm j

lemma chartOpen {j : Total X d H} (hj : Monic j) (ho : OpenTest j) :
    IsOpenImmersion.presheaf (chartMap j) := by
  apply MorphismProperty.relative.of_exists
  intro T g
  let s : Total X d T := yonedaEquiv g
  have eg : g = chartMap s := (yonedaEquiv.symm_apply_apply g).symm
  rw [eg]
  let A : T.Opens := ⟨_,openLocus hj ho s⟩
  obtain ⟨b,hb⟩ := imageOnOpen hj ho s A.ι (by rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl)
  refine ⟨_, yoneda.map b, A.ι, ?_, inferInstance⟩
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨S⟩
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro f
    change res j (f ≫ b) = res s (f ≫ A.ι)
    rw [res_comp, hb, ← res_comp]
  · intro x y h
    exact (cancel_mono A.ι).mp h.2
  · intro x y h
    change res j x = res s y at h
    change S ⟶ T at y
    have hy : Set.range y ⊆ Set.range A.ι := by
      rw [Scheme.Opens.range_ι]
      exact imageRange (j := j) (s := s) ⟨x,h⟩
    let z := IsOpenImmersion.lift A.ι y hy
    have hz : z ≫ A.ι = y := IsOpenImmersion.lift_fac _ _ _
    refine ⟨z, ?_, hz⟩
    change z ≫ b = x
    apply hj
    rw [res_comp, hb, ← res_comp, hz, h]


lemma image_iff {R Y : Over B} (J : Family X d Y) (I : Family X d R) :
    InImage (pack J) (pack I) ↔ ∃ a : R ⟶ Y, inverseIdeal X a J.val = I.val := by
  constructor
  · rintro ⟨a,ha⟩
    let b : R ⟶ Y := Over.homMk a (congrArg Sigma.fst ha)
    exact ⟨b, congrArg Subtype.val (pack_inj ((res_pack J b).symm.trans ha))⟩
  · rintro ⟨a,ha⟩
    exact ⟨a.left, (res_pack J a).trans (congrArg (pack (X := X) (d := d) (Y := R))
      (Subtype.ext ha))⟩

lemma monic_pack {Y : Over B} (J : Family X d Y)
    (h : ∀ (R : Over B) [IsAffine R.left],
      Function.Injective (fun f : R ⟶ Y => inverseIdeal X f J.val)) : Monic (pack J) := by
  apply monic_all
  intro S _ a b hab
  let R := Over.mk (a ≫ Y.hom)
  let f : R ⟶ Y := Over.homMk a rfl
  let g : R ⟶ Y := Over.homMk b (congrArg Sigma.fst hab.symm)
  have e := pack_inj ((res_pack J f).symm.trans (hab.trans (res_pack J g)))
  have : IsAffine R.left := ‹IsAffine S›
  have he : f = g := h R (congrArg Subtype.val e)
  exact congrArg Over.Hom.left he

lemma open_pack {Y : Over B} (J : Family X d Y)
    (h : ∀ (T : Over B) [IsAffine T.left] (I : Family X d T),
      ∃ V : T.left.Opens, ∀ (S : Over B) [IsAffine S.left] (f : S ⟶ T),
        (∃ g : S ⟶ Y, inverseIdeal X g J.val = inverseIdeal X f I.val) ↔
          Set.range f.left ⊆ V) : OpenTest (pack J) := by
  rintro T _ ⟨p,I⟩
  have : IsAffine (Over.mk p).left := ‹IsAffine T›
  obtain ⟨V,hV⟩ := h _ I
  refine ⟨V, fun S _ a => ?_⟩
  let f : Over.mk (a ≫ p) ⟶ Over.mk p := Over.homMk a rfl
  change InImage (pack J) (res (pack I) f.left) ↔ _
  rw [res_pack, image_iff]
  have : IsAffine (Over.mk (a ≫ p)).left := ‹IsAffine S›
  exact hV _ f

variable {ι : Type u} {charts : ι → Scheme.{u}}

lemma locallySurj (j : ∀ i, Total X d (charts i))
    (hm : ∀ i, Monic (j i)) (ho : ∀ i, OpenTest (j i))
    (hc : ∀ (K : Type u) [Field K] (s : Total X d (Spec (.of K))), ∃ i, InImage (j i) s) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc (fun i => chartMap (j i))) := by
  constructor
  intro T s
  change Total X d T at s
  let A : ι → T.Opens := fun i => ⟨_,openLocus (hm i) (ho i) s⟩
  have hA : TopologicalSpace.IsOpenCover A := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := hc (T.residueField x) (res s (T.fromSpecResidueField x))
    have hx : x ∈ Set.range (T.fromSpecResidueField x) := by simp
    exact (le_iSup A i : A i ≤ _) (show x ∈ A i from imageRange hi hx)
  let C := T.openCoverOfIsOpenCover A hA
  refine GrothendieckTopology.superset_covering _ ?_ C.mem_grothendieckTopology
  rintro S f ⟨W,a,_,⟨i⟩,rfl⟩
  obtain ⟨b,hb⟩ := imageOnOpen (hm i) (ho i) s (A i).ι (by rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl)
  refine ⟨(Sigma.ι (fun i => yoneda.obj (charts i)) i).app (op S) (a ≫ b), ?_⟩
  rw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc]
  change res (j i) (a ≫ b) = res s (a ≫ (A i).ι)
  rw [res_comp, hb, ← res_comp]


/-- The first component of the universal pair makes the representing scheme
a scheme over the base. Restrict its universal bijections to that slice. -/
lemma sliceRep (h : Laws X d) (s : Total X d H)
    (bij : ∀ S : Scheme.{u}, Function.Bijective (res (U := S) s)) :
    Nonempty ((presheaf X d h).RepresentableBy (Over.mk s.1)) := by
  let Z := Over.mk s.1
  let J : Family X d Z := s.2
  let φ := fun (R : Over B) (a : R ⟶ Z) =>
    (⟨inverseIdeal X a J.val, h.stable a J⟩ : Family X d R)
  have hφ (R : Over B) : Function.Bijective (φ R) := by
    constructor
    · intro a b e
      apply Over.OverMorphism.ext
      apply (bij R.left).1
      exact (res_pack J a).trans ((congrArg (pack (X := X) (Y := R) (d := d)) e).trans
        (res_pack J b).symm)
    · intro I
      obtain ⟨a,ha⟩ := (image_iff J I).mp ((bij R.left).2 (pack I))
      exact ⟨a,Subtype.ext ha⟩
  refine ⟨⟨fun {R} => Equiv.ofBijective _ (hφ R), ?_⟩⟩
  intro R S a b
  exact Subtype.ext (h.composition b a J.val)

open Scheme.LocalRepresentability

lemma glueTotal (j : ∀ i, Total X d (charts i))
    (hf : ∀ i, IsOpenImmersion.presheaf (chartMap (j i)))
    [Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc (fun i => chartMap (j i)))] :
    ∃ s : Total X d (glueData hf).glued,
      (∀ S : Scheme.{u}, Function.Bijective (res (U := S) s)) ∧
      ∀ i, res s (toGlued hf i) = j i := by
  let e := yonedaGluedToSheaf hf
  let s : Total X d (glueData hf).glued := yonedaEquiv e.hom
  have he (S : Scheme.{u}) (a : S ⟶ (glueData hf).glued) :
      e.hom.app (op S) a = res s a := by
    have hh := yonedaGluedToSheaf_app_comp hf a (𝟙 _)
    rw [Category.comp_id] at hh
    exact hh
  refine ⟨s, fun S => ?_, fun i => ?_⟩
  · rw [← funext (he S)]
    exact ConcreteCategory.bijective_of_isIso (e.hom.app (op S))
  · rw [← he]
    exact (yonedaGluedToSheaf_app_toGlued hf).trans (yonedaEquiv.apply_symm_apply _)

/-- A finite open atlas tested on affines and covering field-valued points
represents the family functor on every scheme over the base field. -/
theorem glueAtlas : GlueAtlas.{u} := by
  rintro k _ X d ⟨ι,hι,H,J,ft,inj,opens,covers⟩ h
  let j := fun i => pack (J i)
  have hm (i : ι) : Monic (j i) := monic_pack _ (inj i)
  have ho (i : ι) : OpenTest (j i) := open_pack _ (opens i)
  have hf (i : ι) : IsOpenImmersion.presheaf (chartMap (j i)) := chartOpen (hm i) (ho i)
  have hs : Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc (fun i => chartMap (j i))) := by
    apply locallySurj j hm ho
    rintro K _ ⟨p,I⟩
    obtain ⟨i,hi⟩ := covers K p I
    exact ⟨i, (image_iff (J i) I).mpr hi⟩
  obtain ⟨s,bij,hs'⟩ := glueTotal j hf
  let C := (glueData hf).openCover
  refine ⟨Over.mk s.1, ?_, ?_, sliceRep h s bij⟩
  · change LocallyOfFiniteType s.1
    apply IsZariskiLocalAtSource.of_openCover C
    intro i
    have e : C.f i ≫ s.1 = (H i).hom := congrArg Sigma.fst (hs' i)
    rw [e]
    exact (ft i).1
  · change QuasiCompact s.1
    apply HasAffineProperty.iff_of_isAffine.mpr
    have : Finite C.I₀ := hι
    have inst (i : C.I₀) : CompactSpace (C.X i) :=
      HasAffineProperty.iff_of_isAffine.mp (ft i).2
    exact C.compactSpace

end GeoVolumeTwo.HilbGlueAtlas
