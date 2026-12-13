import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA09
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaHenselStages
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaEnvelope
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPatch
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatLift
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaStrict
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.ReesAlgebra

open IsLocalRing
universe u
noncomputable section
namespace GeoVolumeTwo.ETAA09
open Polynomial
variable {H : Type u} [CommRing H] [IsLocalRing H]

def seriesIdeal (I J : Ideal H) : Ideal (reesAlgebra I) where
  carrier := {p | ∀ n, p.val.coeff n ∈ J}
  add_mem' := by intro p q hp hq n; simpa using J.add_mem (hp n) (hq n)
  zero_mem' := by intro n; simp
  smul_mem' := by
    intro p q h n
    change (p.val * q.val).coeff n ∈ J
    rw [coeff_mul]
    exact J.sum_mem fun i _ => J.mul_mem_left _ (h i.2)

/-- Maximize the initial ideal of a finitely generated subideal in the associated
graded ring. Each coefficient correction improves the order by one. -/
lemma noethOfClosed (fg : (maximalIdeal H).FG)
    (cl : ∀ J : Ideal H, J.FG → ∀ x : H, (∀ n : ℕ, x ∈ J ⊔ maximalIdeal H ^ n) → x ∈ J) :
    IsNoetherianRing H := by
  let I := maximalIdeal H
  have : IsNoetherianRing (H ⧸ I) := inferInstanceAs (IsNoetherianRing (ResidueField H))
  have := isNoetherianRing_reesAlgebra_quotient fg
  let q := Ideal.Quotient.mk (I.map (algebraMap H (reesAlgebra I)))
  let G := fun J : Ideal H => (seriesIdeal I J).map q
  apply (isNoetherianRing_iff_ideal_fg H).mpr
  intro L
  obtain ⟨J,⟨hj,hf⟩,hm⟩ := exists_maximalFor_of_wellFoundedGT
    (fun J : Ideal H => J ≤ L ∧ J.FG) G ⟨⊥,bot_le,Submodule.fg_bot⟩
  suffices L ≤ J from le_antisymm this hj ▸ hf
  intro x hx
  apply cl J hf x
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ih
    have hzl : z ∈ L := (L.add_mem_iff_right (hj hy)).mp hx
    let K := J ⊔ Ideal.span {z}
    have hK : K ≤ L := sup_le hj (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzl))
    have ge : G K ≤ G J := hm ⟨hK,Submodule.FG.sup hf (Submodule.fg_span_singleton z)⟩
      (Ideal.map_mono (fun p hp i => (show J ≤ K from le_sup_left) (hp i)))
    let p : reesAlgebra I := ⟨monomial n z, reesAlgebra.monomial_mem.mpr hz⟩
    have hp : p ∈ seriesIdeal I K := by
      intro i
      change (monomial n z).coeff i ∈ K
      rw [coeff_monomial]
      split
      · exact (show Ideal.span {z} ≤ K from le_sup_right) (Ideal.subset_span rfl)
      · exact K.zero_mem
    obtain ⟨a,ha,ea⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
      (ge (Ideal.mem_map_of_mem q hp))
    have e := (mem_map_algebraMap_reesAlgebra_iff (p-a)).mp (Ideal.Quotient.eq.mp ea.symm) n
    change (monomial n z - a.val).coeff n ∈ _ at e
    simp only [coeff_sub,coeff_monomial, ↓reduceIte] at e
    exact Submodule.mem_sup.mpr ⟨_,J.add_mem hy (ha n),_,e,by abel⟩

/-- Faithful flatness contracts each approximation to a single Noetherian
local stage, where Krull intersection applies in the quotient. -/
lemma closedStage {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (b : S →+* H) [IsLocalHom b] (flat : b.Flat)
    (hm : (maximalIdeal S).map b = maximalIdeal H)
    (J : Ideal S) (x : S) (h : ∀ n : ℕ, b x ∈ J.map b ⊔ maximalIdeal H ^ n) :
    b x ∈ J.map b := by
  algebraize [b]
  have : IsLocalHom (algebraMap S H) := inferInstanceAs (IsLocalHom b)
  have : Module.FaithfullyFlat S H := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have mem (n : ℕ) : x ∈ J ⊔ maximalIdeal S ^ n := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := H) (J ⊔ maximalIdeal S ^ n)]
    change b x ∈ Ideal.map b _
    rw [Ideal.map_sup,Ideal.map_pow,hm]
    exact h n
  apply Ideal.mem_map_of_mem
  by_cases hj : J = ⊤
  · simp [hj]
  have : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hj
  have : IsLocalRing (S ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let q := Ideal.Quotient.mk J
  have neq : (maximalIdeal S).map q ≠ ⊤ := by
    have : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
    exact (map_maximalIdeal_lt_top q).ne
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q x = 0
  change q x ∈ (⊥ : Ideal (S ⧸ J))
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing _ neq]
  apply Ideal.mem_iInf.mpr
  intro n
  obtain ⟨a,ha,c,hc,ea⟩ := Submodule.mem_sup.mp (mem n)
  rw [← ea,map_add,show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add,
    ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hc

lemma noethOfStages (stages : ∀ {n : ℕ} (v : Fin n → H),
    ∃ (S : Type u) (_ : CommRing S) (_ : IsLocalRing S) (_ : IsNoetherianRing S)
      (b : S →+* H), IsLocalHom b ∧ b.Flat ∧ (maximalIdeal S).map b = maximalIdeal H ∧
      ∀ i, v i ∈ Set.range b) : IsNoetherianRing H := by
  apply noethOfClosed
  · obtain ⟨S,_,_,_,b,_,_,hm,_⟩ := stages (fun _ : Fin 0 => 0)
    rw [← hm]
    exact Ideal.FG.map (maximalIdeal S).fg_of_isNoetherianRing b
  intro J hJ x hx
  obtain ⟨n,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
  obtain ⟨S,_,_,_,b,_,hb,hm,hs⟩ := stages (Fin.cons x v)
  choose w hw using hs
  let K : Ideal S := Ideal.span (Set.range fun j : Fin n => w j.succ)
  have eq : K.map b = J := by
    unfold K
    rw [Ideal.map_span,← Set.range_comp]
    have he : b ∘ (fun j : Fin n => w j.succ) = v := by
      funext i
      simpa using hw i.succ
    rw [he]
    exact hv
  have ex : b (w 0) = x := by simpa using hw 0
  rw [← eq,← ex] at hx ⊢
  exact closedStage b hb hm K _ hx

open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
section
open EtaStrict
variable {X : Scheme.{u}} {K : Type u} [Field K] {s : Spec (.of K) ⟶ X} {x : X}
  (P : Presentation s x)

lemma strictMax : (maximalIdeal (X.presheaf.stalk x)).map P.f = maximalIdeal P.ring := by
  refine le_antisymm (map_maximalIdeal_le _) ?_
  intro z hz
  obtain ⟨S,_,a,b,_,_,_,he,hu,e,_,hv⟩ := P.factor (fun _ : Fin 1 => z)
  obtain ⟨y,rfl⟩ := hv 0
  algebraize [a]
  have : IsLocalHom (algebraMap (X.presheaf.stalk x) S) := inferInstanceAs (IsLocalHom a)
  rw [← e,← Ideal.map_map]
  apply Ideal.mem_map_of_mem
  change y ∈ (maximalIdeal _).map (algebraMap (X.presheaf.stalk x) S)
  rw [Algebra.FormallyUnramified.map_maximalIdeal]
  exact fun h => hz (h.map b)

lemma strictNoeth [IsNoetherianRing (X.presheaf.stalk x)] : IsNoetherianRing P.ring := by
  apply noethOfStages
  intro n v
  obtain ⟨S,_,a,b,ha,hb,_,he,hu,e,_,hv⟩ := P.factor v
  let D := X.presheaf.stalk x
  algebraize [a,b]
  let := P.f.toAlgebra
  have := P.faithfullyFlat
  have : IsLocalHom (algebraMap D S) := ha
  have : IsScalarTower D S P.ring := IsScalarTower.of_algebraMap_eq fun z =>
    DFunLike.congr_fun e.symm z
  refine ⟨S,inferInstance,inferInstance,Algebra.EssFiniteType.isNoetherianRing D S,b,hb,?_,?_,hv⟩
  · exact Algebra.FormallyUnramified.flat_of_restrictScalars D S P.ring
  · rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := D),Ideal.map_map]
    change (maximalIdeal D).map (b.comp a) = _
    rw [e,strictMax]

/-- Take the strict henselization at the geometric point specified by the
map to A. This keeps a Noetherian base for the flat lifting theorem. -/
lemma strictFactor (R A : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (f : R →+* A) [IsLocalHom f] :
    ∃ (B : CommRingCat.{u}) (_ : HenselianLocalRing B) (_ : IsNoetherianRing B)
      (_ : IsSepClosed (ResidueField B)) (a : R →+* B) (b : B →+* A),
      IsLocalHom a ∧ IsLocalHom b ∧ b.comp a = f := by
  let X := Spec (.of R)
  let x : X := closedPoint R
  let e : R ≃+* X.presheaf.stalk x := (stalkClosedPointIso (.of R)).symm.commRingCatIsoToRingEquiv
  have : IsNoetherianRing (X.presheaf.stalk x) := isNoetherianRing_of_ringEquiv R e
  have : IsLocalHom e.toRingHom := ⟨fun z h => by simpa using h.map e.symm⟩
  have : IsLocalHom e.symm.toRingHom := ⟨fun z h => by simpa using h.map e⟩
  let d := f.comp e.symm.toRingHom
  let s := sp (ResidueField.map d) ≫ X.fromSpecResidueField x
  obtain ⟨P⟩ := presentation_exists (K := ResidueField A) (s := s) x (by
    exact X.fromSpecResidueField_apply x ((sp (ResidueField.map d)) (closedPoint (ResidueField A))))
  have := P.henselian
  have eq : P.e.comp (ResidueField.map P.f) = ResidueField.map d :=
    sp_injective ((cancel_mono (X.fromSpecResidueField x)).mp P.point_eq)
  obtain ⟨g,⟨hg,he⟩,_⟩ := P.universal A d P.e eq
  refine ⟨P.ring,P.henselian,strictNoeth P,P.sepClosed,P.f.comp e.toRingHom,g,
    inferInstance,((local_hom_TFAE g).out 4 1).mp ?_,?_⟩
  · intro z hz
    change g z ∈ maximalIdeal A
    rw [← residue_eq_zero_iff, ← RingHom.comp_apply, he, RingHom.comp_apply,
      (residue_eq_zero_iff _).mpr hz, map_zero]
  · rw [← RingHom.comp_assoc,hg]
    ext z
    simp [d]
end

open EtaHenselStages EtaFlatLift EtaTorsor Etale
variable {X Y Z W : Scheme.{u}} {M : Type u} [Group M]

/-- Transport an equivariant lift around a commutative square. -/
lemma liftSquare {i : X ⟶ Y} {j : Z ⟶ W} {q : Y ⟶ W} {r : X ⟶ Z}
    (w : i ≫ q = r ≫ j)
    {T : X.Etale} {a : M → (T ⟶ T)} {V : Z.Etale} {b : M → (V ⟶ V)}
    (d : (change r).obj V ≅ T) (hd : ∀ m, (change r).map (b m) ≫ d.hom = d.hom ≫ a m)
    (h : Lifts j V b) : Lifts i T a := by
  obtain ⟨U,s,hs,e,he⟩ := h
  let c : change q ⋙ change i ≅ change j ⋙ change r :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) i q).symm ≪≫
      MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) r j _ w
  refine ⟨_,_,pullScheme q (EtaImages.pushCover q) U s hs,
    c.app U ≪≫ (change r).mapIso e ≪≫ d,fun m => ?_⟩
  have nat : (change i).map ((change q).map (s m)) ≫ c.hom.app U =
      c.hom.app U ≫ (change r).map ((change j).map (s m)) := c.hom.naturality _
  change _ ≫ c.hom.app U ≫ (change r).map e.hom ≫ d.hom =
    (c.hom.app U ≫ (change r).map e.hom ≫ d.hom) ≫ _
  rw [← Category.assoc,nat,Category.assoc,← Category.assoc ((change r).map _),
    ← Functor.map_comp,he,Functor.map_comp,Category.assoc,hd,Category.assoc,Category.assoc]

lemma specialFinite {A : Type u} [CommRing A] [IsLocalRing A]
    (g : Z ⟶ (line A).left) [IsFinite g] :
    ∃ p : special (D := A) g ⟶ (line (ResidueField A)).left, IsFinite p := by
  obtain ⟨l,hl⟩ := lineSquare (closed A)
  let i := pullback.fst (g ≫ (line A).hom) (closed A)
  let u := pullback.snd (g ≫ (line A).hom) (closed A)
  let p := hl.lift (i ≫ g) u (by rw [Category.assoc]; exact pullback.condition)
  have hp : IsPullback i p g l := by
    refine IsPullback.of_bot ?_ (show i ≫ g = p ≫ l from (hl.lift_fst ..).symm) hl
    rw [show p ≫ (line (ResidueField A)).hom = u from hl.lift_snd ..]
    exact IsPullback.of_hasPullback _ _
  exact ⟨p,MorphismProperty.of_isPullback (P := @IsFinite) hp inferInstance⟩

/-- Extend to the special fibre of the finite flat envelope and restrict
the resulting lift to the original scheme. -/
lemma overNoeth (R : Type u) [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
    [IsSepClosed (ResidueField R)] (g : Y ⟶ (line R).left) [IsFinite g]
    [Finite M] (T : (special (D := R) g).Etale) (a : M → (T ⟶ T)) (ht : SchemeTorsor T a) :
    Lifts (closedMap R (Over.mk g)) T a := by
  obtain ⟨Z,i,hi,hf,hflat,hfp⟩ := EtaEnvelope.envelope R (Over.mk g) (inferInstanceAs (IsFinite g))
  let u := g ≫ (line R).hom
  let v := Z.hom ≫ (line R).hom
  let j := pullback.fst v (closed R)
  let k := pullback.fst u (closed R)
  have e : i.left ≫ v = u := by unfold v u; rw [← Category.assoc, Over.w]; rfl
  let r := pullback.lift (k ≫ i.left) (pullback.snd u (closed R))
    (show _ = _ ≫ closed R by rw [Category.assoc,e]; exact pullback.condition)
  have h : IsPullback k r i.left j := by
    refine IsPullback.of_bot ?_ (show k ≫ i.left = r ≫ j from (pullback.lift_fst ..).symm) (IsPullback.of_hasPullback v (closed R))
    rw [e,show r ≫ pullback.snd v (closed R) = pullback.snd u (closed R) from pullback.lift_snd ..]
    exact IsPullback.of_hasPullback _ _
  have : IsClosedImmersion r := MorphismProperty.of_isPullback (P := @IsClosedImmersion) h hi
  obtain ⟨p,hp⟩ := specialFinite (A := R) Z.hom
  obtain ⟨V,b,hb,d,hd⟩ := EtaPatch.extend (ResidueField R) p r M T a ht
  exact liftSquare h.w d hd (EtaFlatLift.liftTorsor R Z hf hflat hfp M V b hb)

def asCover (T : X.Etale) (a : M → (T ⟶ T)) (ht : SchemeTorsor T a) : Cover X M where
  X := T.left
  p := T.hom
  finite := ht.1
  etale := T.prop
  act m := (a m).left
  «over» m := MorphismProperty.Over.w (a m)
  one := congrArg (fun f : T ⟶ T => f.left) ht.2.2.1.1
  mul m n := congrArg (fun f : T ⟶ T => f.left) (ht.2.2.1.2 m n)

lemma coverTorsor (T : X.Etale) (a : M → (T ⟶ T)) (ht : SchemeTorsor T a) :
    (asCover T a ht).Torsor := by
  refine ⟨ht.2.1,?_⟩
  intro K _ x y e
  obtain ⟨U,m,hu,hm⟩ := EtaPatch.translateOver ht x y e (closedPoint K)
  have : Surjective U.ι := ⟨fun z => ⟨⟨z,Subsingleton.elim (closedPoint K) z ▸ hu⟩,rfl⟩⟩
  have : Epi U.ι := Flat.epi_of_flat_of_surjective _
  have h : x ≫ (a m).left = y := (cancel_epi U.ι).mp hm
  exact ⟨m,h,fun n hn => EtaPatch.uniqueTranslateOver ht x (closedPoint K) (hn.trans h.symm)⟩

omit [Group M] in
/-- Simple transitivity on field points partitions the fibre product into
the graphs of the translations. Test disjointness on their intersections. -/
lemma partition {P : Scheme.{u}} {p : X ⟶ Y} {a : M → (X ⟶ X)}
    {l r : P ⟶ X} (hp : IsPullback l r p p)
    (j : M → (X ⟶ P)) (hl : ∀ m, j m ≫ l = 𝟙 X) (hr : ∀ m, j m ≫ r = a m)
    (ht : ∀ (K : Type u) [Field K] (x y : Spec (.of K) ⟶ X),
      x ≫ p = y ≫ p → ∃! m, x ≫ a m = y) :
    (∀ z : P, ∃ m x, j m x = z) ∧ ∀ m n x y, j m x = j n y → m = n := by
  constructor
  · intro z
    let u := P.fromSpecResidueField z
    obtain ⟨m,hm,_⟩ := ht (P.residueField z) (u ≫ l) (u ≫ r)
      (by rw [Category.assoc,Category.assoc,hp.w])
    have he : (u ≫ l) ≫ j m = u := by
      apply hp.hom_ext
      · rw [Category.assoc,hl,Category.comp_id]
      · rw [Category.assoc,hr,hm]
    let t := closedPoint (P.residueField z)
    exact ⟨m,(u ≫ l) t,(congr($(he) t)).trans (P.fromSpecResidueField_apply z t)⟩
  · intro m n x y h
    obtain ⟨z,_,_⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback (j m) (j n)) x y h
    let B := pullback (j m) (j n)
    let v := B.fromSpecResidueField z
    let t := v ≫ pullback.fst (j m) (j n)
    let s := v ≫ pullback.snd (j m) (j n)
    have e : t ≫ j m = s ≫ j n := by
      unfold t s
      rw [Category.assoc,Category.assoc,pullback.condition]
    have eq : t = s := by
      have w := congrArg (· ≫ l) e
      simpa only [Category.assoc,hl,Category.comp_id] using w
    have w := ht (B.residueField z) t (t ≫ j m ≫ r)
      (by rw [Category.assoc t,Category.assoc (j m),← hp.w,← Category.assoc (j m),hl,Category.id_comp])
    apply w.unique
    · rw [hr]
    · rw [← Category.assoc,e,← eq,Category.assoc t,hr]

abbrev obj (F : Cover X M) : X.Etale := MorphismProperty.Over.mk ⊤ F.p F.etale

def action (F : Cover X M) (m : M) : obj F ⟶ obj F :=
  MorphismProperty.Over.homMk (F.act m) (F.over m)

lemma schemeTorsor [Finite M] (F : Cover X M) (ht : F.Torsor) :
    SchemeTorsor (obj F) (action F) := by
  obtain ⟨D⟩ := EtaPatch.sheetsExist X M
  refine ⟨F.finite,ht.1,⟨MorphismProperty.Over.Hom.ext F.one,
    fun m n => MorphismProperty.Over.Hom.ext (F.mul m n)⟩,D,?_⟩
  apply Decoding.shear_of_partition
  exact partition (etale_prod_pb (obj F) (obj F)) _
    (fun m => congrArg (fun f : obj F ⟶ obj F => f.left) (prod.lift_fst (𝟙 _) (action F m)))
    (fun m => congrArg (fun f : obj F ⟶ obj F => f.left) (prod.lift_snd (𝟙 _) (action F m))) ht.2

lemma descIso {T : X.Etale} {a : M → (T ⟶ T)} {ht : SchemeTorsor T a}
    {F : Cover Y M} {r : X ⟶ Y} (h : (asCover T a ht).Descends F r) :
    ∃ d : (change r).obj (obj F) ≅ T, ∀ m, (change r).map (action F m) ≫ d.hom = d.hom ≫ a m := by
  obtain ⟨t,hp,he⟩ := h.2
  let d : T ≅ (change r).obj (obj F) :=
    MorphismProperty.Over.isoMk hp.isoPullback hp.isoPullback_hom_snd
  refine ⟨d.symm,fun m => ?_⟩
  change _ ≫ d.inv = d.inv ≫ _
  rw [Iso.comp_inv_eq,Category.assoc,eq_comm,Iso.inv_comp_eq,eq_comm]
  apply MorphismProperty.Over.Hom.ext
  change hp.isoPullback.hom ≫ ((change r).map (action F m)).left = (a m).left ≫ hp.isoPullback.hom
  apply pullback.hom_ext (f := F.p) (g := r)
  · rw [Category.assoc,Category.assoc,hp.isoPullback_hom_fst]
    have w : ((change r).map (action F m)).left ≫ pullback.fst F.p r =
        pullback.fst F.p r ≫ F.act m := by
          change _ ≫ pullback.fst (obj F).hom r = pullback.fst (obj F).hom r ≫ (action F m).left
          simp [change]
    rw [w,← Category.assoc,hp.isoPullback_hom_fst]
    exact (he m).symm
  · rw [Category.assoc,Category.assoc,hp.isoPullback_hom_snd]
    rw [show ((change r).map (action F m)).left ≫ pullback.snd F.p r =
      pullback.snd F.p r from MorphismProperty.Over.w _,hp.isoPullback_hom_snd]
    exact (MorphismProperty.Over.w (a m)).symm

/-- Base change the descended model along the strict local factorization,
then compare the two restrictions using the monomorphism of the closed fibre. -/
lemma refineLift {A R B : Type u} [CommRing A] [IsLocalRing A]
    [CommRing R] [IsLocalRing R] [CommRing B] [HenselianLocalRing B]
    [IsNoetherianRing B] [IsSepClosed (ResidueField B)]
    {f : Y ⟶ (line A).left} {g : Z ⟶ (line R).left} [IsFinite g]
    {l : (line A).left ⟶ (line R).left} {q : Y ⟶ Z}
    {r : special (D := A) f ⟶ special (D := R) g}
    {c : R →+* A} [IsLocalHom c] (a : R →+* B) (b : B →+* A)
    [IsLocalHom a] [IsLocalHom b] (ec : b.comp a = c)
    (hl : IsPullback l (line A).hom (line R).hom (sp c)) (hq : IsPullback q f g l)
    (er : r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q)
    [Finite M] {T : (special (D := A) f).Etale} {t : M → (T ⟶ T)}
    (V : (special (D := R) g).Etale) (s : M → (V ⟶ V)) (hv : SchemeTorsor V s)
    (d : (change r).obj V ≅ T) (hd : ∀ m, (change r).map (s m) ≫ d.hom = d.hom ≫ t m) :
    Lifts (closedMap A (Over.mk f)) T t := by
  obtain ⟨m,hm⟩ := lineSquare (sp a)
  obtain ⟨l',q',hl',hq',eq⟩ := refineSquare ((EtaStrict.sp_comp a b).symm.trans
    (congrArg sp ec)) hl hm hq
  let g' := pullback.snd g m
  let v := g ≫ (line R).hom
  let w := g' ≫ (line B).hom
  let u := f ≫ (line A).hom
  have hw : IsPullback (pullback.fst g m) w v (sp a) :=
    (IsPullback.of_hasPullback g m).paste_vert hm
  obtain ⟨p,ep,_⟩ := closedSquare a hw
  obtain ⟨k,ek,_⟩ := closedSquare b (hq'.paste_vert hl')
  have ekp : k ≫ p = r := by
    have : IsClosedImmersion (closed R) :=
      IsClosedImmersion.spec_of_surjective _ (residue_surjective (R := R))
    apply (cancel_mono (pullback.fst v (closed R))).mp
    rw [Category.assoc,ep,← Category.assoc,ek,Category.assoc,eq,er]
  let e : change p ⋙ change k ≅ change r :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) k p r ekp.symm).symm
  have h := overNoeth B g' _ _ (pullScheme p (EtaImages.pushCover p) V s hv)
  refine liftSquare ek.symm (e.app V ≪≫ d) ?_ h
  intro n
  have nat : (change k).map ((change p).map (s n)) ≫ e.hom.app V =
      e.hom.app V ≫ (change r).map (s n) := e.hom.naturality _
  change _ ≫ e.hom.app V ≫ d.hom = (e.hom.app V ≫ d.hom) ≫ _
  rw [← Category.assoc,nat,Category.assoc,hd,Category.assoc]

theorem liftTorsor : Specs.GeoVolumeTwo.ETAA09.liftTorsor.{u} := by
  intro A _ _ _ Y hf hfp M _ _ T t ht
  obtain ⟨D⟩ := stages A
  obtain ⟨i,Z,g,l,q,r,F,hg,_,hl,hq,er,_,desc⟩ :=
    descent A D Y.hom M (asCover T t ht)
  obtain ⟨B,_,_,_,a,b,_,_,ec⟩ := strictFactor (D.obj i).B A (D.obj i).leg
  obtain ⟨d,hd⟩ := descIso desc
  exact refineLift a b ec hl hq er (obj F) (action F)
    (schemeTorsor F (desc.1 (coverTorsor T t ht))) d hd

end GeoVolumeTwo.ETAA09
