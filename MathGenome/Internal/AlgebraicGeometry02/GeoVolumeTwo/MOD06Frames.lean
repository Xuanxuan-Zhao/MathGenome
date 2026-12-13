import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06Frames
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06Units
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZariskiTorsors
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite
open GeoVolumeTwo Zariski LiftGeometry ZariskiTorsors
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open private pullSection_frame pullSection_smul pullSection_restrict from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

universe u
noncomputable section
namespace GeoVolumeTwo.MOD06Frames
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {X Y : Scheme.{u}}

abbrev pre (f : X.toTopCat ⟶ Y.toTopCat) := TopologicalSpace.Opens.map f

def push (f : X.toTopCat ⟶ Y.toTopCat) {F : Ab X} {G : Ab Y}
    (a : ∀ U : Y.Opens, Sec G U →+ Sec F ((pre f).obj U))
    (ha : ∀ U, Function.Bijective (a U))
    (hn : ∀ {U V : Y.Opens} (j : V ⟶ U) t,
      F.obj.map ((pre f).map j).op (a U t) = a V (G.obj.map j.op t))
    (P : Torsor F)
    (hl : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ Nonempty (P.S ((pre f).obj U))) :
    Torsor G where
  sheaf := (TopCat.Sheaf.pushforward (Type u) f).obj P.sheaf
  act U b s := P.act _ (a U b) s
  zero_act U s := by rw [map_zero]; exact P.zero_act _ _
  add_act U b c s := by rw [map_add]; exact P.add_act _ _ _ _
  regular U s := (P.regular _ s).comp (ha U)
  res_act {U V} j b s := by
    exact (P.res_act ((pre f).map j) (a U b) s).trans
      (congrArg (fun t => P.act _ t (P.res ((pre f).map j) s)) (hn j b))
  inhabited_locally := hl

variable (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
lemma up_pre (U : Y.Opens) : up i h (i ⁻¹ᵁ U) = U := by
  ext y
  change thickeningHomeomorph i h ((thickeningHomeomorph i h).symm y) ∈ U ↔ _
  simp

variable {F : Ab Y}
def down (P : Torsor F) : Torsor ((transport i h).obj F) :=
  push (X := Y) (Y := X) (back i h) (fun _ => AddMonoidHom.id _)
    (fun _ => Function.bijective_id) (by intros; rfl) P (by
      intro x
      obtain ⟨U,hx,s⟩ := P.inhabited_locally (i x)
      refine ⟨i ⁻¹ᵁ U,hx,?_⟩
      change Nonempty (P.S (up i h (i ⁻¹ᵁ U)))
      rwa [up_pre])

abbrev toOpen (U : Y.Opens) : up i h (i ⁻¹ᵁ U) ⟶ U := homOfLE (up_pre i h U).le
abbrev toPre (U : X.Opens) : i ⁻¹ᵁ up i h U ⟶ U := homOfLE (MOD06Units.pre_up i h U).le

def lift (P : Torsor ((transport i h).obj F)) : Torsor F :=
  push (X := X) (Y := Y) i.base (fun U => (F.obj.map (toOpen i h U).op).hom)
    (by
      intro U
      have he : IsIso (toOpen i h U) := (eqToIso (up_pre i h U)).isIso_hom
      exact ConcreteCategory.bijective_of_isIso (F.obj.map (toOpen i h U).op))
    (by
      intro U V j t
      change F.obj.map ((pre (back i h)).map ((pre i.base).map j)).op
        (F.obj.map (toOpen i h U).op t) = F.obj.map (toOpen i h V).op (F.obj.map j.op t)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl) P (by
      intro y
      obtain ⟨U,hy,s⟩ := P.inhabited_locally ((thickeningHomeomorph i h).symm y)
      refine ⟨up i h U,hy,?_⟩
      change Nonempty (P.S (i ⁻¹ᵁ up i h U))
      rwa [ MOD06Units.pre_up])

theorem down_lift (P : Torsor ((transport i h).obj F)) :
    Isomorphic P (down i h (lift i h P)) := by
  apply (change_id_iff _ _).mp
  refine ⟨fun U s => P.res (toPre i h U) s, ?_, ?_⟩
  · intro U V j s
    change P.res (toPre i h V) (P.res j s) =
      P.res ((pre i.base).map ((pre (back i h)).map j)) (P.res (toPre i h U) s)
    unfold Torsor.res
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp]
    rfl
  · intro U a s
    exact P.res_act (toPre i h U) a s

theorem down_iso {P Q : Torsor F} (e : Isomorphic P Q) :
    Isomorphic (down i h P) (down i h Q) := by
  obtain ⟨e,n,a⟩ := e
  exact ⟨fun U => e (up i h U), fun j => n ((pre (back i h)).map j),
    fun U => a (up i h U)⟩

theorem realize (A : UnitSheaf Y) (R : Torsor ((transport i h).obj A.group)) :
    ∃ K : LineBundle Y, Isomorphic R (down i h (frameTorsor A K)) :=
  ⟨Associated.line (lift i h R), iso_trans (down_lift i h R)
    (down_iso i h ((change_id_iff _ _).mp (Associated.change_frame (lift i h R))))⟩

open SchemeFoundations.LineBundles (pullbackLineBundle restrictSection restrictSection_comp)
open private pullSection_restrict_smul from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

def pulled (K : LineBundle Y) (U : X.Opens) (s : Frame K.val (up i h U)) :
    Frame ((modulePullback i).obj K.val) U :=
  ⟨_,frame_res (homOfLE (leUp i h U)) (pullSection_frame i (M := K.val) s.val s.property)⟩

lemma pulled_res (K : LineBundle Y) {U V : X.Opens} (j : V ⟶ U)
    (s : Frame K.val (up i h U)) :
    (pulled i h K V ⟨_,frame_res ((pre (back i h)).map j) s.property⟩).val =
      restrictSection j (pulled i h K U s).val := by
  let k : up i h V ⟶ up i h U := (pre (back i h)).map j
  let M := (modulePullback i).obj K.val
  have e : pullSection i (M := K.val) (V := up i h V) (restrictSection k s.val) =
      restrictSection ((pre i.base).map k) (pullSection i (M := K.val) s.val) :=
    pullSection_restrict i (M := K.val) k.le s.val
  change restrictSection (M := M) (homOfLE (leUp i h V))
    (pullSection i (M := K.val) (V := up i h V) (restrictSection k s.val)) =
    restrictSection j (restrictSection (M := M) (homOfLE (leUp i h U))
      (pullSection i (M := K.val) s.val))
  rw [e, restrictSection_comp, restrictSection_comp]
  rfl

theorem change_pull (A : UnitSheaf Y) (B : UnitSheaf X) {inc red}
    (seq : UnitSequence i h A B inc red) (K : LineBundle Y) :
    Change red (down i h (frameTorsor A K)) (frameTorsor B (pullbackLineBundle i K)) := by
  refine ⟨pulled i h K, ?_, ?_⟩
  · intro U V j s
    exact Subtype.ext (pulled_res i h K j s)
  · intro U a s
    apply Subtype.ext
    let t : Frame K.val (up i h U) := s
    let r := (A.units (up i h U) a).toMul.val
    change restrictSection (M := (modulePullback i).obj K.val) (homOfLE (leUp i h U))
      (pullSection i (M := K.val) (V := up i h U) (r • t.val)) =
      (B.units U (red.hom.app (op U) a)).toMul.val • (pulled i h K U t).val
    rw [seq.2.2]
    exact pullSection_restrict_smul i (M := K.val) (leUp i h U) r t.val

theorem result : Specs.GeoVolumeTwo.MOD06Frames.statement.{u} := by
  intro X Y i _ h A B inc red seq L P hp
  have ep : Isomorphic P (frameTorsor B L) := by
    obtain ⟨e,n,a⟩ := hp
    exact ⟨e, fun j t => Subtype.ext (n j t), fun U b t => Subtype.ext (a U b t)⟩
  obtain ⟨c,_,iso,ch,_⟩ := classification X
  have eqP := (iso _ _ _).mpr ep
  constructor
  · rintro ⟨R,hr⟩
    obtain ⟨K,hK⟩ := realize i h A R
    refine ⟨⟨K,?_⟩⟩
    apply Classical.choice
    apply line_iso_of_frames (D := B) (L := pullbackLineBundle i K) (K := L)
    apply (iso _ _ _).mp
    rw [← (ch _ _ red _ _).mpr (change_pull i h A B seq K),
      ← (iso _ _ _).mpr hK, (ch _ _ red _ _).mpr hr, eqP]
  · rintro ⟨⟨K,m⟩⟩
    refine ⟨down i h (frameTorsor A K), (ch _ _ red _ _).mp ?_⟩
    rw [(ch _ _ red _ _).mpr (change_pull i h A B seq K), eqP]
    exact (iso _ _ _).mpr ((change_id_iff _ _).mp
      (change_line B (L := pullbackLineBundle i K) (K := L) m))

end GeoVolumeTwo.MOD06Frames
