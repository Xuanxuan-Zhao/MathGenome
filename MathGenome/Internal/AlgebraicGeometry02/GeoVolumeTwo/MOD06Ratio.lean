import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06Frames
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06Ratio
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite
open GeoVolumeTwo Zariski LiftGeometry ZariskiTorsors MOD06Frames
open SchemeFoundations.LineBundles (pullbackLineBundle restrictSection)
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open private pullSection_map from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private system_exact from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZariskiTorsors
universe u
noncomputable section
namespace GeoVolumeTwo.MOD06Ratio
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {X Y : Scheme.{u}} {F G K : Ab X}

def pair (D E : LocalFamily X) : LocalFamily X where
  S U := D.S U × E.S U
  res j s := (D.res j s.1, E.res j s.2)
  cover x := by
    obtain ⟨U,hx,⟨s⟩⟩ := D.cover x
    obtain ⟨V,hy,⟨t⟩⟩ := E.cover x
    exact ⟨U ⊓ V, ⟨hx,hy⟩, ⟨D.res (homOfLE inf_le_left) s, E.res (homOfLE inf_le_right) t⟩⟩

structure Chart (D : LocalFamily X) (P : Torsor F) where
  val : ∀ U, D.S U → P.S U
  nat : ∀ {U V} (j : V ⟶ U) s, val V (D.res j s) = P.res j (val U s)

structure Linear (f : F ⟶ G) (P : Torsor F) (R : Torsor G) where
  val : ∀ U, P.S U → R.S U
  nat : ∀ {U V} (j : V ⟶ U) s, val V (P.res j s) = R.res j (val U s)
  act : ∀ U a s, val U (P.act U a s) = R.act U (app f U a) (val U s)

structure Bilin (f : F ⟶ K) (g : G ⟶ K) (P : Torsor F) (T : Torsor G) (R : Torsor K) where
  val : ∀ U, P.S U → T.S U → R.S U
  nat : ∀ {U V} (j : V ⟶ U) s t, val V (P.res j s) (T.res j t) = R.res j (val U s t)
  act : ∀ U a b s t, val U (P.act U a s) (T.act U b t) =
    R.act U (app f U a + app g U b) (val U s t)

variable {D : LocalFamily X} {P : Torsor F} {T : Torsor G} {R : Torsor K}

lemma local_ext (D : LocalFamily X) {U : X.Opens} {s t : P.S U}
    (h : ∀ {V} (j : V ⟶ U), D.S V → P.res j s = P.res j t) : s = t := by
  have sh := (isSheaf_iff_isSheaf_of_type _ _).mp P.sheaf.property
  apply (sh.isSeparated _ ((Associated.J X).pullback_stable (homOfLE (le_top : U ≤ ⊤)) D.covers)).ext
  intro V j hj
  exact h j (Classical.choice hj)

lemma glue (D : LocalFamily X) {U : X.Opens}
    (b : ∀ {V}, (V ⟶ U) → D.S V → P.S V)
    (hn : ∀ {V W} (j : V ⟶ U) (k : W ⟶ V) s, b (k ≫ j) (D.res k s) = P.res k (b j s))
    (hc : ∀ {V} (j : V ⟶ U) s t, b j s = b j t) :
    ∃ x : P.S U, ∀ {V} (j : V ⟶ U) s, P.res j x = b j s := by
  let i := homOfLE (le_top : U ≤ ⊤)
  let z : Presieve.FamilyOfElements P.sheaf.obj (D.sieve.pullback i).arrows :=
    fun {V} j hj => b j (Classical.choice hj)
  have hz : z.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible (S := D.sieve.pullback i) z).mpr
    intro V W j k hj
    exact (hc _ _ (D.res k (Classical.choice hj))).trans (hn j k _)
  obtain ⟨x,hx,-⟩ := (isSheaf_iff_isSheaf_of_type _ _).mp P.sheaf.property _
    ((Associated.J X).pullback_stable i D.covers) z hz
  exact ⟨x,fun j s => (hx j ⟨s⟩).trans (hc j _ _)⟩

def delta (P : Torsor F) {U} (s t : P.S U) := Classical.choose ((P.regular U t).2 s)
lemma ds (P : Torsor F) {U} (s t : P.S U) : P.act U (delta P s t) t = s :=
  Classical.choose_spec ((P.regular U t).2 s)
lemma dr (P : Torsor F) {U V} (j : V ⟶ U) (s t : P.S U) :
    delta P (P.res j s) (P.res j t) = restrict F j (delta P s t) := by
  apply (P.regular V (P.res j t)).1
  exact (ds P _ _).trans ((congrArg (P.res j) (ds P s t)).symm.trans (P.res_act j _ _))

lemma rc (P : Torsor F) {U V W} (j : V ⟶ U) (k : W ⟶ V) (s : P.S U) :
    P.res k (P.res j s) = P.res (k ≫ j) s := by
  unfold Torsor.res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl
lemma ri (P : Torsor F) {U} (s : P.S U) : P.res (𝟙 U) s = s := by
  unfold Torsor.res
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl
lemma ra (P : Torsor F) {U V} (j : V ⟶ U) a s :
    P.res j (P.act U a s) = P.act V (restrict F j a) (P.res j s) := P.res_act j a s

lemma da (P : Torsor F) {U} (a : Sec F U) (s t : P.S U) :
    delta P (P.act U a s) t = a + delta P s t := by
  apply (P.regular U t).1
  dsimp only
  rw [ds, P.add_act, ds]

lemma dc (P : Torsor F) {U} (s t r : P.S U) :
    delta P s r = delta P s t + delta P t r := by
  apply (P.regular U r).1
  dsimp only
  rw [ds, P.add_act, ds, ds]

/-- On an open with a chosen chart, translate the prescribed output by the
images of the two input differences. Compatibility makes the result independent
of the chart, so the sheaf condition gives a map on every open. -/
lemma interpolate (f : F ⟶ K) (g : G ⟶ K) (p : Chart D P) (q : Chart D T) (r : Chart D R)
    (hc : ∀ U s t a b, p.val U t = P.act U a (p.val U s) →
      q.val U t = T.act U b (q.val U s) →
      r.val U t = R.act U (app f U a + app g U b) (r.val U s)) :
    ∃ e : Bilin f g P T R, ∀ U s, e.val U (p.val U s) (q.val U s) = r.val U s := by
  let w := fun U (x : P.S U) (y : T.S U) (s : D.S U) =>
    R.act U (app f U (delta P x (p.val U s)) + app g U (delta T y (q.val U s))) (r.val U s)
  have ex (U) (x : P.S U) (y : T.S U) :
      ∃ z : R.S U, ∀ {V} (j : V ⟶ U) s, R.res j z = w V (P.res j x) (T.res j y) s := by
    apply glue D
    · intro V W j k s
      unfold w
      rw [p.nat,q.nat,r.nat,← rc,← rc,dr,dr,ra,map_add,app_res,app_res]
    · intro V j s t
      unfold w
      rw [hc V s t _ _ (ds P _ _).symm (ds T _ _).symm, ← R.add_act,
        dc P _ (p.val V t) (p.val V s),dc T _ (q.val V t) (q.val V s),
        map_add,map_add,add_add_add_comm]
  choose e he using ex
  refine ⟨⟨e,?_,?_⟩,?_⟩
  · intro U V j x y
    apply local_ext D
    intro W k s
    rw [he _ _ _ k s,rc R,he _ _ _ _ s,rc,rc]
  · intro U a b x y
    apply local_ext D
    intro W k s
    rw [he _ _ _ k s, ra R, he _ _ _ k s,ra,ra]
    unfold w
    rw [da,da,map_add,map_add,map_add,app_res,app_res,add_add_add_comm,R.add_act]
  · intro U s
    have hh := he U (p.val U s) (q.val U s) (𝟙 U) s
    unfold w at hh
    rw [ri,ri,ri] at hh
    exact hh.trans (hc U s s _ _ (ds P _ _).symm (ds T _ _).symm).symm

lemma factor (f : F ⟶ G) (p : Chart D P) (q : Chart D T)
    (hc : ∀ U s t a, p.val U t = P.act U a (p.val U s) →
      q.val U t = T.act U (app f U a) (q.val U s)) :
    ∃ e : Linear f P T, ∀ U s, e.val U (p.val U s) = q.val U s := by
  have hz (U) (a : Sec F U) : app (0 : F ⟶ G) U a = 0 := rfl
  obtain ⟨e,he⟩ := interpolate f 0 p p q (by
    intro U s t a b ha _
    rw [hz,add_zero]
    exact hc U s t a ha)
  exact ⟨⟨fun U x => e.val U x x,fun j s => e.nat j s s,by
    intro U a s
    rw [e.act,hz,add_zero]⟩,he⟩


variable {f : F ⟶ G} {g : G ⟶ K} {A B C : Torsor G}
structure Seq (f : F ⟶ G) (g : G ⟶ K) : Prop where
  inj : ∀ U, Function.Injective (app f U)
  zero : ∀ U a, app g U (app f U a) = 0
  ker : ∀ U b, app g U b = 0 → ∃ a, app f U a = b
  sur : Sheaf.IsLocallySurjective g

lemma seq_of_short {z : f ≫ g = 0} (se : (ShortComplex.mk f g z).ShortExact) :
    Seq f g := by
  refine ⟨fun U => (AddCommGrpCat.mono_iff_injective _).mp
    ((system_exact X U).mono_zero se), ?_, ?_,
    (TopCat.Sheaf.isLocallySurjective_iff_epi g).mpr se.epi_g⟩
  · intro U a
    exact ConcreteCategory.congr_hom (congrArg (fun k : F ⟶ K => k.hom.app (op U)) z) a
  · intro U b hb
    exact (ShortComplex.ab_exact_iff _).mp ((system_exact X U).exact₂ se 0).exact b hb

variable (m : Linear g A R) (n : Linear g B R)
def matched (sur : Sheaf.IsLocallySurjective g) : LocalFamily X where
  S U := {s : A.S U × B.S U // m.val U s.1 = n.val U s.2}
  res j s := ⟨(A.res j s.val.1,B.res j s.val.2),by
    dsimp only
    rw [m.nat,n.nat,s.property]⟩
  cover x := by
    obtain ⟨U,hx,⟨s,t⟩⟩ := (pair (single A) (single B)).cover x
    obtain ⟨V,j,⟨a,ha⟩,hv⟩ := sur.imageSieve_mem (delta R (m.val U s) (n.val U t)) x hx
    refine ⟨V,hv,⟨⟨(A.res j s,B.act V a (B.res j t)),?_⟩⟩⟩
    change app g V a = restrict K j (delta R (m.val U s) (n.val U t)) at ha
    dsimp only
    rw [m.nat,n.act,n.nat,ha,← ra,ds]

/-- A pair of frames with the same reduction determines a section of P.
Translating both frames by b leaves the section unchanged, while translating
the second by an additional f(a) adds a. -/
structure Coord (f : F ⟶ G) (m : Linear g A R) (n : Linear g B R) (P : Torsor F) where
  val : ∀ U (s : A.S U) (t : B.S U), m.val U s = n.val U t → P.S U
  nat : ∀ {U V} (j : V ⟶ U) s t h,
    val V (A.res j s) (B.res j t) (by rw [m.nat,n.nat,h]) = P.res j (val U s t h)
  shift : ∀ U s t h s' t' h' a b, s' = A.act U b s → t' = B.act U (app f U a + b) t →
    val U s' t' h' = P.act U a (val U s t h)

lemma transition (seq : Seq f g) (U) (s : A.S U) (t : B.S U) (h : m.val U s = n.val U t)
    (s' : A.S U) (t' : B.S U) (h' : m.val U s' = n.val U t') (b) (hs : s' = A.act U b s) :
    ∃ a, t' = B.act U (app f U a + b) t := by
  obtain ⟨c,rfl⟩ := (B.regular U t).2 t'
  rw [hs,m.act,n.act,h] at h'
  obtain ⟨a,ha⟩ := seq.ker U (c-b) (by
    rw [map_sub,sub_eq_zero]
    exact (R.regular U _).1 h'.symm)
  exact ⟨a,by rw [ha,sub_add_cancel]⟩

/-- Extend the inclusion of F into its injective presentation across f.
In the resulting injective coordinates the second frame minus the first
changes by inc(a) on overlaps. Its image in Q F therefore descends to a
global section. The torsor of lifts of this section has the desired coordinates. -/
lemma build (seq : Seq f g) : ∃ P, Nonempty (Coord f m n P) := by
  have : Mono f := MOD06Units.mono_of_inj f seq.inj
  let l := Injective.factorThru (inc F) f
  have hl U a : app l U (app f U a) = app (inc F) U a :=
    ConcreteCategory.congr_hom (congrArg (fun k : F ⟶ I F => k.hom.app (op U))
      (show f ≫ l = inc F from Injective.comp_factorThru _ _)) a
  obtain ⟨x,xn,xa⟩ := injective_coordinates A l
  obtain ⟨y,yn,ya⟩ := injective_coordinates B l
  let d := fun U (s : A.S U) (t : B.S U) => (show Sec (I F) U from y U t) - (show Sec (I F) U from x U s)
  have dn {U V} (j : V ⟶ U) s t :
      d V (A.res j s) (B.res j t) = restrict (I F) j (d U s t) := by
    unfold d
    rw [xn,yn,map_sub]
    rfl
  have da' U s t a b :
      d U (A.act U b s) (B.act U (app f U a + b) t) = app (inc F) U a + d U s t := by
    unfold d
    rw [xa,ya]
    change app l U (app f U a + b) + (show Sec (I F) U from y U t) -
      (app l U b + (show Sec (I F) U from x U s)) = _
    rw [map_add,hl,add_assoc,add_sub_assoc,add_sub_add_left_eq_sub]
  obtain ⟨q,hq⟩ := (matched m n seq.sur).descend (F := Q F)
    (fun U s => app (proj F) U (d U s.val.1 s.val.2)) (by
      intro U V j s
      exact (congrArg (app (proj F) V) (dn j s.val.1 s.val.2)).trans (app_res _ j _)) (by
      rintro U ⟨⟨s,t⟩,h⟩ ⟨⟨s',t'⟩,h'⟩
      obtain ⟨b,hb⟩ := (A.regular U s).2 s'
      obtain ⟨a,ha⟩ := transition m n seq U s t h s' t' h' b hb.symm
      dsimp only
      rw [ha,← hb,da',map_add,proj_inc,zero_add])
  refine ⟨lifts q,⟨⟨fun U s t h => ⟨d U s t,(hq U ⟨(s,t),h⟩).symm⟩,?_,?_⟩⟩⟩
  · intro U V j s t h
    exact Subtype.ext (dn j s t)
  · rintro U s t h _ _ h' a b rfl rfl
    exact Subtype.ext (da' U s t a b)


structure Witness (f : F ⟶ G) (m : Linear g A R) (n : Linear g B R) (P : Torsor F)
    extends Bilin f (𝟙 G) P A B where
  comm : ∀ U x s, m.val U s = n.val U (val U x s)

lemma aid (U : X.Opens) (a : Sec F U) : app (𝟙 F) U a = a := rfl

lemma witness (seq : Seq f g) (d : Coord f m n P) : Nonempty (Witness f m n P) := by
  let D := matched m n seq.sur
  let p : Chart D P := ⟨fun U s => d.val U s.val.1 s.val.2 s.property,
    fun j s => d.nat j _ _ _⟩
  let a : Chart D A := ⟨fun _ s => s.val.1,by intros; rfl⟩
  let b : Chart D B := ⟨fun _ s => s.val.2,by intros; rfl⟩
  obtain ⟨e,he⟩ := interpolate f (𝟙 G) p a b (by
    intro U s t u v hu hv
    obtain ⟨w,hw⟩ := transition m n seq U _ _ s.property _ _ t.property v hv
    have eq := (P.regular U (p.val U s)).1 ((d.shift U _ _ s.property _ _ t.property w v hv hw).symm.trans hu)
    rw [← eq,aid]
    exact hw)
  refine ⟨⟨e,?_⟩⟩
  intro U x s
  apply local_ext D
  intro V j t
  rw [← m.nat,← n.nat,← e.nat]
  obtain ⟨u,hu⟩ := (P.regular V (p.val V t)).2 (P.res j x)
  obtain ⟨v,hv⟩ := (A.regular V (a.val V t)).2 (A.res j s)
  rw [← hu,← hv,e.act,he,m.act,n.act,map_add,seq.zero,zero_add,aid]
  exact congrArg (R.act V (app g V v)) t.property

variable {m n} {P' P'' : Torsor F}

lemma unique (d : Coord f m n P) (e : Witness f m n P') : Isomorphic P' P := by
  let D := pair (single P') (single A)
  let p : Chart D P' := ⟨fun _ s => s.1,by intros; rfl⟩
  let q : Chart D P := ⟨fun U s => d.val U s.2 (e.val U s.1 s.2) (e.comm U _ _),by
    rintro U V j ⟨x,s⟩
    change d.val V (A.res j s) (e.val V (P'.res j x) (A.res j s)) _ = _
    simp only [e.nat]
    exact d.nat j _ _ _⟩
  obtain ⟨l,_⟩ := factor (𝟙 F) p q (by
    rintro U ⟨x,s⟩ ⟨y,t⟩ a ha
    obtain ⟨b,hb⟩ := (A.regular U s).2 t
    change y = P'.act U a x at ha
    apply d.shift U _ _ _ _ _ _ _ b hb.symm
    change e.val U y t = B.act U _ (e.val U x s)
    rw [ha,← hb,e.act,aid,aid])
  exact (change_id_iff _ _).mp ⟨l.val,l.nat,l.act⟩

/-- Evaluate two successive frame identifications on a common local frame.
The coordinate of the resulting pair shifts by the sum of the two translations. -/
lemma compose {o : Linear g C R} (d : Coord f m o P'')
    (e : Witness f m n P) (k : Witness f n o P') : Product P P' P'' := by
  let D := pair (pair (single P) (single P')) (single A)
  let p : Chart D P := ⟨fun _ s => s.1.1,by intros; rfl⟩
  let q : Chart D P' := ⟨fun _ s => s.1.2,by intros; rfl⟩
  let r : Chart D P'' := ⟨fun U s => d.val U s.2 (k.val U s.1.2 (e.val U s.1.1 s.2))
    ((e.comm U _ _).trans (k.comm U _ _)),by
    rintro U V j ⟨⟨x,y⟩,s⟩
    change d.val V (A.res j s) (k.val V (P'.res j y) (e.val V (P.res j x) (A.res j s))) _ = _
    simp only [e.nat,k.nat]
    exact d.nat j _ _ _⟩
  obtain ⟨l,_⟩ := interpolate (𝟙 F) (𝟙 F) p q r (by
    rintro U ⟨⟨x,y⟩,s⟩ ⟨⟨x',y'⟩,t⟩ a b ha hb
    obtain ⟨v,hv⟩ := (A.regular U s).2 t
    change x' = P.act U a x at ha
    change y' = P'.act U b y at hb
    apply d.shift U _ _ _ _ _ _ _ v hv.symm
    change k.val U y' (e.val U x' t) = C.act U _ (k.val U y (e.val U x s))
    rw [ha,hb,← hv,e.act,k.act,aid,aid,aid,aid,map_add,← add_assoc,add_comm (app f U b)])
  exact ⟨l.val,l.nat,l.act⟩


/-- Extend P along f and take the contracted product with A. Since g kills
the image of f, the original marking factors through this product. -/
lemma twist (seq : Seq f g) (m : Linear g A R) (P : Torsor F) :
    ∃ B : Torsor G, ∃ n : Linear g B R, Nonempty (Witness f m n P) := by
  obtain ⟨c,sur,_,ch,pr⟩ := classification X
  obtain ⟨S,hs⟩ := sur G ((H X ⊤ 1).map f (c F P))
  obtain ⟨B,hb⟩ := sur G (c G S + c G A)
  obtain ⟨u,un,ua⟩ := (ch _ _ f _ _).mp hs.symm
  obtain ⟨v,vn,va⟩ := (pr _ _ _ _).mp hb.symm
  let e : Bilin f (𝟙 G) P A B := ⟨fun U x s => v U (u U x) s,by
    intro U V j x s
    rw [un,vn],by
    intro U a b x s
    rw [ua,va]
    rfl⟩
  let D := pair (single P) (single A)
  let p : Chart D B := ⟨fun U t => e.val U t.1 t.2,fun j t => e.nat j _ _⟩
  let q : Chart D R := ⟨fun U t => m.val U t.2,fun j t => m.nat j _⟩
  obtain ⟨n,hn⟩ := factor g p q (by
    rintro U ⟨x,s⟩ ⟨y,t⟩ a h
    change e.val U y t = B.act U a (e.val U x s) at h
    obtain ⟨b,rfl⟩ := (P.regular U x).2 y
    obtain ⟨v,rfl⟩ := (A.regular U s).2 t
    rw [e.act,aid] at h
    have ha := (B.regular U (e.val U x s)).1 h
    rw [← ha,map_add,seq.zero,zero_add]
    exact m.act U v s)
  exact ⟨B,n,⟨⟨e,fun U x s => (hn U (x,s)).symm⟩⟩⟩

lemma Linear.ext_val (m n : Linear g A R) (p : Chart D A)
    (eq : ∀ U t, m.val U (p.val U t) = n.val U (p.val U t)) (U) (s : A.S U) :
    m.val U s = n.val U s := by
  apply local_ext D
  intro V j t
  obtain ⟨b,hb⟩ := (A.regular V (p.val V t)).2 (A.res j s)
  rw [← m.nat,← n.nat,← hb,m.act,n.act,eq]

def Linear.post (l : Linear f P A) (m : Linear (𝟙 G) A B) : Linear f P B :=
  ⟨fun U t => m.val U (l.val U t),by intros; rw [l.nat,m.nat],by intros; rw [l.act,m.act,aid]⟩

section Frames
variable {D' : UnitSheaf X} {M N : LineBundle X}
def onFrames (D' : UnitSheaf X) {M N : LineBundle X} (a : M.val ≅ N.val) :
    Linear (𝟙 D'.group) (frameTorsor D' M) (frameTorsor D' N) :=
  ⟨fun U s => ⟨_,map_frame a (show Frame M.val U from s)⟩,
    fun j t => Subtype.ext (ConcreteCategory.congr_hom (a.hom.mapPresheaf.naturality j.op) t.val),
    fun U b s => Subtype.ext (a.hom.app_smul (D'.units U b).toMul.val s.val)⟩

open Associated
open SchemeFoundations.LineBundles (restrictSection_self)

lemma triv_map {J K : X.Modules} {T : Torsor D'.group} (b : Triv T J) (c : Triv T K)
    (U) (s : T.S U) :
    (b.iso ≪≫ c.iso.symm).hom.app U (b.e U s).val = (c.e U s).val := by
  let a := b.iso ≪≫ c.iso.symm
  change a.hom.app U (b.e U s).val = (c.e U s).val
  apply (c.bijective s).1
  have eq : a.hom ≫ c.iso.hom = b.iso.hom :=
    Category.assoc _ _ _ |>.trans (by rw [Iso.symm_hom,Iso.inv_hom_id,Category.comp_id])
  have h := ConcreteCategory.congr_hom (congrArg (fun k : J ⟶ bundle T => k.app U) eq) (b.e U s).val
  change c.linear U (a.hom.app U (b.e U s).val) = b.linear U (b.e U s).val at h
  rw [h]
  apply coeff_by_value T s
  have one {J : X.Modules} (t : Frame J U) : coefficient t (restrictSection (𝟙 U) t.val) = 1 := by
    rw [show restrictSection (𝟙 U) t.val = t.val from restrictSection_self t.val]
    apply (frame_basis t).1
    dsimp only
    rw [coefficient_spec,one_smul]
  exact (one (b.e U s)).trans (one (c.e U s)).symm

/-- The two trivializations identify the lines with the same associated
bundle. The resulting isomorphism induces the specified map on every frame. -/
lemma frames_full (l : Linear (𝟙 D'.group) (frameTorsor D' M) (frameTorsor D' N)) :
    ∃ a : M.val ≅ N.val, ∀ U s, (onFrames D' (M := M) (N := N) a).val U s = l.val U s := by
  let T := frameTorsor D' M
  let b : Triv T M.val := ⟨fun _ t => t, by intros; rfl, by intros; rfl⟩
  let c : Triv T N.val := ⟨l.val, fun j t => congrArg Subtype.val (l.nat j t),
    fun U a t => congrArg Subtype.val (l.act U a t)⟩
  exact ⟨b.iso ≪≫ c.iso.symm,fun U s => Subtype.ext (triv_map b c U s)⟩

lemma frames_faithful (a b : M.val ≅ N.val)
    (he : ∀ U s, (onFrames D' (M := M) (N := N) a).val U s =
      (onFrames D' (M := M) (N := N) b).val U s) : a.hom = b.hom := by
  apply Scheme.Modules.hom_ext
  intro U
  ext t
  have sh := types_sheaf ((SheafOfModules.toSheaf X.ringCatSheaf).obj N.val)
  let D := single (frameTorsor D' M)
  apply (sh.isSeparated _ ((Associated.J X).pullback_stable (homOfLE (le_top : U ≤ ⊤)) D.covers)).ext
  intro V j hj
  let s : Frame M.val V := Classical.choice (show Nonempty (D.S V) from hj)
  change restrictSection j (a.hom.app U t) = restrictSection j (b.hom.app U t)
  have nat (k : M.val ⟶ N.val) : restrictSection j (k.app U t) = k.app V (restrictSection j t) :=
    (ConcreteCategory.congr_hom (k.mapPresheaf.naturality j.op) t).symm
  obtain ⟨r,hr⟩ := (frame_basis s).2 (restrictSection j t)
  rw [nat,nat,← hr,a.hom.app_smul,b.hom.app_smul]
  exact congrArg (r • ·) (congrArg Subtype.val (he V s))
end Frames


variable (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
lemma down_full {G : Ab Y} {A B : Torsor G}
    (e : Linear (𝟙 _) (down i h A) (down i h B)) :
    ∃ l : Linear (𝟙 G) A B, ∀ U s, l.val (up i h U) s = e.val U s := by
  let j (U : Y.Opens) := toOpen i h U
  have bj (U) : Function.Bijective (B.res (j U)) := by
    have : IsIso (j U) := (eqToIso (up_pre i h U)).isIso_hom
    exact ConcreteCategory.bijective_of_isIso (B.sheaf.obj.map (j U).op)
  have ex (U) (s : A.S U) : ∃ t, B.res (j U) t = e.val (i ⁻¹ᵁ U) (A.res (j U) s) :=
    (bj U).2 _
  choose l hl using ex
  refine ⟨⟨l,?_,?_⟩,?_⟩
  · intro U V k s
    apply (bj V).1
    let a := (pre i.base).map k
    let b := (pre (back i h)).map a
    have hn : e.val (i ⁻¹ᵁ V) (A.res b (A.res (j U) s)) =
        B.res b (e.val (i ⁻¹ᵁ U) (A.res (j U) s)) := e.nat a _
    rw [← hl,rc,rc] at hn
    rw [hl,rc,rc]
    exact hn
  · intro U a s
    apply (bj U).1
    rw [hl,aid,ra,ra,hl]
    exact e.act _ _ _
  · intro U s
    apply (bj (up i h U)).1
    change B.res _ (l _ s) = _
    rw [hl]
    exact e.nat (toPre i h U) s


variable {i h} {L : LineBundle X} {D₁ : UnitSheaf Y} {D₀ : UnitSheaf X}
  {j : thickeningIdeal i h ⟶ (transport i h).obj D₁.group}
  {r : (transport i h).obj D₁.group ⟶ D₀.group}
  (u : UnitSequence i h D₁ D₀ j r)

open private pullSection_restrict_smul from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

abbrev baseFrames (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
    (D₁ : UnitSheaf Y) (M : LineBundle Y) := down i h (frameTorsor D₁ M)

def pullMap (u : UnitSequence i h D₁ D₀ j r) (M : LineBundle Y) :
    Linear r (baseFrames i h D₁ M) (frameTorsor D₀ (pullbackLineBundle i M)) where
  val := pulled i h M
  nat k s := Subtype.ext (pulled_res i h M k s)
  act U a s := by
    apply Subtype.ext
    let b := (D₁.units (up i h U) a).toMul.val
    change restrictSection (M := (modulePullback i).obj M.val) (homOfLE (leUp i h U))
      (pullSection i (M := M.val) (V := up i h U) (b • (show Γ(M.val,up i h U) from s.val))) =
      (D₀.units U (r.hom.app (op U) a)).toMul.val • (pulled i h M U s).val
    rw [u.2.2]
    exact pullSection_restrict_smul i (M := M.val) (leUp i h U) b s.val

def marked (u : UnitSequence i h D₁ D₀ j r) (M : MarkedLineLift i h L) :
    Linear r (baseFrames i h D₁ M.line) (frameTorsor D₀ L) :=
  (pullMap u M.line).post (onFrames D₀ (M := pullbackLineBundle i M.line) (N := L) M.marking)

lemma marked_val (M : MarkedLineLift i h L) (U) (s : BasisAt M U) :
    ((marked u M).val U s).val = reduce M U s :=
  ConcreteCategory.congr_hom (M.marking.hom.mapPresheaf.naturality
    (homOfLE (leUp i h U)).op) (pullSection i (M := M.line.val) s.val)

/-- Realize the unit torsor by a line and descend its given reduction map
through pulled frames. This retains the particular marking needed for twisting. -/
lemma realize_marked (T : Torsor ((transport i h).obj D₁.group))
    (m : Linear r T (frameTorsor D₀ L)) :
    ∃ M : MarkedLineLift i h L, ∃ l : Linear (𝟙 _) T (baseFrames i h D₁ M.line),
      ∀ U t, (marked u M).val U (l.val U t) = m.val U t := by
  obtain ⟨N,e,en,ea⟩ := realize i h D₁ T
  let l : Linear (𝟙 _) T (baseFrames i h D₁ N) := ⟨fun U => e U,en,ea⟩
  let p := pullMap u N
  let a : Chart (single T) (frameTorsor D₀ (pullbackLineBundle i N)) :=
    ⟨fun U s => p.val U (l.val U s),fun k s => by
      change p.val _ (l.val _ (T.res k s)) = _
      rw [l.nat,p.nat]⟩
  let b : Chart (single T) (frameTorsor D₀ L) := ⟨m.val,m.nat⟩
  obtain ⟨w,hw⟩ := factor (𝟙 _) a b (by
    intro U s t x hx
    obtain ⟨y,hy⟩ := (T.regular U s).2 t
    change p.val U (l.val U t) = _ at hx
    rw [← hy,l.act,aid,p.act] at hx
    have eq := ((frameTorsor D₀ (pullbackLineBundle i N)).regular U (a.val U s)).1 hx
    rw [aid,← eq,← hy]
    exact m.act U y s)
  obtain ⟨z,hz⟩ := frames_full w
  exact ⟨⟨N,z⟩,l,fun U s => (hz U (a.val U s)).trans (hw U s)⟩

variable {M N : MarkedLineLift i h L}

lemma ratio_iff (P : Torsor (thickeningIdeal i h)) :
    Ratio M N P ↔ Nonempty (Witness j (marked u M) (marked u N) P) := by
  constructor
  · rintro ⟨e,comm,act,sc,nat⟩
    refine ⟨⟨⟨e,?_,?_⟩,?_⟩⟩
    · intro U V k x s
      exact Subtype.ext (nat k x s _ rfl)
    · intro U a b x s
      let t := (baseFrames i h D₁ M.line).act U b s
      apply Subtype.ext
      change (e U (P.act U a x) t).val =
        (D₁.units _ (app j U a + b)).toMul.val • (e U x s).val
      rw [act,sc U (D₁.units _ b).toMul x s t rfl,← mul_smul]
      rw [show (D₁.units _ (app j U a + b)).toMul.val =
        (1 + value i h U a) * (D₁.units _ b).toMul.val from
        (Associated.uval_add (D := D₁) (app j U a) b).trans
          (congrArg (· * _) (u.2.1 U a))]
    · intro U x s
      apply Subtype.ext
      rw [marked_val,marked_val]
      exact (comm U x s).symm
  · rintro ⟨e⟩
    refine ⟨e.val,?_,?_,?_,?_⟩
    · intro U x s
      rw [← marked_val u,← marked_val u,e.comm]
    · intro U a x s
      have he := e.act U a 0 x s
      rw [(baseFrames i h D₁ M.line).zero_act,aid,add_zero] at he
      rw [he,← u.2.1 U a]
      rfl
    · intro U b x s t ht
      obtain ⟨a,ha⟩ := (D₁.units (up i h U)).surjective (Additive.ofMul b)
      have eq : t = (baseFrames i h D₁ M.line).act U a s := by
        apply Subtype.ext
        change t.val = (D₁.units _ a).toMul.val • s.val
        rw [ha]
        exact ht
      have he := e.act U 0 a x s
      rw [P.zero_act,map_zero,zero_add,aid] at he
      rw [eq,he]
      change (D₁.units _ a).toMul.val • _ = _
      rw [ha]
      rfl
    · intro U V k x s t ht
      have eq : t = (baseFrames i h D₁ M.line).res k s := Subtype.ext ht
      rw [eq,e.nat]
      rfl


lemma trivial_criterion (d : Coord f m n P) (e : Witness f m n P) :
    Nonempty (P.S ⊤) ↔ ∃ l : Linear (𝟙 G) A B, ∀ U s, m.val U s = n.val U (l.val U s) := by
  constructor
  · rintro ⟨t⟩
    let x := fun U => P.res (homOfLE (le_top : U ≤ ⊤)) t
    refine ⟨⟨fun U => e.val U (x U),?_,?_⟩,fun U s => e.comm U (x U) s⟩
    · intro U V k s
      rw [← e.nat]
      unfold x
      rw [rc]
      rfl
    · intro U a s
      have he := e.act U 0 a (x U) s
      rw [P.zero_act,map_zero,zero_add] at he
      exact he
  · rintro ⟨l,hl⟩
    let w := fun U s => d.val U s (l.val U s) (hl U s)
    obtain ⟨t,_⟩ := glue (P := P) (single A) (U := ⊤) (fun {V} _ s => w V s) (by
      intro V W j k s
      change w W (A.res k s) = _
      unfold w
      simp only [l.nat]
      exact d.nat k _ _ _) (by
      intro V j s t
      obtain ⟨b,hb⟩ := (A.regular V s).2 t
      have ht : l.val V t = B.act V (app f V 0 + b) (l.val V s) := by
        rw [← hb,l.act,aid,map_zero,zero_add]
      exact ((d.shift V _ _ (hl V s) _ _ (hl V t) 0 b hb.symm ht).trans (P.zero_act V _)).symm)
    exact ⟨t⟩

def mapDown (D₁ : UnitSheaf Y) (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
    {J K : LineBundle Y} (a : J.val ≅ K.val) :
    Linear (𝟙 _) (baseFrames i h D₁ J) (baseFrames i h D₁ K) :=
  let l := onFrames D₁ (M := J) (N := K) a
  ⟨fun U => l.val (up i h U),fun k => l.nat ((pre (back i h)).map k),
    fun U => l.act (up i h U)⟩

lemma mark_natural (a : M.line.val ≅ N.line.val) (U)
    (s : (baseFrames i h D₁ M.line).S U) :
    (marked u N).val U ((mapDown D₁ i h (J := M.line) (K := N.line) a).val U s) =
    (onFrames D₀ (M := pullbackLineBundle i M.line) (N := L)
      ((modulePullback i).mapIso a ≪≫ N.marking)).val U ((pullMap u M.line).val U s) := by
  apply Subtype.ext
  let k := homOfLE (leUp i h U)
  let t : Frame M.line.val (up i h U) := s
  let l := (Scheme.Modules.pullback i).map a.hom
  change N.marking.hom.app U (restrictSection k
    (pullSection i (M := N.line.val) (V := up i h U) (a.hom.app _ t.val))) =
    N.marking.hom.app U (l.app U (restrictSection k (pullSection i (M := M.line.val) t.val)))
  rw [← pullSection_map]
  exact congrArg (N.marking.hom.app U)
    (ConcreteCategory.congr_hom (l.mapPresheaf.naturality k.op)
      (pullSection i (M := M.line.val) t.val)).symm

/-- Test equality of the two markings on pulled frames, which exist locally
around every point. This detects equality on the entire pullback module. -/
lemma arrows :
    (∃ l : Linear (𝟙 _) (baseFrames i h D₁ M.line) (baseFrames i h D₁ N.line),
      ∀ U s, (marked u M).val U s = (marked u N).val U (l.val U s)) ↔
      Nonempty (M ⟶ N) := by
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨w,hw⟩ := down_full i h l
    obtain ⟨a,ha⟩ := frames_full w
    refine ⟨⟨a,?_⟩⟩
    let b := (modulePullback i).mapIso a ≪≫ N.marking
    change b.hom = M.marking.hom
    apply frames_faithful (D' := D₀) (M := pullbackLineBundle i M.line) (N := L)
    let p : Chart (single (baseFrames i h D₁ M.line)) (frameTorsor D₀ (pullbackLineBundle i M.line)) :=
      ⟨(pullMap u M.line).val,(pullMap u M.line).nat⟩
    apply Linear.ext_val _ _ p
    intro U s
    have eq : (mapDown D₁ i h (J := M.line) (K := N.line) a).val U s = l.val U s :=
      (ha _ s).trans (hw U s)
    exact (mark_natural u (M := M) (N := N) a U s).symm.trans
      ((congrArg ((marked u N).val U) eq).trans (hl U s).symm)
  · rintro ⟨⟨a,ha⟩⟩
    have eq : (modulePullback i).mapIso a ≪≫ N.marking = M.marking := Iso.ext ha
    refine ⟨mapDown D₁ i h a,?_⟩
    intro U s
    rw [mark_natural u (M := M) (N := N),eq]
    rfl


def transfer (e : Witness f m n P) (l : Linear (𝟙 F) P' P) : Witness f m n P' where
  val U x s := e.val U (l.val U x) s
  nat k x s := by rw [l.nat,e.nat]
  act U a b x s := by rw [l.act,aid,e.act]
  comm U x s := e.comm U _ _

lemma twist_marked (seq : Seq j r) (M : MarkedLineLift i h L)
    (P : Torsor (thickeningIdeal i h)) :
    ∃ N : MarkedLineLift i h L, Nonempty (Witness j (marked u M) (marked u N) P) := by
  obtain ⟨T,n,⟨e⟩⟩ := twist seq (marked u M) P
  obtain ⟨N,l,hl⟩ := realize_marked u T n
  refine ⟨N,⟨⟨⟨fun U x s => l.val U (e.val U x s),?_,?_⟩,?_⟩⟩⟩
  · intro U V k x s
    rw [e.nat,l.nat]
  · intro U a b x s
    rw [e.act,l.act,aid]
  · intro U x s
    exact (e.comm U x s).trans (hl U _).symm

lemma neutral (P : Torsor F) : Product (trivialTorsor F) P P := by
  refine ⟨P.act,fun k a s => (P.res_act k a s).symm,?_⟩
  intro U a b x s
  change P.act U (a + (show Sec F U from x)) (P.act U b s) =
    P.act U (a+b) (P.act U x s)
  rw [← P.add_act,← P.add_act,add_right_comm]

theorem result : Specs.GeoVolumeTwo.MOD06Ratio.statement.{u} := by
  intro X Y i _ h c sur iso _ prod
  obtain ⟨j,r,u⟩ := MOD06Units.result i h (unitSheaf Y) (unitSheaf X)
  obtain ⟨z,se⟩ := u.1
  have seq := seq_of_short se
  let F := thickeningIdeal i h
  have ex (L : LineBundle X) (M N : MarkedLineLift i h L) :
      ∃ P, Nonempty (Coord j (marked u M) (marked u N) P) :=
    build _ _ seq
  choose p hp using ex
  let d := fun L M N => Classical.choice (hp L M N)
  let w := fun L M N => Classical.choice (witness _ _ seq (d L M N))
  refine ⟨fun L M N => c F (p L M N),?_⟩
  intro L M N
  refine ⟨?_,?_,?_,?_⟩
  · intro P
    rw [ratio_iff u,eq_comm,iso]
    constructor
    · rintro ⟨e,en,ea⟩
      exact ⟨transfer (w L M N) ⟨fun U => e U,en,ea⟩⟩
    · rintro ⟨e⟩
      exact unique (d L M N) e
  · have zero : c F (trivialTorsor F) = 0 := by
      suffices c F (trivialTorsor F) + c F (p L M N) = 0 + c F (p L M N) from add_right_cancel this
      rw [zero_add]
      exact (prod _ _ _ _).mpr (neutral _)
    exact (eq_comm.trans ((congrArg (fun x => x = c F (p L M N)) zero.symm).to_iff.trans
      ((iso _ _ _).trans ((trivial_iff _).trans
        ((trivial_criterion (d L M N) (w L M N)).trans (arrows u))))))
  · intro O
    exact (prod _ _ _ _).mpr (compose (d L M O) (w L M N) (w L N O))
  · intro x
    obtain ⟨P,rfl⟩ := sur F x
    obtain ⟨O,⟨e⟩⟩ := twist_marked u seq M P
    exact ⟨O,((iso _ _ _).mpr (unique (d L M O) e)).symm⟩

end GeoVolumeTwo.MOD06Ratio

