import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06RatioPull
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD06Units
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZariskiTorsors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo.Zariski GeoVolumeTwo.LiftGeometry GeoVolumeTwo.ZariskiTorsors
open GeoVolumeTwo.MOD06Units
open Specs.GeoVolumeTwo.MOD06RatioPull
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open private pullSection_frame pullSection_smul pullSection_map pullSection_restrict pullSection_comp from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
universe u
noncomputable section
namespace GeoVolumeTwo.MOD06RatioPull
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {X Y Z T : Scheme.{u}}

abbrev rest {M : X.Modules} {U V : X.Opens} (d : V ≤ U) (s : Γ(M,U)) :=
  M.presheaf.map (homOfLE d).op s

lemma rest_rest {M : X.Modules} {U V W : X.Opens} (d : V ≤ U) (e : W ≤ V) (s : Γ(M,U)) :
    rest (M := M) e (rest (M := M) d s) = rest (M := M) (e.trans d) s := by
  unfold rest
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

abbrev pb (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (b : (modulePullback f).obj M ⟶ N) {U : Y.Opens} {V : X.Opens}
    (d : V ≤ f ⁻¹ᵁ U) (s : Γ(M,U)) :=
  rest (M := N) d (b.app _ (pullSection f (M := M) s))

lemma pb_smul (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (b : (modulePullback f).obj M ⟶ N) {U : Y.Opens} {V : X.Opens}
    (d : V ≤ f ⁻¹ᵁ U) (a : Γ(Y,U)) (s : Γ(M,U)) :
    pb f b d (a • s) = f.appLE U V d a • pb f b d s := by
  unfold pb rest
  rw [pullSection_smul, b.app_smul, N.map_smul]
  rfl

lemma pb_nat (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (b : (modulePullback f).obj M ⟶ N) {U W : Y.Opens} {V : X.Opens}
    (e : W ≤ U) (d : V ≤ f ⁻¹ᵁ W) (s : Γ(M,U)) :
    pb f b d (rest (M := M) e s) = pb f b (d.trans (f.preimage_mono e)) s := by
  have h : pullSection f (M := M) (V := W) (rest (M := M) e s) =
      rest (M := (modulePullback f).obj M) (f.preimage_mono e) (pullSection f (M := M) s) :=
    pullSection_restrict f (M := M) e s
  unfold pb
  rw [h]
  exact (congrArg (rest (M := N) d) (ConcreteCategory.congr_hom
    (b.mapPresheaf.naturality (homOfLE (f.preimage_mono e)).op) _)).trans
      (rest_rest _ _ _)

def pf (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (b : (modulePullback f).obj M ≅ N) {U : Y.Opens} {V : X.Opens}
    (d : V ≤ f ⁻¹ᵁ U) (s : Frame M U) : Frame N V :=
  ⟨pb f b.hom d s.val, frame_res (homOfLE d)
    (map_frame b ⟨_,pullSection_frame f (M := M) s.val s.property⟩)⟩


lemma pb_comp (f : X ⟶ Y) (g : Y ⟶ Z) {M : Z.Modules} {N : Y.Modules} {H : X.Modules}
    (b : (modulePullback g).obj M ⟶ N) (c : (modulePullback f).obj N ⟶ H)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (d : V ≤ g ⁻¹ᵁ U) (e : W ≤ f ⁻¹ᵁ V) (s : Γ(M,U)) :
    pb f c e (pb g b d s) = pb (f ≫ g)
      ((Scheme.Modules.pullbackComp f g).inv.app M ≫ (modulePullback f).map b ≫ c)
      (e.trans (f.preimage_mono d)) s := by
  unfold pb at *
  have q := pb_nat f c d e (b.app _ (pullSection g (M := M) s))
  unfold pb at q
  rw [q]
  apply congrArg (rest (M := H) _)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullSection_comp]
  exact congrArg (c.app (f ⁻¹ᵁ g ⁻¹ᵁ U)) (pullSection_map f b (pullSection g (M := M) s)).symm

lemma pb_eq {f g : X ⟶ Y} (w : f = g) {M : Y.Modules} {H : X.Modules}
    (b : (modulePullback g).obj M ⟶ H) {U : Y.Opens} {W : X.Opens}
    (d : W ≤ f ⁻¹ᵁ U) (e : W ≤ g ⁻¹ᵁ U) (s : Γ(M,U)) :
    pb f ((eqToIso (congrArg (fun p => (modulePullback p).obj M) w)).hom ≫ b) d s =
      pb g b e s := by
  subst g
  simp

variable {i : X ⟶ Y} [IsClosedImmersion i] {h : i.ker ^ 2 = ⊥}
  {j : Z ⟶ T} [IsClosedImmersion j] {k : j.ker ^ 2 = ⊥}
  {f : Z ⟶ X} {g : T ⟶ Y} {w : j ≫ g = f ≫ i}
  {L : LineBundle X} {K : LineBundle Z} {l : (modulePullback f).obj L.val ≅ K.val}
  {A C : MarkedLineLift i h L} {B J : MarkedLineLift j k K}
  {b : (modulePullback g).obj A.line.val ≅ B.line.val}
  {r : (modulePullback g).obj C.line.val ≅ J.line.val}

lemma marked (hb : Compatible f g w l A B b) (U : X.Opens)
    (v : up j k (f ⁻¹ᵁ U) ≤ g ⁻¹ᵁ up i h U) (s : BasisAt A U) :
    reduce B _ (pf g b v s) = pb f l.hom (le_refl (f ⁻¹ᵁ U)) (reduce A U s) := by
  change pb j B.marking.hom (leUp j k _) (pb g b.hom v s.val) =
    pb f l.hom _ (pb i A.marking.hom (leUp i h U) s.val)
  unfold Compatible at hb
  rw [pb_comp, pb_comp, hb, Iso.inv_hom_id_app_assoc]
  exact pb_eq w _ _ _ _

section
variable (S : TopCat.Sheaf (Type u) X.toTopCat) {U : X.Opens}
    (D : X.Opens → Prop) (down : ∀ {V W : X.Opens}, W ≤ V → D V → D W)
    (cov : ∀ x ∈ U, ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ D V)

include down cov in
lemma glue (q : ∀ V : X.Opens, V ≤ U → D V → S.obj.obj (op V))
    (hn : ∀ {V W} (d : V ≤ U) (e : W ≤ V) (a : D V),
      S.obj.map (homOfLE e).op (q V d a) = q W (e.trans d) (down e a)) :
    ∃ t : S.obj.obj (op U), ∀ V d a, S.obj.map (homOfLE d).op t = q V d a := by
  let R : Sieve U := ⟨fun V _ => D V, fun a i => down i.le a⟩
  have hr : R ∈ Opens.grothendieckTopology X.toTopCat U := by
    intro x hx
    obtain ⟨V,d,hx',a⟩ := cov x hx
    exact ⟨V,homOfLE d,a,hx'⟩
  let z : Presieve.FamilyOfElements S.obj R.arrows := fun {V} i a => q V i.le a
  have hz : z.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible (S := R) z).mpr
    intro V W i j a
    exact (hn i.le j.le a).symm
  obtain ⟨t,ht,-⟩ := (isSheaf_iff_isSheaf_of_type _ _).mp S.property _ hr z hz
  exact ⟨t,fun V d a => ht (homOfLE d) a⟩

include down cov in
lemma sep {s t : S.obj.obj (op U)}
    (he : ∀ V : X.Opens, ∀ d : V ≤ U, D V →
      S.obj.map (homOfLE d).op s = S.obj.map (homOfLE d).op t) : s = t := by
  let R : Sieve U := ⟨fun V _ => D V, fun a i => down i.le a⟩
  have hr : R ∈ Opens.grothendieckTopology X.toTopCat U := by
    intro x hx
    obtain ⟨V,d,hx',a⟩ := cov x hx
    exact ⟨V,homOfLE d,a,hx'⟩
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp S.property).isSeparated _ hr).ext
  intro V i a
  exact he V i.le a
end

variable {P : Torsor (thickeningIdeal i h)} {R : Torsor (thickeningIdeal j k)}
  {U V : X.Opens}

abbrev upLe (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
    {U V : X.Opens} (d : V ≤ U) : up i h V ≤ up i h U :=
  ((TopologicalSpace.Opens.map (back i h)).map (homOfLE d)).le

def br (d : V ≤ U) (s : BasisAt A U) : BasisAt A V :=
  ⟨_, frame_res (homOfLE (upLe i h d)) s.property⟩

structure Witness (A C : MarkedLineLift i h L) (P : Torsor (thickeningIdeal i h)) where
  e : ∀ U, P.S U → BasisAt A U → BasisAt C U
  red : ∀ U t s, reduce C U (e U t s) = reduce A U s
  act : ∀ U a t s, (e U (P.act U a t) s).val = (1 + value i h U a) • (e U t s).val
  mul : ∀ U (r : Γ(Y,up i h U)ˣ) t (s s' : BasisAt A U), s'.val = r.val • s.val →
      (e U t s').val = r.val • (e U t s).val
  nat : ∀ {U V} (d : V ≤ U) t s, e V (P.res (homOfLE d) t) (br d s) = br d (e U t s)

lemma witness (hp : Ratio A C P) : Nonempty (Witness A C P) := by
  obtain ⟨e,m,a,u,n⟩ := hp
  exact ⟨⟨e,m,a,u,fun d t s => Subtype.ext (n (homOfLE d) t s _ rfl)⟩⟩

variable (E : Witness A C P)
include E in
lemma unique (s : BasisAt A U) : Function.Injective (fun t => E.e U t s) := by
  intro t t' eq
  obtain ⟨a,rfl⟩ := (P.regular U t).2 t'
  have eq' := congrArg Subtype.val eq
  change (E.e U t s).val = (E.e U (P.act U a t) s).val at eq'
  rw [E.act] at eq'
  have ha : (1 : Γ(Y,up i h U)) = 1 + value i h U a :=
    (frame_basis (E.e U t s)).1 ((one_smul _ _).trans eq')
  have hz : value i h U a = 0 := add_left_cancel (ha.symm.trans (add_zero _).symm)
  have az : a = 0 := kinj (ringMap i) (up i h U) (hz.trans (map_zero _).symm)
  rw [az]
  exact (P.zero_act U t).symm

lemma localSolution (s : BasisAt A U) (t : BasisAt C U) (eq : reduce C U t = reduce A U s)
    (p : P.S U) : ∃ q, E.e U q s = t := by
  obtain ⟨a,ha⟩ := (frame_regular (E.e U p s)).2 t
  have hh : a.val • (E.e U p s).val = t.val := congrArg Subtype.val ha
  have he : rho i h U a.val = 1 := by
    apply (frame_basis (pf i C.marking (leUp i h U) (E.e U p s))).1
    change rho i h U a.val • reduce C U (E.e U p s) = 1 • reduce C U (E.e U p s)
    rw [one_smul]
    refine Eq.trans (pb_smul i C.marking.hom (leUp i h U) a.val (E.e U p s).val).symm ?_
    rw [hh]
    exact eq.trans (E.red U p s).symm
  have hz : i.app (up i h U) (a.val - 1) = 0 :=
    (rho_zero i h U _).mp (by rw [map_sub,he,map_one,sub_self])
  obtain ⟨x,hx⟩ := kexists (ringMap i) (up i h U) _ hz
  change value i h U x = a.val - 1 at hx
  refine ⟨P.act U x p,Subtype.ext ?_⟩
  rw [E.act,hx,add_comm,sub_add_cancel,hh]

lemma red_br (s : BasisAt A U) (d : V ≤ U) :
    reduce A V (br d s) = rest (M := L.val) d (reduce A U s) := by
  exact (pb_nat i A.marking.hom (upLe i h d) (leUp i h V) s.val).trans
    (rest_rest (M := L.val) (leUp i h U) d _).symm

lemma br_br {W : X.Opens} (s : BasisAt A U) (d : V ≤ U) (e : W ≤ V) :
    br e (br d s) = br (e.trans d) s :=
  Subtype.ext (rest_rest (M := A.line.val) (upLe i h d) (upLe i h e) s.val)

lemma solution (s : BasisAt A U) (t : BasisAt C U) (eq : reduce C U t = reduce A U s) :
    ∃ q, E.e U q s = t := by
  let D (V : X.Opens) := Nonempty (P.S V)
  have down : ∀ {V W : X.Opens}, W ≤ V → D V → D W :=
    fun e => Nonempty.map (P.res (homOfLE e))
  have cov : ∀ x ∈ U, ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ D V := by
    intro x hx
    obtain ⟨V,hV,a⟩ := P.inhabited_locally x
    exact ⟨_,inf_le_left,⟨hx,hV⟩,down inf_le_right a⟩
  have loc (V : X.Opens) (d : V ≤ U) (a : D V) :
      ∃ q, E.e V q (br d s) = br d t :=
    localSolution E _ _ (by rw [red_br,red_br,eq]) a.some
  choose q hq using loc
  obtain ⟨p,hp⟩ := glue P.sheaf D down cov q (by
    intro V W d e a
    apply unique E (br (e.trans d) s)
    change E.e W (P.res (homOfLE e) (q V d a)) _ = E.e W _ _
    rw [hq, ← br_br s d e, E.nat,hq,br_br])
  refine ⟨p,?_⟩
  apply sep ((TopCat.Sheaf.pushforward (Type u) (back i h)).obj (frameSheaf C.line.val))
    (U := U) D down cov (s := E.e U p s) (t := t)
  intro V d a
  change br d (E.e U p s) = br d t
  have he : P.res (homOfLE d) p = q V d a := hp V d a
  rw [← E.nat, he, hq]

variable (D : Witness B J R) (b : (modulePullback g).obj A.line.val ≅ B.line.val)
    (r : (modulePullback g).obj C.line.val ≅ J.line.val)
    (v : ∀ U, up j k (f ⁻¹ᵁ U) ≤ g ⁻¹ᵁ up i h U)

def Matches (t : P.S U) (q : R.S (f ⁻¹ᵁ U)) : Prop :=
  ∀ s : BasisAt A U, D.e _ q (pf g b (v U) s) = pf g r (v U) (E.e U t s)

lemma matching (hb : Compatible f g w l A B b) (hr : Compatible f g w l C J r)
    (t : P.S U) (s : BasisAt A U) :
    ∃ q, Matches E D b r v t q := by
  obtain ⟨q,hq⟩ := solution D (pf g b (v U) s) (pf g r (v U) (E.e U t s)) (by
    rw [marked hr, marked hb, E.red])
  refine ⟨q, fun s' => Subtype.ext ?_⟩
  obtain ⟨a,ha⟩ := (frame_regular s).2 s'
  have he : s'.val = a.val • s.val := (congrArg Subtype.val ha).symm
  let c := Units.map (g.appLE _ _ (v U)).hom.toMonoidHom a
  have hc : (pf g b (v U) s').val = c.val • (pf g b (v U) s).val := by
    change pb g b.hom (v U) s'.val = _
    rw [he]
    exact pb_smul g b.hom _ _ _
  rw [D.mul _ c q _ _ hc,hq]
  change _ = pb g r.hom (v U) (E.e U t s').val
  rw [E.mul U a t s s' he,pb_smul]
  rfl

lemma pf_br (d : V ≤ U) (s : BasisAt A U) :
    pf g b (v V) (br d s) = br (f.preimage_mono d) (pf g b (v U) s) :=
  Subtype.ext ((pb_nat g b.hom (upLe i h d) (v V) s.val).trans
    (rest_rest (M := B.line.val) (v U) (upLe j k (f.preimage_mono d)) _).symm)

lemma match_res {t : P.S U} {q : R.S (f ⁻¹ᵁ U)} (m : Matches E D b r v t q)
    (d : V ≤ U) (s : BasisAt A U) :
    D.e _ (R.res (homOfLE (f.preimage_mono d)) q) (pf g b (v V) (br d s)) =
      pf g r (v V) (E.e V (P.res (homOfLE d) t) (br d s)) := by
  rw [pf_br, D.nat, m, E.nat, pf_br]

lemma cover (A : MarkedLineLift i h L) (U : X.Opens) :
    ∀ x ∈ U, ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ Nonempty (BasisAt A V) := by
  intro x hx
  obtain ⟨W,hw,⟨s⟩⟩ := line_frame A.line (i x)
  have d : up i h (i ⁻¹ᵁ W) ≤ W := by
    intro y hy
    change (thickeningHomeomorph i h) ((thickeningHomeomorph i h).symm y) ∈ W at hy
    simpa using hy
  have t : BasisAt A (i ⁻¹ᵁ W) := ⟨_,frame_res (homOfLE d) s.property⟩
  exact ⟨U ⊓ i ⁻¹ᵁ W,inf_le_left,⟨hx,hw⟩,⟨br inf_le_right t⟩⟩

lemma res2 {F : Ab X} (Q : Torsor F) {W : X.Opens} (d : V ≤ U) (e : W ≤ V) (s : Q.S U) :
    Q.res (homOfLE e) (Q.res (homOfLE d) s) = Q.res (homOfLE (e.trans d)) s := by
  unfold Torsor.res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

def Good (t : P.S U) (q : R.S (f ⁻¹ᵁ U)) : Prop :=
  ∀ V (d : V ≤ U), Matches E D b r v (P.res (homOfLE d) t)
    (R.res (homOfLE (f.preimage_mono d)) q)

lemma construct (hb : Compatible f g w l A B b) (hr : Compatible f g w l C J r)
    (U : X.Opens) (t : P.S U) : ∃ q, Good E D b r v t q := by
  have loc (V : X.Opens) (d : V ≤ U) (a : Nonempty (BasisAt A V)) :=
    matching E D b r v hb hr (P.res (homOfLE d) t) a.some
  choose q hq using loc
  obtain ⟨p,hp⟩ := glue ((TopCat.Sheaf.pushforward (Type u) f.base).obj R.sheaf)
    (fun V => Nonempty (BasisAt A V)) (fun d => Nonempty.map (br d)) (cover A U) q (by
      intro V W d e a
      let s := br e a.some
      apply unique D (pf g b (v W) s)
      refine (match_res E D b r v (hq V d a) e a.some).trans ?_
      rw [res2]
      exact (hq W _ _ s).symm)
  refine ⟨p,fun V d s => ?_⟩
  have he : R.res (homOfLE (f.preimage_mono d)) p = q V d ⟨s⟩ := hp V d ⟨s⟩
  rw [he]
  exact hq V d _ s

lemma good_unique {t : P.S U} {q q' : R.S (f ⁻¹ᵁ U)}
    (m : Good E D b r v t q) (n : Good E D b r v t q') : q = q' := by
  apply sep ((TopCat.Sheaf.pushforward (Type u) f.base).obj R.sheaf)
    (fun V => Nonempty (BasisAt A V)) (fun d => Nonempty.map (br d)) (cover A U)
    (s := q) (t := q')
  rintro V d ⟨s⟩
  apply unique D (pf g b (v V) s)
  exact (m V d s).trans (n V d s).symm

lemma act_res {F : Ab X} (Q : Torsor F) (d : V ≤ U) (x : Sec F U) (t : Q.S U) :
    Q.res (homOfLE d) (Q.act U x t) =
      Q.act V (F.obj.map (homOfLE d).op x) (Q.res (homOfLE d) t) :=
  Q.res_act _ _ _

theorem result : Specs.GeoVolumeTwo.MOD06RatioPull.statement.{u} := by
  intro X Y Z T i _ h j _ k f g w v a ha L K l A B b hb C J r hr P R hp hR
  obtain ⟨E⟩ := witness hp
  obtain ⟨D⟩ := witness hR
  choose e he using construct E D b r v hb hr
  refine ⟨e,?_,?_⟩
  · intro U V z t
    apply good_unique E D b r v (he V _)
    intro W d
    change Matches E D b r v (P.res (homOfLE d) (P.res (homOfLE z.le) t))
      (R.res (homOfLE (f.preimage_mono d))
        (R.res (homOfLE (f.preimage_mono z.le)) (e U t)))
    rw [res2,res2]
    exact he U t W (d.trans z.le)
  · intro U x t
    apply good_unique E D b r v (he U _)
    intro V d s
    have hn : (thickeningIdeal j k).obj.map (homOfLE (f.preimage_mono d)).op
        (a.hom.app (op U) x) =
        a.hom.app (op V) ((thickeningIdeal i h).obj.map (homOfLE d).op x) :=
      (natural (homOfLE d) a x).symm
    apply Subtype.ext
    rw [act_res, act_res, D.act, hn, ha, he U t V d s]
    change _ = pb g r.hom (v V) (E.e V _ s).val
    rw [E.act, pb_smul, map_add, map_one]
    rfl

end GeoVolumeTwo.MOD06RatioPull
