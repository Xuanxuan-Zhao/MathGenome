import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOrbitPushout
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_23

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace JointTopology.Homotopy.Equivariant.Simplicial.Cells
variable {G : Type u} [Group G] {I : Type u} (H : I → Orbit G)
  (V : I → SSet.{u}) (K : Orbit G) (n : SimplexCategoryᵒᵖ)

private lemma transitive (q : Coset K.subgroup) : ∃ g : G, g • base K.subgroup = q := by
  let g := Quotient.out (show G ⧸ K.subgroup from q)
  refine ⟨g, ?_⟩
  change (QuotientGroup.mk (g * 1) : G ⧸ K.subgroup) = q
  rw [mul_one]
  exact QuotientGroup.out_eq' q

private lemma bij : Function.Bijective (compare H V K n) := by
  constructor
  · rintro ⟨i,a,v⟩ ⟨j,b,w⟩ h
    have e (q : Coset K.subgroup) :
        (⟨i,a.val q,v⟩ : Raw H V n) = ⟨j,b.val q,w⟩ :=
      congrFun (congrArg Subtype.val h) q
    obtain rfl := (Sigma.mk.inj (e (base K.subgroup))).1
    have d (q) := eq_of_heq (Sigma.mk.inj (e q)).2
    have hab : a = b := Subtype.ext (funext fun q => congrArg Prod.fst (d q))
    have hv : v = w := congrArg Prod.snd (d (base K.subgroup))
    rw [hab,hv]
  · intro z
    obtain ⟨i,x,v,h⟩ : ∃ i x v, z.val (base K.subgroup) = (⟨i,x,v⟩ : Raw H V n) := by
      obtain ⟨i,x,v⟩ := (z.val (base K.subgroup) : Raw H V n)
      exact ⟨i,x,v,rfl⟩
    have ex (q : Coset K.subgroup) : ∃ y, z.val q = (⟨i,y,v⟩ : Raw H V n) := by
      obtain ⟨g,rfl⟩ := transitive K q
      exact ⟨g • x, (z.property g _).trans (congrArg ((orbits H V).ρ g |>.asHom.app n) h)⟩
    choose a ha using ex
    have eq (g : G) q : a (g • q) = g • a q := by
      have e : (⟨i,a (g • q),v⟩ : Raw H V n) = ⟨i,g • a q,v⟩ :=
        (ha _).symm.trans ((z.property g q).trans
          (congrArg ((orbits H V).ρ g |>.asHom.app n) (ha q)))
      exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj e).2)
    exact ⟨⟨i,⟨a,eq⟩,v⟩, Subtype.ext (funext fun q => (ha q).symm)⟩

private lemma familyMono {V W : I → SSet.{u}} (f : ∀ i, V i ⟶ W i)
    (hf : ∀ i, Mono (f i)) (P : I → Type u) : Mono (onCells f P) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  rintro ⟨i,x,v⟩ ⟨j,y,w⟩ e
  change (⟨i,x,(f i).app m v⟩ : Pieces W m P) = ⟨j,y,(f j).app m w⟩ at e
  obtain rfl := (Sigma.mk.inj e).1
  obtain ⟨rfl,h⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)
  obtain rfl := (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp (hf i) m) h
  rfl

theorem fixedCells : computation.{u} := by
  intro G _ I H V W f hf
  exact ⟨familyMono f hf _, (NatTrans.mono_iff_mono_app _).mpr (fun _ => familyMono f hf _),
    fun K n => ⟨bij H V K n, bij H W K n, fun _ => rfl⟩⟩

private abbrev ev := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj n
private abbrev underlying (G : Type u) [Group G] := Action.forget SSet.{u} G
private abbrev raw (G : Type u) [Group G] (m : SimplexCategoryᵒᵖ) :=
  underlying G ⋙ ev.{u} m
private abbrev see := test K ⋙ ev.{u} n

private lemma fresh {A B X Y : Type u} {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}
    (p : IsPushout i a b j) (x y : B) (hx : x ∉ Set.range i) (e : b x = b y) : x = y := by
  classical
  let tag : B ⟶ Option B := ↾fun z => if z ∈ Set.range i then none else some z
  obtain ⟨d,hd,_⟩ := p.exists_desc tag (↾fun _ => none) (by
    apply ConcreteCategory.hom_ext
    intro z
    change (if i z ∈ Set.range i then none else some (i z)) = none
    exact ite_eq_left ⟨z,rfl⟩)
  have h : tag x = tag y := by rw [← hd]; exact congrArg d e
  change (if x ∈ Set.range i then none else some x) =
    (if y ∈ Set.range i then none else some y) at h
  rw [ite_eq_right hx] at h
  split at h <;> simp_all

variable {A B X Y : GSSet G} {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}
variable {K n}

private lemma allRange (j : X ⟶ Y) (z : Spec.OrbitMaps Y K n)
    {q} (h : z.val q ∈ Set.range (j.hom.app n)) :
    ∀ r, z.val r ∈ Set.range (j.hom.app n) := by
  rintro r
  obtain ⟨x,hx⟩ := h
  obtain ⟨g,rfl⟩ := transitive K q
  obtain ⟨k,rfl⟩ := transitive K r
  let l := k * g⁻¹
  refine ⟨(X.ρ l).asHom.app n x, ?_⟩
  have e : j.hom.app n ((X.ρ l).asHom.app n x) =
      (Y.ρ l).asHom.app n (j.hom.app n x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (j.comm l) n) x
  rw [e,hx,← z.property,← mul_smul,show l * g = k by simp [l]]

private lemma liftUnique (j : X ⟶ Y) (z : Spec.OrbitMaps Y K n)
    (h : ∀ q, ∃! x, j.hom.app n x = z.val q) :
    z ∈ Set.range ((see K n).map j) := by
  choose x hx hu using h
  refine ⟨⟨x, fun g q => ?_⟩, Subtype.ext (funext hx)⟩
  apply Eq.symm
  apply hu
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (j.comm g) n) (x q)).trans
    ((congrArg ((Y.ρ g).asHom.app n) (hx q)).trans (z.property g q).symm)

private lemma liftMono (j : X ⟶ Y) (hj : Function.Injective (j.hom.app n))
    (z : Spec.OrbitMaps Y K n) {q} (h : z.val q ∈ Set.range (j.hom.app n)) :
    z ∈ Set.range ((see K n).map j) := by
  apply liftUnique
  intro r
  obtain ⟨x,hx⟩ := allRange j z h r
  exact ⟨x,hx,fun _ e => hj (e.trans hx.symm)⟩

private lemma seeInj (K : Orbit G) (j : X ⟶ Y) (hj : Function.Injective (j.hom.app n)) :
    Function.Injective ((see K n).map j) :=
  fun _ _ e => Subtype.ext (funext fun q => hj (congrFun (congrArg Subtype.val e) q))

private lemma fixedSquare (K : Orbit G) (n : SimplexCategoryᵒᵖ)
    (hi : Function.Injective (i.hom.app n))
    (p : IsPushout (i.hom.app n) (a.hom.app n) (b.hom.app n) (j.hom.app n))
    (w : i ≫ b = a ≫ j) :
    IsPushout ((see K n).map i) ((see K n).map a) ((see K n).map b) ((see K n).map j) := by
  have hj : Function.Injective (j.hom.app n) :=
    Types.pushoutCocone_inr_injective_of_isColimit p.isColimit hi
  have hj' := seeInj K j hj
  have : Mono ((see K n).map j) := (mono_iff_injective _).mpr hj'
  have comm : (see K n).map i ≫ (see K n).map b = (see K n).map a ≫ (see K n).map j := by
    rw [← Functor.map_comp,w,Functor.map_comp]
  have pb := Types.isPullback_of_isPushout p hi
  apply IsPushout.flip
  apply Types.isPushout_of_isPullback_of_mono'
  · rw [Types.isPullback_iff]
    refine ⟨comm.symm, fun _ _ e => seeInj K i hi e.2, ?_⟩
    intro y x e
    let q := base K.subgroup
    obtain ⟨v,hv,_⟩ := Types.exists_of_isPullback pb (x.val q) (y.val q)
      (congrFun (congrArg Subtype.val e.symm) q)
    obtain ⟨t,ht⟩ := liftMono i hi x (q := q) ⟨v,hv⟩
    exact ⟨t,And.symm ⟨ht,hj' ((ConcreteCategory.congr_hom comm.symm t).trans
      ((congrArg ((see K n).map b) ht).trans e.symm))⟩⟩
  · apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z ∈ Set.range ((see K n).map j)
    · exact Or.inl hz
    right
    apply liftUnique
    intro q
    obtain ⟨x,hx⟩ | h := Types.eq_or_eq_of_isPushout p (z.val q)
    · refine ⟨x,hx,fun y hy => (fresh p x y ?_ (hx.trans hy.symm)).symm⟩
      rintro ⟨v,rfl⟩
      exact hz (liftMono j hj z (q := q)
        ⟨_, (ConcreteCategory.congr_hom p.w.symm v).trans hx⟩)
    · exact (hz (liftMono j hj z (q := q) h)).elim
  · intro x y hx _ e
    apply Subtype.ext
    funext q
    exact fresh p _ _ (fun h => hx (liftMono i hi x (q := q) h))
      (congrFun (congrArg Subtype.val e) q)

private lemma inj {U V : SSet.{u}} {f : U ⟶ V} (h : Mono f) (m : SimplexCategoryᵒᵖ) :
    Function.Injective (f.app m) :=
  (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp h m)

private lemma stages (K : Orbit G) (j : X ⟶ Y) (h : Mono j.hom) :
    Mono j ∧ Mono j.hom ∧ Mono ((test K).map j) := by
  refine ⟨?_,h,(NatTrans.mono_iff_mono_app _).mpr fun m =>
    (mono_iff_injective _).mpr (seeInj K j (inj h m))⟩
  constructor
  intro Z f g e
  apply Action.hom_ext
  apply (cancel_mono j.hom).mp
  exact congrArg Action.Hom.hom e

private lemma eqSquare (K : Orbit G) : square (test K) (fun f => Mono f.hom) := by
  intro A B X Y i a b j hi p
  have hp (m) : IsPushout (i.hom.app m) (a.hom.app m) (b.hom.app m) (j.hom.app m) :=
    p.map (raw G m)
  have hj : Mono j.hom := (NatTrans.mono_iff_mono_app _).mpr fun m =>
    (mono_iff_injective _).mpr
      (Types.pushoutCocone_inr_injective_of_isColimit (hp m).isColimit (inj hi m))
  obtain ⟨h₁,h₂,h₃⟩ := stages K j hj
  refine ⟨h₁,h₂,h₃,⟨p.toCommSq.map (test K), ⟨evaluationJointlyReflectsColimits _ ?_⟩⟩⟩
  intro m
  exact (isColimitMapCoconePushoutCoconeEquiv (ev m) (p.toCommSq.map (test K)).w).symm
    (fixedSquare K m (inj hi m) (hp m) p.w).isColimit

private lemma diagSquare (K : Orbit G) : square (atOrbit K) (fun f => Mono f) := by
  intro A B X Y i a b j hi p
  have hj : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    intro L
    rw [NatTrans.mono_iff_mono_app]
    intro m
    exact Types.pushoutCocone_inr_mono_of_isColimit
      ((p.map (atOrbit L.unop)).map (ev m)).isColimit
  exact ⟨hj,hj,(NatTrans.mono_iff_mono_app _).mp hj _,p.map _⟩

private lemma unionInj {J : Type v} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ Type u} {c : Cocone F} (hc : IsColimit c)
    (h : ∀ {i j} (f : i ⟶ j), Function.Injective (F.map f)) (i : J) :
    Function.Injective (c.ι.app i) := by
  intro x y e
  obtain ⟨k,f,hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc x y).mp e
  exact h f hf

private lemma eqUnion (K : Orbit G) : union.{u,v} (test K) (fun f => Mono f.hom) := by
  intro J _ _ _ F c h hc
  have hu (m) := isColimitOfPreserves (raw G m) hc
  have hm (i : J) : Mono (c.ι.app i).hom :=
    (NatTrans.mono_iff_mono_app _).mpr fun m =>
      (mono_iff_injective _).mpr (unionInj (hu m) (fun f => inj (h f) m) i)
  refine ⟨fun i => stages K _ (hm i), ⟨evaluationJointlyReflectsColimits _ ?_⟩⟩
  intro m
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro z
    obtain ⟨i,x,hx⟩ := Types.jointly_surjective_of_isColimit (hu m) (z.val (base K.subgroup))
    obtain ⟨y,hy⟩ := liftMono (c.ι.app i) (inj (hm i) m) z (q := base K.subgroup) ⟨x,hx⟩
    exact ⟨i,y,hy.symm⟩
  · intro i x y e
    have he : x = y := seeInj K (c.ι.app i) (inj (hm i) m) e
    exact ⟨i,𝟙 i,by rw [he]⟩

private lemma diagUnion (K : Orbit G) : union.{u,v} (atOrbit K) (fun f => Mono f) := by
  intro J _ _ _ F c h hc
  refine ⟨?_, ⟨isColimitOfPreserves (atOrbit K) hc⟩⟩
  intro i
  have hm : Mono (c.ι.app i) := by
    rw [NatTrans.mono_iff_mono_app]
    intro L
    rw [NatTrans.mono_iff_mono_app]
    intro m
    exact (mono_iff_injective _).mpr
      (unionInj (isColimitOfPreserves (atOrbit L.unop ⋙ ev m) hc)
        (fun f => inj ((NatTrans.mono_iff_mono_app _).mp (h f) L) m) i)
  exact ⟨hm,hm,(NatTrans.mono_iff_mono_app _).mp hm _⟩

theorem preservesAttachments : preservation.{u,v} :=
  fun K => ⟨eqSquare K, eqUnion K, diagSquare K, diagUnion K⟩

/-- The fixed-coset comparison commutes with both simplicial operators and
restriction along orbit maps. -/
def cellIso : diagrams H V ≅ (Spec.Phi G).obj (orbits H V) :=
  NatIso.ofComponents (fun L =>
    NatIso.ofComponents (fun m =>
      (Equiv.ofBijective (compare H V L.unop m) (bij H V L.unop m)).toIso)
      (by intros; rfl)) (by intros; rfl)

/-- In the evaluated pushout the attaching map is literally the family of
simplicial maps indexed by arrows from the test orbit. -/
theorem fixedCellPushout (K : Orbit G) {V W : I → SSet.{u}} (f : ∀ i, V i ⟶ W i)
    (hf : ∀ i, Mono (f i)) (a : orbits H V ⟶ X) (b : orbits H W ⟶ Y) (j : X ⟶ Y)
    (p : IsPushout (attach H f) a b j) :
    IsPushout ((attachDiagram H f).app (op K))
      ((cellIso H V).hom.app (op K) ≫ (test K).map a)
      ((cellIso H W).hom.app (op K) ≫ (test K).map b)
      ((test K).map j) := by
  have h := (eqSquare K _ _ _ _ (fixedCells H f hf).1 p).2.2.2
  exact h.of_iso' ((cellIso H V).app (op K)) ((cellIso H W).app (op K))
    (Iso.refl _) (Iso.refl _) rfl (by simp) (by simp) (by simp)

end JointTopology.Homotopy.Equivariant.Simplicial.Cells
