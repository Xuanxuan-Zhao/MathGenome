import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesModulesOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesSites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules Opposite
universe u
noncomputable section
namespace GeoVolumeTwo.DesModulesOpen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {S X Y Z : Scheme.{u}}

def iter (f : X ⟶ S) (p : Y ⟶ X) (q : Y ⟶ S) (h : p ≫ f = q)
    (M : S.Modules) : (modulePullback q).obj M ≅
      (modulePullback p).obj ((modulePullback f).obj M) :=
  (Cat.Hom.toNatIso (modules.mapComp' f.op.toLoc p.op.toLoc q.op.toLoc
    (by subst q; rfl))).app M

abbrev adj (f : X ⟶ S) := pullbackPushforwardAdjunction f

/-- Restrict a direct image further along a factorization, using the pullback unit. -/
def step (f : X ⟶ S) (p : Y ⟶ X) (q : Y ⟶ S) (h : p ≫ f = q)
    (M : X.Modules) : (pushforward f).obj M ⟶ (pushforward q).obj ((modulePullback p).obj M) :=
  (pushforward f).map ((adj p).unit.app M) ≫
    (pushforwardComp p f).hom.app _ ≫ (pushforwardCongr h).hom.app _

lemma step_app (f : X ⟶ S) (p : Y ⟶ X) (M : X.Modules) (U : S.Opens) :
    (step f p _ rfl M).app U = ((adj p).unit.app M).app (f ⁻¹ᵁ U) := by
  simp only [step, Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app,
    pushforwardCongr_hom_app_app, eqToHom_refl, op_id]
  rw [((modulePullback p).obj M).presheaf.map_id]
  rfl

lemma step_assoc_app (f : X ⟶ S) (p : Y ⟶ X) (g : Z ⟶ Y) (M : X.Modules) (U : S.Opens) :
    (step f (g ≫ p) _ (Category.assoc g p f) M).app U =
    ((adj (g ≫ p)).unit.app M).app (f ⁻¹ᵁ U) := by
  simp only [step, Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app,
    pushforwardCongr_hom_app_app]
  change _ ≫ _ ≫ ((modulePullback (g ≫ p)).obj M).presheaf.map (𝟙 _) = _
  rw [((modulePullback (g ≫ p)).obj M).presheaf.map_id]
  rfl

@[reassoc]
lemma step_nat (f : X ⟶ S) (p : Y ⟶ X) (q : Y ⟶ S) (h : p ≫ f = q)
    {M N : X.Modules} (a : M ⟶ N) :
    (pushforward f).map a ≫ step f p q h N =
    step f p q h M ≫ (pushforward q).map ((modulePullback p).map a) := by
  subst q
  apply hom_ext
  intro U
  simp only [Hom.comp_app, step_app, pushforward_map_app]
  exact congrArg (fun z => z.app (f ⁻¹ᵁ U)) ((adj p).unit.naturality a)

lemma unit_iter (f : X ⟶ S) (p : Y ⟶ X) (q : Y ⟶ S) (h : p ≫ f = q)
    (M : S.Modules) :
    (adj f).unit.app M ≫ step f p q h _ =
    (adj q).unit.app M ≫ (pushforward q).map (iter f p q h M).hom := by
  subst q
  have e := unit_conjugateEquiv ((adj f).comp (adj p))
    (adj (p ≫ f)) (pullbackComp p f).inv M
  rw [conjugateEquiv_pullbackComp_inv] at e
  apply hom_ext
  intro U
  simp only [Hom.comp_app, step_app, pushforward_map_app]
  ext x
  exact congrArg (fun z => z.app U x) e

@[reassoc]
lemma step_comp (f : X ⟶ S) (p : Y ⟶ X) (q : Y ⟶ S) (h : p ≫ f = q)
    (g : Z ⟶ Y) (r : Z ⟶ S) (hr : g ≫ q = r) (k : Z ⟶ X) (hk : g ≫ p = k)
    (M : X.Modules) :
    step f p q h M ≫ step q g r hr _ =
      step f k r (by rw [← hk, Category.assoc,h,hr]) M ≫
      (pushforward r).map (iter p g k hk M).hom := by
  subst k r q
  apply hom_ext
  intro U
  simp only [Hom.comp_app, step_app, step_assoc_app, pushforward_map_app]
  ext x
  have e := congrArg (fun z => z.app (f ⁻¹ᵁ U)) (unit_iter p g _ rfl M)
  simp only [Hom.comp_app, step_app, pushforward_map_app] at e
  exact congrArg (fun z => z x) e

def ev (U : S.Opens) := toPresheaf S ⋙ (evaluation _ _).obj (op U)

instance (U : S.Opens) : PreservesLimitsOfSize.{u,u} (ev U) := by
  have : PreservesLimits ((evaluation S.Opensᵒᵖ Ab.{u}).obj (op U)) := evaluationPreservesLimits _
  exact comp_preservesLimits (toPresheaf S) ((evaluation S.Opensᵒᵖ Ab.{u}).obj (op U))

lemma iso_unit (p : Y ⟶ X) [IsOpenImmersion p] (U : X.Opens) (hu : U ≤ p.opensRange)
    (M : X.Modules) : IsIso (((adj p).unit.app M).app U) := by
  rw [show (adj p).unit.app M = _ from
    (Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction p) (adj p) M).symm,
    Hom.comp_app, restrictAdjunction_unit_app_app]
  have he : p ''ᵁ p ⁻¹ᵁ U = U := by rw [p.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hu]
  have : IsIso (homOfLE (p.image_preimage_le U)) := by
    rw [show homOfLE (p.image_preimage_le U) = eqToHom he from Subsingleton.elim _ _]
    infer_instance
  infer_instance

lemma iso_step (f : X ⟶ S) (p : Y ⟶ X) [IsOpenImmersion p] (q : Y ⟶ S)
    (h : p ≫ f = q) (U : S.Opens) (hu : f ⁻¹ᵁ U ≤ p.opensRange) (M : X.Modules) :
    IsIso ((ev U).map (step f p q h M)) := by
  subst q
  change IsIso ((step f p (p ≫ f) rfl M).app U)
  rw [step_app]
  exact iso_unit p _ hu M

variable {V : S.OpenCover.{u}} (D : modules.DescentData V.f)

abbrev localObj (i : V.I₀) : (V.X i).Modules := D.obj i
abbrev direct (i : V.I₀) := (pushforward (V.f i)).obj (localObj D i)

variable {i j k : V.I₀} {q : Y ⟶ S}

def trans (q : Y ⟶ S) (a : Y ⟶ V.X i) (b : Y ⟶ V.X j)
    (ha : a ≫ V.f i = q) (hb : b ≫ V.f j = q) :
    (modulePullback a).obj (localObj D i) ⟶ (modulePullback b).obj (localObj D j) :=
  D.hom q a b ha hb

lemma trans_pull (a : Y ⟶ V.X i) (b : Y ⟶ V.X j)
    (ha : a ≫ V.f i = q) (hb : b ≫ V.f j = q)
    (g : Z ⟶ Y) (r : Z ⟶ S) (hr : g ≫ q = r)
    (c : Z ⟶ V.X i) (d : Z ⟶ V.X j) (hc : g ≫ a = c) (hd : g ≫ b = d) :
    (iter a g c hc (localObj D i)).hom ≫ (modulePullback g).map (trans D q a b ha hb) =
    trans D r c d (by rw [← hc,Category.assoc,ha,hr]) (by rw [← hd,Category.assoc,hb,hr]) ≫
      (iter b g d hd (localObj D j)).hom := by
  rw [← Iso.comp_inv_eq]
  subst c d
  exact D.pullHom_hom g q r hr a b ha hb _ _ rfl rfl

abbrev leg (q : Y ⟶ S) (a : Y ⟶ V.X i) (ha : a ≫ V.f i = q) :=
  step (V.f i) a q ha (localObj D i)

abbrev changeMap (q : Y ⟶ S) (a : Y ⟶ V.X i) (b : Y ⟶ V.X j)
    (ha : a ≫ V.f i = q) (hb : b ≫ V.f j = q) :=
  (pushforward q).map (trans D q a b ha hb)

section
variable {C : Type (u+1)} [Category.{u} C] (E : S.Modules ⥤ C) {T : C}

/-- Agreement after transport on a test scheme. We use both the identity
functor and evaluation of sections for E. -/
def Match (x : T ⟶ E.obj (direct D i)) (y : T ⟶ E.obj (direct D j))
    (q : Y ⟶ S) (a : Y ⟶ V.X i) (b : Y ⟶ V.X j)
    (ha : a ≫ V.f i = q) (hb : b ≫ V.f j = q) : Prop :=
  x ≫ E.map (leg D q a ha) ≫ E.map (changeMap D q a b ha hb) =
  y ≫ E.map (leg D q b hb)

lemma refine_match {x : T ⟶ E.obj (direct D i)} {y : T ⟶ E.obj (direct D j)}
    {a : Y ⟶ V.X i} {b : Y ⟶ V.X j}
    {ha : a ≫ V.f i = q} {hb : b ≫ V.f j = q} (m : Match D E x y q a b ha hb)
    (g : Z ⟶ Y) (r : Z ⟶ S) (hr : g ≫ q = r)
    (c : Z ⟶ V.X i) (d : Z ⟶ V.X j) (hc : g ≫ a = c) (hd : g ≫ b = d) :
    Match D E x y r c d (by rw [← hc,Category.assoc,ha,hr]) (by rw [← hd,Category.assoc,hb,hr]) := by
  have e := congrArg (fun z => z ≫ E.map (step q g r hr ((modulePullback b).obj (localObj D j)))) m
  dsimp only [leg, changeMap] at e
  simp only [Category.assoc, ← E.map_comp] at e
  rw [step_nat, step_comp_assoc _ _ _ ha _ _ hr c hc, step_comp _ _ _ hb _ _ hr d hd,
    ← Functor.map_comp, trans_pull D a b ha hb g r hr c d hc hd, Functor.map_comp] at e
  unfold Match leg changeMap
  rw [← cancel_mono (E.map ((pushforward r).map (iter b g d hd (localObj D j)).hom))]
  simp only [Functor.map_comp, Category.assoc] at e ⊢
  exact e
end

abbrev first (V : S.OpenCover.{u}) (i j : V.I₀) := pullback.fst (V.f i) (V.f j)
abbrev second (V : S.OpenCover.{u}) (i j : V.I₀) := pullback.snd (V.f i) (V.f j)
abbrev base (V : S.OpenCover.{u}) (i j : V.I₀) := second V i j ≫ V.f j
lemma cond (V : S.OpenCover.{u}) (i j : V.I₀) : first V i j ≫ V.f i = base V i j :=
  pullback.condition

/-- The two maps to each overlap take values in the second module there. -/
def diagram : MulticospanIndex (.prod V.I₀) S.Modules where
  left := direct D
  right ij := (pushforward (base V ij.1 ij.2)).obj
    ((modulePullback (second V ij.1 ij.2)).obj (localObj D ij.2))
  fst ij := leg D _ (first V ij.1 ij.2) (cond V _ _) ≫
    changeMap D _ (first V ij.1 ij.2) (second V ij.1 ij.2) (cond V _ _) rfl
  snd ij := leg D _ (second V ij.1 ij.2) rfl

abbrev glued : S.Modules := multiequalizer (diagram D)
abbrev proj (i : V.I₀) : glued D ⟶ direct D i := Multiequalizer.ι (diagram D) i

section
variable {C : Type (u+1)} [Category.{u} C] (E : S.Modules ⥤ C) {T : C}

def Pair (x : T ⟶ E.obj (direct D i)) (y : T ⟶ E.obj (direct D j)) : Prop :=
  Match D E x y (base V i j) (first V i j) (second V i j) (cond V i j) rfl

lemma pair_all {x : T ⟶ E.obj (direct D i)} {y : T ⟶ E.obj (direct D j)}
    (m : Pair D E x y) (q : Y ⟶ S) (a : Y ⟶ V.X i) (b : Y ⟶ V.X j)
    (ha : a ≫ V.f i = q) (hb : b ≫ V.f j = q) :
    Match D E x y q a b ha hb := by
  let g := pullback.lift a b (ha.trans hb.symm)
  exact refine_match D E m g q (by simp [base,second,g,hb]) a b
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

lemma pair_proj (i j : V.I₀) : Pair D E (E.map (proj D i)) (E.map (proj D j)) := by
  unfold Pair Match
  rw [← E.map_comp, ← E.map_comp, ← E.map_comp]
  exact congrArg E.map (Multiequalizer.condition (diagram D) (i,j))

lemma match_trans {x : T ⟶ E.obj (direct D i)} {y : T ⟶ E.obj (direct D j)}
    {z : T ⟶ E.obj (direct D k)} {a : Y ⟶ V.X i} {b : Y ⟶ V.X j} {c : Y ⟶ V.X k}
    {ha : a ≫ V.f i = q} {hb : b ≫ V.f j = q} {hc : c ≫ V.f k = q}
    (m : Match D E x y q a b ha hb) (n : Match D E x z q a c ha hc) :
    Match D E y z q b c hb hc := by
  have e : trans D q a b ha hb ≫ trans D q b c hb hc = trans D q a c ha hc :=
    D.hom_comp q a b c ha hb hc
  unfold Match at *
  rw [← Category.assoc, ← m, Category.assoc, Category.assoc, ← E.map_comp]
  unfold changeMap at *
  rw [← (pushforward q).map_comp, e]
  exact n
end

section
variable {U : S.Opens} (hu : U ≤ (V.f i).opensRange)
include hu

lemma detect_match {T : Ab.{u}} {x : T ⟶ (ev U).obj (direct D j)}
    {y : T ⟶ (ev U).obj (direct D k)}
    {a : Y ⟶ V.X j} {b : Y ⟶ V.X k}
    {ha : a ≫ V.f j = q} {hb : b ≫ V.f k = q}
    (g : Z ⟶ Y) [IsOpenImmersion g] (hg : g.opensRange = q ⁻¹ᵁ (V.f i).opensRange)
    (m : Match D (ev U) x y (g ≫ q) (g ≫ a) (g ≫ b)
      (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb])) :
    Match D (ev U) x y q a b ha hb := by
  have := iso_step q g _ rfl U (by rw [hg]; exact fun _ h => hu h)
    ((modulePullback b).obj (localObj D k))
  unfold Match leg changeMap at *
  rw [← cancel_mono ((ev U).map (step q g _ rfl ((modulePullback b).obj (localObj D k))))]
  simp only [Category.assoc, ← (ev U).map_comp]
  rw [step_nat, step_comp_assoc _ _ _ ha _ _ rfl _ rfl, step_comp _ _ _ hb _ _ rfl _ rfl,
    ← Functor.map_comp, trans_pull D a b ha hb g _ rfl _ _ rfl rfl, Functor.map_comp]
  have e := congrArg (fun z => z ≫ (ev U).map
    ((pushforward (g ≫ q)).map (iter b g _ rfl (localObj D k)).hom)) m
  simp only [Functor.map_comp, Category.assoc] at e ⊢
  exact e

/-- Over an open inside chart i, agreement with i implies pairwise agreement.
The extra pullback by chart i induces an isomorphism on these sections. -/
lemma pair_trans {T : Ab.{u}} {x : T ⟶ (ev U).obj (direct D i)}
    {y : T ⟶ (ev U).obj (direct D j)} {z : T ⟶ (ev U).obj (direct D k)}
    (m : Pair D (ev U) x y) (n : Pair D (ev U) x z) : Pair D (ev U) y z := by
  let p := base V j k
  let g := pullback.snd (V.f i) p
  let a := pullback.fst (V.f i) p
  have ha : a ≫ V.f i = g ≫ p := pullback.condition
  unfold Pair
  apply detect_match D hu g (Scheme.Hom.opensRange_pullbackSnd _ _)
  exact match_trans D (ev U)
    (pair_all D _ m _ a _ ha (by rw [Category.assoc,cond]))
    (pair_all D _ n _ a _ ha rfl)

lemma second_iso (j : V.I₀) :
    IsIso ((ev U).map (leg D (base V i j) (second V i j) rfl)) := by
  apply iso_step
  exact (show V.f j ⁻¹ᵁ U ≤ (pullback.snd (V.f i) (V.f j)).opensRange by
    rw [Scheme.Hom.opensRange_pullbackSnd]
    exact fun _ h => hu h)

lemma extend_pair {T : Ab.{u}} (x : T ⟶ (ev U).obj (direct D i)) (j : V.I₀) :
    ∃ y : T ⟶ (ev U).obj (direct D j), Pair D (ev U) x y := by
  have := second_iso D hu j
  unfold Pair Match
  refine ⟨(x ≫ (ev U).map (leg D _ (first V i j) (cond V i j)) ≫
    (ev U).map (changeMap D _ (first V i j) (second V i j) (cond V i j) rfl)) ≫
    inv ((ev U).map (leg D (base V i j) (second V i j) rfl)), ?_⟩
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

lemma pair_unique {T : Ab.{u}} {x : T ⟶ (ev U).obj (direct D i)}
    {y z : T ⟶ (ev U).obj (direct D j)} (m : Pair D (ev U) x y)
    (n : Pair D (ev U) x z) : y = z := by
  have := second_iso D hu j
  exact (cancel_mono ((ev U).map (leg D (base V i j) (second V i j) rfl))).mp
    (Eq.trans (Eq.symm m) n)

omit hu in
lemma pair_refl {T : Ab.{u}} (x : T ⟶ (ev U).obj (direct D i)) :
    Pair D (ev U) x x := by
  suffices ∀ {Y : Scheme.{u}} (a b : Y ⟶ V.X i) (q : Y ⟶ S) (ha : a ≫ V.f i = q) (hb : b ≫ V.f i = q),
      Match D (ev U) x x q a b ha hb from this _ _ _ (cond V i i) rfl
  intro Y a b q ha hb
  have h : a = b := (cancel_mono (V.f i)).mp (ha.trans hb.symm)
  subst b
  have e : trans D q a a ha ha = 𝟙 _ := D.hom_self q a ha
  unfold Match changeMap
  rw [e, (pushforward q).map_id, (ev U).map_id, Category.comp_id]

/-- A section on the distinguished chart extends uniquely to a matching family.
Compare Stacks Project, Tag 00AK, Lemmas 6.33.2 and 6.33.3. -/
lemma proj_iso : IsIso ((ev U).map (proj D i)) := by
  choose y hy using extend_pair D hu (𝟙 ((ev U).obj (direct D i)))
  have h : ∀ jk : V.I₀ × V.I₀, y jk.1 ≫ (ev U).map ((diagram D).fst jk) =
      y jk.2 ≫ (ev U).map ((diagram D).snd jk) := by
    rintro ⟨j,k⟩
    have e := pair_trans D hu (hy j) (hy k)
    unfold Pair Match at e
    rw [← Functor.map_comp] at e
    exact e
  let L := Multifork.isLimitMapOfPreserves (Multiequalizer.multifork (diagram D))
    (ev U) (limit.isLimit _)
  let t := Multifork.IsLimit.lift L y h
  have ht (j : V.I₀) : t ≫ (ev U).map (proj D j) = y j := Multifork.IsLimit.fac L y h j
  refine ⟨t, ?_, (ht i).trans (pair_unique D hu (hy i) (pair_refl D _))⟩
  apply Multifork.IsLimit.hom_ext L
  intro j
  change _ ≫ (ev U).map (proj D j) = 𝟙 _ ≫ (ev U).map (proj D j)
  rw [Category.id_comp, Category.assoc, ht]
  apply pair_unique D hu _ (pair_proj D _ i j)
  have e := hy j
  unfold Pair Match at *
  rw [Category.assoc, ← e, Category.id_comp]
end

def localMap (i : V.I₀) : (modulePullback (V.f i)).obj (glued D) ⟶ localObj D i :=
  ((adj (V.f i)).homEquiv _ _).symm (proj D i)

lemma proj_eq (i : V.I₀) :
    proj D i = (adj (V.f i)).unit.app (glued D) ≫ (pushforward (V.f i)).map (localMap D i) :=
  ((adj (V.f i)).homEquiv _ _ |>.apply_symm_apply (proj D i)).symm

instance localMap_iso (i : V.I₀) : IsIso (localMap D i) := by
  apply Hom.isIso_iff_isIso_app.mpr
  intro U
  let W := V.f i ''ᵁ U
  have h : W ≤ (V.f i).opensRange := (V.f i).image_le_opensRange U
  have e : IsIso ((proj D i).app W) := proj_iso D h
  rw [proj_eq, Hom.comp_app, pushforward_map_app] at e
  have := iso_unit (V.f i) W h (glued D)
  have a := IsIso.of_isIso_comp_left (((adj (V.f i)).unit.app (glued D)).app W)
    ((localMap D i).app (V.f i ⁻¹ᵁ W))
  exact (congrArg (fun B => IsIso ((localMap D i).app B)) ((V.f i).preimage_image_eq U)).mp a

lemma proj_leg (a : Y ⟶ V.X i) (ha : a ≫ V.f i = q) :
    proj D i ≫ leg D q a ha = (adj q).homEquiv _ _
      ((iter (V.f i) a q ha (glued D)).hom ≫ (modulePullback a).map (localMap D i)) := by
  unfold leg
  rw [proj_eq, Category.assoc, step_nat, ← Category.assoc, unit_iter, Adjunction.homEquiv_unit,
    Functor.map_comp, Category.assoc]

lemma compatible (q : Y ⟶ S) (a : Y ⟶ V.X i) (b : Y ⟶ V.X j)
    (ha : a ≫ V.f i = q) (hb : b ≫ V.f j = q) :
    (modulePullback a).map (localMap D i) ≫ trans D q a b ha hb =
      (iter (V.f i) a q ha (glued D)).inv ≫ (iter (V.f j) b q hb (glued D)).hom ≫
      (modulePullback b).map (localMap D j) := by
  have e : proj D i ≫ leg D q a ha ≫ changeMap D q a b ha hb = proj D j ≫ leg D q b hb :=
    pair_all D (𝟭 _) (pair_proj D _ i j) q a b ha hb
  rw [← Category.assoc, proj_leg, proj_leg] at e
  apply (Iso.eq_inv_comp (iter (V.f i) a q ha (glued D))).mpr
  apply ((adj q).homEquiv _ _).injective
  unfold changeMap at e
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc] at e ⊢
  exact e

def localIso (i : V.I₀) : (modulePullback (V.f i)).obj (glued D) ≅ localObj D i :=
  asIso (localMap D i)

def comparison : (modules.toDescentData V.f).obj (glued D) ≅ D := by
  refine Pseudofunctor.DescentData.isoMk (fun i => localIso D i) ?_
  intro Y q i j a b ha hb
  have e := compatible D q a b ha hb
  exact e.trans (Category.assoc (iter (V.f i) a q ha (glued D)).inv
    (iter (V.f j) b q hb (glued D)).hom ((modulePullback b).map (localMap D j))).symm

lemma qc_glued (h : ∀ i, IsQuasicoherent (D.obj i)) : IsQuasicoherent (glued D) := by
  have aux (x : S) : ∃ (i : V.I₀) (U : S.Opens), IsAffineOpen U ∧
      x ∈ U ∧ U ≤ (V.f i).opensRange := by
    obtain ⟨i,y,rfl⟩ := V.exists_eq x
    obtain ⟨U,hU,hx,le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
      (show V.f i y ∈ (V.f i).opensRange from ⟨y,rfl⟩)
    exact ⟨i,U,hU,hx,le⟩
  choose i U hU hx le using aux
  apply (QCoh.coordinates.{u}.2.2 S (glued D)).1.mpr
  refine ⟨S,U,top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx x⟩,hU,?_⟩
  intro x
  let f := V.f (i x)
  let g := (hU x).fromSpec
  have hg : Set.range g ⊆ Set.range f := by
    rw [show Set.range g = _ from (hU x).range_fromSpec]
    exact le x
  let a := IsOpenImmersion.lift f g hg
  have ha : a ≫ f = g := IsOpenImmersion.lift_fac _ _ _
  have : (localObj D (i x)).IsQuasicoherent := h _
  let e := (restrictFunctorIsoPullback g).app (glued D) ≪≫ iter f a g ha (glued D) ≪≫
    (modulePullback a).mapIso (asIso (localMap D (i x))) ≪≫
    (restrictFunctorIsoPullback a).symm.app (localObj D (i x))
  have H : ((glued D).restrict g).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(S, U x)).ringCatSheaf).prop_of_iso e.symm
      (Scheme.Modules.isQuasicoherent_restrictFunctor a (localObj D (i x)))
  exact isIso_fromTildeΓ_iff.mp ((isQuasicoherent_iff_isIso_fromTildeΓ _).mp H)

theorem effective : Specs.GeoVolumeTwo.DesModulesOpen.effective.{u} := by
  intro S V D h
  exact ⟨glued D, qc_glued D h, ⟨comparison D⟩⟩

end GeoVolumeTwo.DesModulesOpen
