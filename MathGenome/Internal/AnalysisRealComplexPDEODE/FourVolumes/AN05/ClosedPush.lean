import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ClosedPush
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Resolution
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OPERATIONS
import Mathlib.Topology.LocalAtTarget

noncomputable section
open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Opposite TopCat.Presheaf
universe u
namespace FourVolumes.AN05.ClosedPush
open Godement
variable {X Y : TopCat.{u}} {f : X ⟶ Y}
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

abbrev pre (f : X ⟶ Y) (U : Opens Y) := (Opens.map f).obj U
lemma cut (hf : IsClosedEmbedding f) {U : Opens Y} (V : Opens X) (h : V ≤ pre f U) :
    ∃ W : Opens Y, W ≤ U ∧ pre f W = V := by
  obtain ⟨T,t,e⟩ := hf.isInducing.isOpen_iff.mp V.isOpen
  refine ⟨⟨T,t⟩ ⊓ U,inf_le_right,?_⟩
  apply Opens.ext
  change (f ⁻¹' T) ∩ (pre f U : Set X) = _
  rw [e,Set.inter_eq_self_of_subset_left h]

lemma away (hf : IsClosedEmbedding f) {y : Y} (hy : y ∉ Set.range f)
    {U : Opens Y} (hu : y ∈ U) :
    ∃ W : Opens Y, W ≤ U ∧ y ∈ W ∧ ∀ x : X, x ∉ pre f W :=
  ⟨U ⊓ ⟨_,hf.isClosed_range.isOpen_compl⟩,inf_le_left,⟨hu,hy⟩,
    fun x hx => hx.2 ⟨x,rfl⟩⟩

lemma emptyEq (A : AbSheaf X) (V : Opens X) (hv : ∀ x : X, x ∉ V)
    (s t : A.obj.obj (op V)) : s = t := by
  apply section_ext A
  exact fun x hx => (hv x hx).elim

theorem exactPush : exactType.{u} := by
  intro X Y f hf S hs
  have hm := hs.mono_f
  refine ShortComplex.ShortExact.mk'
    (hs.exact.map_of_mono_of_preservesKernel (push f) hm (by infer_instance))
    ((push f).map_mono S.f) ?_
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (isLocallySurjective_iff _).mpr
  intro U t y hy
  by_cases h : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := h
    obtain ⟨V,k,⟨s,e⟩,hx⟩ := (isLocallySurjective_iff _).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi S.g).mpr hs.epi_g) (pre f U) t x hy
    obtain ⟨W,l,rfl⟩ := cut hf V k
    exact ⟨W,l,⟨s,e⟩,hx⟩
  · obtain ⟨W,l,hw,a⟩ := away hf h hy
    exact ⟨W,l,⟨0,emptyEq S.X₃ _ a _ _⟩,hw⟩

def pushed (hf : IsClosedEmbedding f) (R : ExactResolution X) : ExactResolution Y where
  K := ((push f).mapHomologicalComplex (ComplexShape.up ℕ)).obj R.K
  Z n := (push f).obj (R.Z n)
  i n := (push f).map (R.i n)
  p n := (push f).map (R.p n)
  w n := by rw [← Functor.map_comp,R.w,Functor.map_zero]
  short n := exactPush f hf (R.row n) (R.short n)
  d n := by
    change (push f).map (R.K.d n (n+1)) = _
    rw [R.d,Functor.map_comp]

lemma flabbyPush (f : X ⟶ Y) (A : AbSheaf X) (h : flabby A) :
    flabby (directImage f A) :=
  fun _ _ k => h ((Opens.map f).monotone k)

theorem cohomology : cohomologyType.{u} := by
  intro X Y f hf A n
  let R := ExactResolution.godement A
  have good : (pushed hf R).Good := by
    intro m
    apply flabbyAcyclic
    exact flabbyPush f _ (flabby_C (R.Z m))
  exact ⟨(ExactResolution.resolutionRule Y n).choose (pushed hf R) good⟩

section Base
variable (K : Set Y) (A : AbSheaf X)

def adj (K : Set Y) :=
  (pullbackPushforwardAdjunction AddCommGrpCat.{u} (inclusion K)).comp
    (sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of K)) AddCommGrpCat.{u})

def unitMap (K : Set Y) (B : AbSheaf Y) :
    B.obj ⟶ (directImage (inclusion K) (inverseImage K B)).obj :=
  (adj K).unit.app B.obj

lemma unitGerm (K : Set Y) (B : AbSheaf Y) (U : Opens Y) (x : TopCat.of K) (hx : x.val ∈ U) :
    B.presheaf.germ U x.val hx ≫ (inverseImageStalk K B x).hom =
      (unitMap K B).app (op U) ≫ (inverseImage K B).presheaf.germ (pre (inclusion K) U) x hx := by
  let i := inclusion K
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of K))
    ((pullback AddCommGrpCat i).obj B.obj)
  change B.presheaf.germ U (i x) hx ≫ stalkPullbackHom AddCommGrpCat i B.obj x ≫
    (stalkFunctor AddCommGrpCat x).map η = _
  erw [germ_stalkPullbackHom_assoc AddCommGrpCat i B.obj x U hx, stalkFunctor_map_germ _ x _ η]
  exact (Category.assoc _ _ _).symm

def baseMap (f : X ⟶ Y) (K : Set Y) (A : AbSheaf X) :
    inverseImage K (directImage f A) ⟶ directImage (overSet f K) (inverseImage (f ⁻¹' K) A) :=
  ((adj K).homEquiv (directImage f A).obj
    (directImage (overSet f K) (inverseImage (f ⁻¹' K) A))).symm
      ((pushforward AddCommGrpCat f).map (unitMap (f ⁻¹' K) A))

lemma baseApp (f : X ⟶ Y) (U : Opens Y) :
    (unitMap K (directImage f A)).app (op U) ≫
      (baseMap f K A).hom.app (op (pre (inclusion K) U)) =
      (unitMap (f ⁻¹' K) A).app (op (pre f U)) := by
  exact congrArg (fun g => g.app (op U))
    (((adj K).homEquiv (directImage f A).obj
      (directImage (overSet f K) (inverseImage (f ⁻¹' K) A))).apply_symm_apply
      ((pushforward AddCommGrpCat f).map (unitMap (f ⁻¹' K) A)))

lemma outside (hf : IsClosedEmbedding f) (y : Y) (hy : y ∉ Set.range f) :
    IsZero ((directImage f A).presheaf.stalk y) := by
  rw [IsZero.iff_id_eq_zero]
  apply AddCommGrpCat.ext
  intro t
  obtain ⟨U,h,s,rfl⟩ := exists_germ_eq (directImage f A).obj t
  obtain ⟨W,k,hw,a⟩ := away hf hy h
  have e : (directImage f A).obj.map (homOfLE k).op s = 0 := emptyEq A _ a _ _
  change (directImage f A).presheaf.germ U y h s = 0
  rw [← germ_res_apply _ (homOfLE k) y hw s,e]
  exact map_zero (germ (directImage f A).obj W y hw).hom

lemma baseSquare (f : X ⟶ Y) (x : TopCat.of (f ⁻¹' K)) :
    (inverseImageStalk K (directImage f A) (overSet f K x)).hom ≫
      (stalkFunctor AddCommGrpCat (overSet f K x)).map (baseMap f K A).hom ≫
      stalkPushforward AddCommGrpCat (overSet f K) (inverseImage (f ⁻¹' K) A).obj x =
    stalkPushforward AddCommGrpCat f A.obj x.val ≫
      (inverseImageStalk (f ⁻¹' K) A x).hom := by
  apply stalk_hom_ext
  intro U h
  erw [← Category.assoc, unitGerm K (directImage f A) U (overSet f K x) h,
    Category.assoc, ← Category.assoc _ ((stalkFunctor _ _).map _),
    stalkFunctor_map_germ, Category.assoc ((baseMap f K A).hom.app _),
    stalkPushforward_germ AddCommGrpCat (overSet f K) _ _ x h,
    ← Category.assoc (unitMap K (directImage f A) |>.app (op U)),baseApp,
    ← Category.assoc (germ (directImage f A).obj U _ h),
    stalkPushforward_germ AddCommGrpCat f A.obj U x.val h,unitGerm (f ⁻¹' K) A (pre f U) x h]
  rfl

lemma squareIso {B C D E : AddCommGrpCat.{u}} {a : B ⟶ C} {b : C ⟶ D} {c : D ⟶ E}
    {d : B ⟶ E} (e : a ≫ b ≫ c = d) (ha : IsIso a) (hc : IsIso c) (hd : IsIso d) : IsIso b := by
  have h := IsIso.of_isIso_fac_left e
  exact IsIso.of_isIso_comp_right b c

theorem compact : compactType.{u} := by
  intro X Y f hf K A
  have hk : IsClosedEmbedding (overSet f K) := hf.restrictPreimage K
  have iso : IsIso (baseMap f K A) := by
    apply (isIso_iff_stalkFunctor_map_iso _).mpr
    intro y
    by_cases h : y ∈ Set.range (overSet f K)
    · obtain ⟨x,rfl⟩ := h
      apply squareIso (baseSquare K A f x) (by infer_instance)
      · exact stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat
          hk.isInducing (inverseImage (f ⁻¹' K) A).obj x
      · have ha : IsIso (stalkPushforward AddCommGrpCat f A.obj x.val) :=
          stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat hf.isInducing A.obj x.val
        exact (asIso (stalkPushforward AddCommGrpCat f A.obj x.val) ≪≫
          inverseImageStalk (f ⁻¹' K) A x).isIso_hom
    · have n : y.val ∉ Set.range f := by
        rintro ⟨x,hx⟩
        exact h ⟨⟨x,show f x ∈ K from hx.symm ▸ y.property⟩,Subtype.ext hx⟩
      have a := (outside A hf y.val n).of_iso (inverseImageStalk K (directImage f A) y).symm
      have b := outside (inverseImage (f ⁻¹' K) A) hk y h
      exact ⟨0, (a.eq_of_src _ _), (b.eq_of_src _ _)⟩
  exact ⟨hk,⟨asIso (baseMap f K A)⟩,fun n => ⟨(H _ n).mapIso (asIso (baseMap f K A)) ≪≫
    (cohomology _ hk _ n).some⟩⟩
end Base
open Operations
section
variable {R Q : Rings Y} {J : Modules R} {n m p : ℕ} {U V W : Opens Y}

def red (q : R ⟶ Q) (a : Vec R U n) : Vec Q U n := fun j => reduce q U (a j)

lemma redRes (q : R ⟶ Q) (a : Vec R U n) (h : V ≤ U) :
    red q (restrictTuple R h a) = restrictTuple Q h (red q a) :=
  funext fun i => reduceRes q h (a i)

lemma redLift (q : R ⟶ Q) (hq : IsLocallySurjective q.hom)
    (s : Fin m → Vec Q U n) {x : Y} (hx : x ∈ U) :
    ∃ V : Opens Y, ∃ h : V ≤ U, x ∈ V ∧ ∃ t : Fin m → Vec R V n,
      ∀ i, red q (t i) = restrictTuple Q h (s i) := by
  apply common hx (fun V => Vec R V n)
    (fun i V h a => red q a = restrictTuple Q h (s i))
  · intro i V h a ha W k
    exact ⟨restrictTuple R k a,by rw [redRes,ha,rt]⟩
  · intro i
    obtain ⟨V,h,a,b,e⟩ := reduceLifts q hq (s i) x hx
    exact ⟨V,h,a,b,funext e⟩

def diagCols (s : Vec R U m) (n : ℕ) : Fin (n*m) → Vec R U n :=
  fun k j => if (finProdFinEquiv.symm k).1 = j then s (finProdFinEquiv.symm k).2 else 0

lemma diagMix (s : Vec R U m) (h : V ≤ U) (b : Fin n → Vec R V m) :
    mix (diagCols s n) h (fun k => b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      fun i => familyMap (reg R) s h (b i) := by
  funext j
  rw [coord]
  change (∑ k : Fin (n*m), b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 *
    (rs R h (diagCols s n k j) : Scalars R V)) = ∑ i, b j i * (rs R h (s i) : Scalars R V)
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [diagCols,rs,apply_ite,Finset.sum_ite_irrel]

lemma idealMix (i : J ⟶ reg R) (q : R ⟶ Q) (hq : ringQuotient J i q)
    {s : Fin m → Sections J U} (g : generates J s) (h : V ≤ U)
    (a : Vec R V n) (ha : red q a = 0) (x : Y) (hx : x ∈ V) :
    ∃ W : Opens Y, ∃ k : W ≤ V, x ∈ W ∧ ∃ b,
      mix (diagCols (fun j => act i U (s j)) n) (k.trans h) b = restrictTuple R k a := by
  choose t ht using fun j => (hq.2.2 _ (a j)).mp (congrFun ha j)
  obtain ⟨W,k,hw,b,hb⟩ := express g t h x hx
  refine ⟨W,k,hw,fun k => b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,?_⟩
  erw [diagMix (R := R) (fun j => act i U (s j)) (k.trans h) b]
  funext j
  change familyMap (reg R) _ _ _ = restrict (reg R) k (a j)
  rw [← amap i s,hb,nat]
  exact congrArg (restrict (reg R) k) (ht j)

abbrev changeRing (q : R ⟶ Q) (F : Modules Q) : Modules R :=
  (SheafOfModules.pushforward (F := 𝟭 (Opens Y)) (R := Q) (S := R) q).obj F

lemma evalRed (q : R ⟶ Q) (F : Modules Q) (s : Fin n → Sections F U) (h : V ≤ U)
    (a : Vec R V n) :
    familyMap (changeRing q F) s h a = familyMap F s h (red q a) := rfl

/-- Lift relations for an arbitrary finite family. After subtracting a
combination of the lifted columns, each coordinate belongs to the ideal,
so the diagonal columns generate the remaining relations locally. -/
lemma scalarCoherent (i : J ⟶ reg R) (q : R ⟶ Q) (hq : ringQuotient J i q)
    (fg : locallyFG J) (F : Modules Q) (c : coherent F) : coherent (changeRing q F) := by
  constructor
  · intro x
    obtain ⟨U,hx,n,s,g⟩ := c.1 x
    refine ⟨U,hx,n,s,?_⟩
    intro V h t y hy
    obtain ⟨W,k,hw,a,e⟩ := g V h t y hy
    obtain ⟨T,l,ht,b,hb⟩ := reduceLifts q hq.2.1 a y hw
    have eb : red q b = restrictTuple Q l a := funext hb
    refine ⟨T,l.trans k,ht,b,?_⟩
    rw [evalRed,eb,← familyMap_restrict F s (k.trans h) l,e,rr (F := F) k l t]
    rfl
  intro U n s x hx
  change Fin n → Sections F U at s
  obtain ⟨V,h,hv,m,r,hr⟩ := c.2 U n s x hx
  obtain ⟨W,k,hw,t,ht⟩ := redLift q hq.2.1 (fun j => (r j).val) hv
  obtain ⟨D,hd,p,d,gd⟩ := fg x
  let E := W ⊓ D
  have l : E ≤ W := inf_le_left
  have o : E ≤ D := inf_le_right
  let b := fun j => restrictTuple R l (t j)
  let v := fun j => restrict J o (d j)
  let z : Fin (n*p) → Vec R E n := diagCols (fun j => act i E (v j)) n
  have rb (j) : red q (b j) = restrictTuple Q (l.trans k) (r j).val := by
    unfold b
    rw [redRes,ht,rt]
  have rz' (j) : red q (z j) = 0 := by
    funext a
    change reduce q E (if (finProdFinEquiv.symm j).1 = a then act i E (v (finProdFinEquiv.symm j).2) else (0 : Scalars R E)) = 0
    by_cases h : (finProdFinEquiv.symm j).1 = a
    · erw [ite_eq_left h]
      exact (hq.2.2 E _).mpr ⟨v (finProdFinEquiv.symm j).2,rfl⟩
    · erw [ite_eq_right h]
      exact map_zero _
  have sound (j) : familyMap (changeRing q F) s (l.trans (k.trans h))
      (Fin.append b z j) = 0 := by
    rw [evalRed]
    cases j using Fin.addCases with
    | left j =>
      rw [Fin.append_left,rb]
      exact relations_restrict F s h (l.trans k) _ (r j).property
    | right j => rw [Fin.append_right,rz',map_zero]; rfl
  refine ⟨E,l.trans (k.trans h),⟨hw,hd⟩,_,fun j => ⟨_,sound j⟩,?_⟩
  intro T a u y hy
  have eu : familyMap F s (a.trans (l.trans (k.trans h))) (red q u.val) = 0 := u.property
  obtain ⟨L,w,hl,α,hα⟩ := hr T (a.trans (l.trans k)) ⟨_,eu⟩ y hy
  obtain ⟨M,j,hm,β,hβ⟩ := reduceLifts q hq.2.1 α y hl
  have eb : red q β = restrictTuple Q j α := funext hβ
  let δ := restrictTuple R (j.trans w) u.val - mix b (j.trans (w.trans a)) β
  have ed : red q δ = 0 := by
    have ea : mix (fun j => (r j).val) (w.trans (a.trans (l.trans k))) α =
        restrictTuple Q w (red q u.val) := hα
    have e : red q (mix b (j.trans (w.trans a)) β) =
        mix (fun i => red q (b i)) (j.trans (w.trans a)) (red q β) :=
      (reduceMix q b _ β).symm
    rw [funext rb,eb,mixShrink (fun j => (r j).val) (l.trans k) (j.trans (w.trans a)),← mixRes (fun j => (r j).val) (w.trans (a.trans (l.trans k))) j,ea,rt] at e
    refine Eq.trans ?_ (sub_eq_zero.mpr ((redRes q _ _).trans e.symm))
    funext a
    exact map_sub (reduce q M) _ _
  obtain ⟨N,g,hn,γ,hγ⟩ := idealMix i q hq (smaller gd o) (j.trans (w.trans a)) δ ed y hm
  refine ⟨N,g.trans (j.trans w),hn,Fin.append (restrictTuple R g β) γ,?_⟩
  change mix (Fin.append b z) _ _ = _
  rw [splitMix]
  simp only [Fin.append_left,Fin.append_right]
  rw [← mixRes b (j.trans (w.trans a)) g,hγ,← rt u.val (j.trans w) g]
  funext a
  exact (map_add (R.obj.map (homOfLE g).op).hom _ _).symm.trans
    (congrArg (R.obj.map (homOfLE g).op) (add_sub_cancel _ _))
end

section
variable {Q : Rings X}
abbrev imageRing (f : X ⟶ Y) (Q : Rings X) : Rings Y := directImage f Q
abbrev same (f : X ⟶ Y) (F : Modules Q) :=
  (modules f (Q := Q) (R := imageRing f Q) (𝟙 (imageRing f Q))).obj F

lemma topCoherent (hf : IsClosedEmbedding f) (F : Modules Q) (c : coherent F) :
    coherent (same f F) := by
  constructor
  · intro y
    by_cases h : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨V,hx,n,s,g⟩ := c.1 x
      obtain ⟨U,_,rfl⟩ := cut hf (U := ⊤) V (fun _ _ => trivial)
      refine ⟨U,hx,n,s,?_⟩
      intro W k t z hz
      by_cases a : z ∈ Set.range f
      · obtain ⟨p,rfl⟩ := a
        obtain ⟨T,l,ht,b,e⟩ := g (pre f W) ((Opens.map f).monotone k) t p hz
        obtain ⟨L,u,rfl⟩ := cut hf T l
        exact ⟨L,u,ht,b,e⟩
      · obtain ⟨L,u,hl,b⟩ := away hf a hz
        exact ⟨L,u,hl,0,emptyEq (underlying F) _ b _ _⟩
    · obtain ⟨U,_,hu,a⟩ := away hf h (U := ⊤) trivial
      refine ⟨U,hu,0,Fin.elim0,?_⟩
      intro W k t z hz
      exact ⟨W,le_rfl,hz,0,emptyEq (underlying F) (pre f W)
        (fun x hx => a x (k hx)) _ _⟩
  intro U n s y hy
  by_cases h : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := h
    obtain ⟨V,k,hv,m,r,g⟩ := c.2 (pre f U) n s x hy
    obtain ⟨W,l,rfl⟩ := cut hf V k
    refine ⟨W,l,hv,m,r,?_⟩
    intro T a b z hz
    by_cases e : z ∈ Set.range f
    · obtain ⟨p,rfl⟩ := e
      obtain ⟨D,d,hd,t,ht⟩ := g (pre f T) ((Opens.map f).monotone a) b p hz
      obtain ⟨L,u,rfl⟩ := cut hf D d
      exact ⟨L,u,hd,t,ht⟩
    · obtain ⟨L,u,hl,v⟩ := away hf e hz
      refine ⟨L,u,hl,0,?_⟩
      funext j
      apply section_ext Q
      exact fun p hp => (v p hp).elim
  · obtain ⟨W,l,hw,v⟩ := away hf h hy
    refine ⟨W,l,hw,0,Fin.elim0,?_⟩
    intro T a b z hz
    refine ⟨T,le_rfl,hz,0,?_⟩
    funext j
    apply section_ext Q
    exact fun p hp => (v p (a hp)).elim

/-- The argument works on ringed subspaces as well, including spaces
equipped with the sheaves of germs on compact sets. -/
lemma quotientPush {R : Rings Y} {J : Modules R} (hf : IsClosedEmbedding f)
    (i : J ⟶ reg R) (q : R ⟶ directImage f Q) (hq : ringQuotient J i q)
    (g : locallyFG J) (F : Modules Q) (h : coherent F) :
    coherent ((modules f q).obj F) :=
  scalarCoherent i q hq g (same f F) (topCoherent hf F h)

theorem coherentPush : coherentType.{u} := by
  rintro X Y A B f ⟨hf,J,i,c,hq⟩ F hF
  exact quotientPush hf i f.pull hq c.1 F hF
end
end FourVolumes.AN05.ClosedPush
