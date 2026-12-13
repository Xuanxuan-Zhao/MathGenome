import Mathlib.Algebra.Homology.Refinements
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SpencerHomComparison

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open GeoVolumeTwo.AnalyticD
namespace GeoVolumeTwo.SpencerHomComparison
set_option backward.isDefEq.respectTransparency false
variable {T : TopCat.{0}} {O : Functions T} {U V W : Opens T}
  {A B E : DModule O} {ι : Type} [Fintype ι]

lemma restrict_twice (F : Sh T) (h : V ≤ U) (k : W ≤ V) (s : Sec F U) :
    restrict F k (restrict F h s) = restrict F (k.trans h) s := by
  change (F.obj.map (homOfLE h).op ≫ F.obj.map (homOfLE k).op) s = _
  rw [← Functor.map_comp]
  rfl

lemma scalar_act (A : DModule O) (c : ℂ) (s : Sec A.F U) :
    A.act (times O (c • O.one U)) s = c • s := by
  rw [A.functions, map_smul, A.unit]
  rfl

def FreeOn (A : DModule O) (b : ι → Sec A.F U) : Prop :=
  ∀ V (h : V ≤ U) (s : Sec A.F V), ∃! a : ι → Operator O V,
    (∀ i, DifferentialOperator (a i)) ∧
    s = ∑ i, A.act (a i) (restrict A.F h (b i))

namespace FreeOn
variable {b : ι → Sec A.F U} (H : FreeOn A b)
include H

lemma shrink (h : V ≤ U) : FreeOn A (fun i => restrict A.F h (b i)) := by
  intro W k s
  simp only [restrict_twice]
  exact H W (k.trans h) s

/-- Transport an expansion along a chosen list of images. -/
theorem extend (ops : Operators O) (y : ι → Sec B.F U) :
    ∃ f : Family A B U, LocalHom A B f ∧
      ∀ V (h : V ≤ U) (a : ι → Operator O V), (∀ i, DifferentialOperator (a i)) →
      f ⟨V,h⟩ (∑ i, A.act (a i) (restrict A.F h (b i))) =
        ∑ i, B.act (a i) (restrict B.F h (y i)) := by
  classical
  choose coeff hc using fun V h s => (H V h s).exists
  let F := fun V (h : V ≤ U) (s : Sec A.F V) =>
    ∑ i, B.act (coeff V h s i) (restrict B.F h (y i))
  have eval (V) (h : V ≤ U) (s : Sec A.F V) (a : ι → Operator O V)
      (ha : ∀ i, DifferentialOperator (a i))
      (e : s = ∑ i, A.act (a i) (restrict A.F h (b i))) :
      F V h s = ∑ i, B.act (a i) (restrict B.F h (y i)) := by
    unfold F
    rw [(H V h s).unique (hc V h s) ⟨ha,e⟩]
  have act (V) (h : V ≤ U) (s : Sec A.F V) (p : Operator O V) (hp : DifferentialOperator p) :
      F V h (A.act p s) = B.act p (F V h s) := by
    have hs := (hc V h s).1
    rw [eval V h _ (fun i => p * coeff V h s i) (fun i => ops.comp _ _ hp (hs i)) (by
      conv => lhs; rw [(hc V h s).2, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [A.comp _ _ hp (hs i)]; rfl)]
    unfold F
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [B.comp _ _ hp (hs i)]; rfl
  let f : Family A B U := fun ⟨V,h⟩ =>
    { toFun := F V h
      map_add' := by
        intro s t
        have hs := (hc V h s).1
        have ht := (hc V h t).1
        rw [eval V h _ (fun i => coeff V h s i + coeff V h t i)
          (fun i => ops.add _ _ (hs i) (ht i)) (by
            conv => lhs; rw [(hc V h s).2, (hc V h t).2, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [A.add _ _ (hs i) (ht i)]; rfl)]
        unfold F
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [B.add _ _ (hs i) (ht i)]; rfl
      map_smul' := by
        intro c s
        simpa only [scalar_act, RingHom.id_apply] using
          act V h s _ (ops.mul (c • O.one V)) }
  refine ⟨f, ?_, fun V h a ha => eval V h _ a ha rfl⟩
  intro V h s
  refine ⟨?_, act V h s⟩
  intro W k
  change restrict B.F k (F V h s) = F W (k.trans h) (restrict A.F k s)
  have hs := (hc V h s).1
  rw [eval W _ _ (fun i => cut k (coeff V h s i)) (fun i => ops.res k _ (hs i)) (by
    conv => lhs; rw [(hc V h s).2, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [A.localAction k _ (hs i), restrict_twice])]
  unfold F
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [B.localAction k _ (hs i), restrict_twice]

end FreeOn

lemma natural {F G : Sh T} (u : F ⟶ G) (h : V ≤ U) (s : Sec F U) :
    restrict G h (u.hom.app (op U) s) = u.hom.app (op V) (restrict F h s) :=
  (ConcreteCategory.congr_hom (u.hom.naturality (homOfLE h).op) s).symm

lemma common {ι : Type} [Finite ι] (x : T) (hx : x ∈ U)
    (R : ι → ∀ V : Opens T, V ≤ U → Prop)
    (res : ∀ i V (h : V ≤ U), R i V h → ∀ W (k : W ≤ V), R i W (k.trans h))
    (loc : ∀ i, ∃ V, ∃ h : V ≤ U, x ∈ V ∧ R i V h) :
    ∃ V, ∃ h : V ≤ U, x ∈ V ∧ ∀ i, R i V h := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, ∃ V, ∃ h : V ≤ U, x ∈ V ∧ ∀ i ∈ S, R i V h by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨U,le_rfl,hx,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨V,h,hv,a⟩ := loc i
    obtain ⟨W,k,hw,b⟩ := ih
    refine ⟨V ⊓ W,inf_le_left.trans h,⟨hv,hw⟩,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact res _ _ _ a _ inf_le_left
    · exact res _ _ _ (b j hj) _ inf_le_right

def LocalLift (u : E.F ⟶ B.F) (f : Family A B U) (x : T) : Prop :=
  ∃ V, ∃ h : V ≤ U, x ∈ V ∧ ∃ g : Family A E V, LocalHom A E g ∧
    ∀ (W : Set.Iic V) s, u.hom.app (op W.val) (g W s) =
      f ⟨W.val,W.property.trans h⟩ s

theorem FreeOn.lift {b : ι → Sec A.F U} (H : FreeOn A b) (ops : Operators O)
    (u : E.F ⟶ B.F) (hu : LinearOverD (L := E) (N := B) u)
    (f : Family A B U) (hf : LocalHom A B f) (x : T) (hx : x ∈ U)
    (loc : ∀ s : Sec A.F U, ∃ V, ∃ h : V ≤ U, x ∈ V ∧
      ∃ t, u.hom.app (op V) t = restrict B.F h (f ⟨U,show U ≤ U from le_rfl⟩ s)) :
    LocalLift (E := E) (A := A) (B := B) u f x := by
  let z := fun i => f ⟨U,show U ≤ U from le_rfl⟩ (b i)
  obtain ⟨V,h,hv,l⟩ := common x hx
    (fun i V h => ∃ t, u.hom.app (op V) t = restrict B.F h (z i)) (by
      rintro i V h ⟨t,ht⟩ W k
      exact ⟨restrict E.F k t, by rw [← natural, ht, restrict_twice]⟩) (fun i => loc (b i))
  choose y hy using l
  obtain ⟨g,hg,ev⟩ := (H.shrink h).extend (B := E) ops y
  refine ⟨V,h,hv,g,hg,?_⟩
  rintro ⟨W,k⟩ s
  obtain ⟨a,⟨ha,ea⟩,_⟩ := H W (k.trans h) s
  have e := ev W k a ha
  simp only [restrict_twice] at e
  change u.hom.app (op W) (g ⟨W,k⟩ s) = f ⟨W,k.trans h⟩ s
  rw [ea,e,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu _ (ha i), ← natural, hy, restrict_twice, (hf W _ _).2 _ (ha i)]
  exact congrArg ((B.act (a i))) ((hf U le_rfl (b i)).1 W (k.trans h))

def LocallyExact {F G H : Sh T} (u : F ⟶ G) (v : G ⟶ H) : Prop :=
  ∀ U (s : Sec G U), v.hom.app (op U) s = 0 → ∀ x ∈ U,
    ∃ V, ∃ h : V ≤ U, x ∈ V ∧ ∃ t, u.hom.app (op V) t = restrict G h s

open TopCat.Presheaf in
lemma exact_iff_local (S : ShortComplex (Sh T)) : S.Exact ↔ LocallyExact S.f S.g := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  simp only [ShortComplex.moduleCat_exact_iff]
  let F : T.Presheaf Vec := S.X₁.obj
  let G : T.Presheaf Vec := S.X₂.obj
  let H₃ : T.Presheaf Vec := S.X₃.obj
  change (∀ x : T, ∀ s : G.stalk x, (stalkFunctor Vec x).map S.g.hom s = 0 →
    ∃ t, (stalkFunctor Vec x).map S.f.hom t = s) ↔ _
  constructor
  · intro H U s hs x hx
    obtain ⟨t,ht⟩ := H x (G.germ U x hx s) (by
      rw [stalkFunctor_map_germ_apply, hs, map_zero])
    obtain ⟨V,hv,a,rfl⟩ := F.exists_germ_eq t
    rw [stalkFunctor_map_germ_apply] at ht
    obtain ⟨W,hw,i,j,e⟩ := G.germ_eq x hv hx _ _ ht
    refine ⟨W,leOfHom j,hw,restrict S.X₁ (leOfHom i) a,?_⟩
    rw [← natural]
    exact e
  · intro H x s hs
    obtain ⟨U,hx,a,rfl⟩ := G.exists_germ_eq s
    rw [stalkFunctor_map_germ_apply] at hs
    obtain ⟨V,hv,i,j,e⟩ := H₃.germ_eq x hx hx _ 0 (hs.trans (map_zero _).symm)
    rw [map_zero] at e
    obtain ⟨W,h,hw,t,ht⟩ := H V (restrict S.X₂ (leOfHom i) a)
      (by rw [← natural]; exact e) x hv
    refine ⟨F.germ W x hw t,?_⟩
    rw [stalkFunctor_map_germ_apply, ht, restrict_twice]
    exact G.germ_res_apply (homOfLE (h.trans (leOfHom i))) x hw a

open HomologicalComplex

lemma transport (S : ShortComplex (Sh T)) (hs : S.Exact)
    {F G H : Sh T} (a : S.X₁ ≅ F) (b : S.X₂ ≅ G) (c : S.X₃ ≅ H) :
    LocallyExact (a.inv ≫ S.f ≫ b.hom) (b.inv ≫ S.g ≫ c.hom) := by
  let S' := ShortComplex.mk (a.inv ≫ S.f ≫ b.hom) (b.inv ≫ S.g ≫ c.hom)
    (by simp [S.zero_assoc])
  apply (exact_iff_local S').mp
  apply ShortComplex.exact_of_iso _ hs
  exact ShortComplex.isoMk a b c (by simp [S']) (by simp [S'])

variable {M : DModule O} (J : Resolution M)
abbrev delta (i j : ℤ) := (J.iso i).inv ≫ J.I.d i j ≫ (J.iso j).hom
abbrev eta := (singleObjXSelf (ComplexShape.up ℤ) 0 M.F).inv ≫ J.aug.f 0 ≫ (J.iso 0).hom

lemma positive_exact (i : ℤ) (hi : 0 ≤ i) :
    LocallyExact (delta J i (i+1)) (delta J (i+1) (i+2)) := by
  have := J.exact
  have h := (exactAt_iff_of_quasiIsoAt J.aug (i+1)).mp
    (exactAt_single_obj _ _ _ _ (by omega))
  rw [J.I.exactAt_iff' i (i+1) (i+2) (by simp) (by simp; omega)] at h
  exact transport _ h (J.iso i) (J.iso _) (J.iso _)

lemma zero_exact : LocallyExact (eta J) (delta J 0 1) ∧ Mono (eta J) := by
  have := J.exact
  have h := (quasiIsoAt_iff' J.aug (-1) 0 1 (by simp) (by simp)).mp inferInstance
  rw [ShortComplex.quasiIso_iff_of_zeros _ (by simp) (by simp)
    (by exact (J.nonneg (-1) (by decide)).eq_of_src _ _)] at h
  have : Mono (J.aug.f 0) := h.2
  exact ⟨transport _ h.1 (singleObjXSelf (ComplexShape.up ℤ) 0 M.F) (J.iso 0) (J.iso 1), by
    unfold eta; infer_instance⟩

variable {P : ℕ → DModule O} {n : ℕ}

theorem vertical_lift (ops : Operators O) (bases : LocalBases P n) (q : ℕ)
    {D' : Sh T} (u : E.F ⟶ B.F) (v : B.F ⟶ D')
    (hu : LinearOverD (L := E) (N := B) u) (ex : LocallyExact u v)
    (f : Family (P q) B U) (hf : LocalHom (P q) B f)
    (cycle : ∀ (W : Set.Iic U) s, v.hom.app (op W.val) (f W s) = 0)
    (x : T) (hx : x ∈ U) :
    LocalLift (E := E) (A := P q) (B := B) u f x := by
  classical
  obtain ⟨V,hv,bb⟩ := bases x
  obtain ⟨b,hb⟩ := bb q
  have free : FreeOn (P q) b := hb
  let k : U ⊓ V ≤ U := inf_le_left
  let g : Family (P q) B (U ⊓ V) := fun W => f ⟨W.val,W.property.trans k⟩
  have hg : LocalHom (P q) B g := fun W h s => hf W (h.trans k) s
  obtain ⟨W,h,hw,t,ht,et⟩ :=
    (free.shrink (show U ⊓ V ≤ V from inf_le_right)).lift ops u hu g hg x ⟨hx,hv⟩
      (fun s => ex _ _ (cycle ⟨U ⊓ V,k⟩ s) x ⟨hx,hv⟩)
  exact ⟨W,h.trans k,hw,t,ht,et⟩

/-- Compatibility of a morphism between representatives with postcomposition. -/
def Post (R : Represents A E) (S : Represents A B) (u : E.F ⟶ B.F)
    (p : R.F ⟶ S.F) : Prop :=
  ∀ U s (W : Set.Iic U) t, S.e U (p.hom.app (op U) s) W t =
    u.hom.app (op W.val) (R.e U s W t)

lemma vertical_exact (ops : Operators O) (bases : LocalBases P n) (q : ℕ)
    {D' : DModule O} {u : E.F ⟶ B.F} {v : B.F ⟶ D'.F}
    (hu : LinearOverD (L := E) (N := B) u) (ex : LocallyExact u v)
    {R : Represents (P q) E} {S : Represents (P q) B} {Z : Represents (P q) D'}
    {p : R.F ⟶ S.F} {r : S.F ⟶ Z.F}
    (hp : Post R S u p) (hr : Post S Z v r) : LocallyExact p r := by
  intro U s hs x hx
  have hf := (S.range U _).mp ⟨s,rfl⟩
  have cycle (W : Set.Iic U) (t : Sec (P q).F W.val) :
      v.hom.app (op W.val) (S.e U s W t) = 0 := by
    rw [← hr,hs,map_zero]
    rfl
  obtain ⟨V,h,hv,g,hg,eg⟩ := vertical_lift ops bases q u v hu ex _ hf cycle x hx
  obtain ⟨a,ha⟩ := (R.range V g).mpr hg
  refine ⟨V,h,hv,a,S.inj V ?_⟩
  funext W
  apply LinearMap.ext
  intro t
  rw [hp,ha,eg,S.res]

namespace Represents

lemma valid (R : Represents A B) (U) (s : Sec R.F U) : LocalHom A B (R.e U s) :=
  (R.range U _).mp ⟨s,rfl⟩

lemma induce (R : Represents A B) {F : Sh T}
    (a : ∀ U, Sec F U →ₗ[ℂ] Family A B U)
    (validA : ∀ U s, LocalHom A B (a U s))
    (resA : ∀ U V (h : V ≤ U) s (W : Set.Iic V),
      a V (restrict F h s) W = a U s ⟨W.val,W.property.trans h⟩) :
    ∃ u : F ⟶ R.F, ∀ U s, R.e U (u.hom.app (op U) s) = a U s := by
  choose f hf using fun U s => (R.range U _).mpr (validA U s)
  let l (U) : Sec F U →ₗ[ℂ] Sec R.F U :=
    { toFun := f U
      map_add' := fun s t => R.inj U (by rw [map_add, hf, hf, hf, map_add])
      map_smul' := fun c s => R.inj U (by simp only [RingHom.id_apply,map_smul,hf]) }
  refine ⟨⟨{ app := fun U => ModuleCat.ofHom (l U.unop)
             naturality := ?_ }⟩,hf⟩
  intro U V i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change f V.unop (restrict F (leOfHom i.unop) s) =
    restrict R.F (leOfHom i.unop) (f U.unop s)
  apply R.inj
  funext W
  rw [hf, resA, R.res, hf]

lemma post_exists (R : Represents A E) (S : Represents A B)
    (u : E.F ⟶ B.F) (hu : LinearOverD (L := E) (N := B) u) :
    ∃ p, Post R S u p := by
  let a (U) : Sec R.F U →ₗ[ℂ] Family A B U :=
    { toFun := fun s W => (u.hom.app (op W.val)).hom.comp (R.e U s W)
      map_add' := by
        intro s t
        rw [map_add]
        funext W
        exact LinearMap.comp_add _ _ _
      map_smul' := by
        intro c s
        rw [map_smul]
        funext W
        apply LinearMap.ext
        intro t
        exact map_smul (u.hom.app (op W.val)).hom c (R.e U s W t) }
  obtain ⟨p,hp⟩ := S.induce a (by
    intro U s V h t
    obtain ⟨r,d⟩ := R.valid U s V h t
    constructor
    · intro W k
      exact (natural u k _).trans (congrArg (u.hom.app (op W)) (r W k))
    · intro P hP
      exact (congrArg (u.hom.app (op V)) (d P hP)).trans (hu P hP _))
    (by intro U V h s W; dsimp [a]; rw [R.res])
  exact ⟨p, fun U s W t => by rw [hp]; rfl⟩

lemma post_mono {R : Represents A E} {S : Represents A B}
    {u : E.F ⟶ B.F} [Mono u] {p : R.F ⟶ S.F} (hp : Post R S u p) : Mono p := by
  apply Sheaf.mono_of_injective
  rintro ⟨U⟩ s t eq
  apply R.inj
  funext W
  apply LinearMap.ext
  intro a
  apply (ModuleCat.mono_iff_injective (u.hom.app (op W.val))).mp (by infer_instance)
  rw [← hp, ← hp, eq]

end Represents

lemma local_ext (F : Sh T) {s t : Sec F U}
    (h : ∀ x ∈ U, ∃ V, ∃ k : V ≤ U, x ∈ V ∧ restrict F k s = restrict F k t) : s = t := by
  choose V k hv using fun x : U => h x.val x.property
  exact F.eq_of_locally_eq' V U (fun x => homOfLE (k x))
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,(hv ⟨x,hx⟩).1⟩) s t (fun x => (hv x).2)

namespace Graph

/-- Sections of the graph on subopens of U, and zero elsewhere. -/
structure Data (A B E : DModule O) (U : Opens T) where
  d : ∀ V, Sec A.F V →+ Sec B.F V
  lin : ∀ V (p : Operator O V), DifferentialOperator p → ∀ s,
    d V (A.act p s) = B.act p (d V s)
  res : ∀ V W (h : W ≤ V) s, restrict B.F h (d V s) = d W (restrict A.F h s)
  f : Family A E U
  valid : LocalHom A E f
  kills : ∀ V (h : V ≤ U) s, d V s = 0 → f ⟨V,h⟩ s = 0

variable (G : Data A B E U)

def Raw (V : Opens T) (b : Sec B.F V) (e : Sec E.F V) : Prop :=
  (b = 0 ∧ e = 0) ∨ ∃ h : V ≤ U, ∃ a, b = G.d V a ∧ e = G.f ⟨V,h⟩ a

def Mem (V : Opens T) (b : Sec B.F V) (e : Sec E.F V) : Prop :=
  ∀ x ∈ V, ∃ W, ∃ h : W ≤ V, x ∈ W ∧ Raw G W (restrict B.F h b) (restrict E.F h e)

variable {G} {b : Sec B.F V} {e : Sec E.F V}

lemma Raw.res (r : Raw G V b e) (k : W ≤ V) :
    Raw G W (restrict B.F k b) (restrict E.F k e) := by
  rcases r with ⟨rfl,rfl⟩ | ⟨h,a,rfl,rfl⟩
  · exact .inl ⟨map_zero _, map_zero _⟩
  · exact .inr ⟨k.trans h,_,G.res _ _ k a,(G.valid _ h a).1 W k⟩

lemma Raw.mem (r : Raw G V b e) : Mem G V b e :=
  fun _ hx => ⟨V,le_rfl,hx,r.res le_rfl⟩

lemma Mem.res (m : Mem G V b e) (k : W ≤ V) :
    Mem G W (restrict B.F k b) (restrict E.F k e) := by
  intro x hx
  obtain ⟨Z,j,hz,r⟩ := m x (k hx)
  refine ⟨W ⊓ Z,inf_le_left,⟨hx,hz⟩,?_⟩
  have a := r.res (show W ⊓ Z ≤ Z from inf_le_right)
  simp only [restrict_twice] at a ⊢
  exact a

lemma Mem.zero (m : Mem G V b e) (hb : b = 0) : e = 0 := by
  subst b
  apply local_ext
  intro x hx
  obtain ⟨Z,j,hz,r⟩ := m x hx
  refine ⟨Z,j,hz,?_⟩
  rw [map_zero] at r ⊢
  rcases r with a | ⟨h,s,hs,he⟩
  · exact a.2
  · exact he.trans (G.kills _ h _ hs.symm)

lemma Mem.act (m : Mem G V b e) (p : Operator O V) :
    Mem G V (B.act p b) (E.act p e) := by
  intro x hx
  obtain ⟨Z,j,hz,r⟩ := m x hx
  refine ⟨Z,j,hz,?_⟩
  by_cases hp : DifferentialOperator p
  · rw [B.localAction j p hp,E.localAction j p hp]
    by_cases hc : DifferentialOperator (cut j p)
    · rcases r with ⟨r₁,r₂⟩ | ⟨h,s,hs,he⟩
      · left; simp [r₁,r₂]
      · right
        exact ⟨h,A.act (cut j p) s,by rw [hs,G.lin _ _ hc],
          by rw [he,(G.valid _ h s).2 _ hc]⟩
    · left; simp [B.outside _ hc,E.outside _ hc]
  · left; simp [B.outside _ hp,E.outside _ hp]

lemma Raw.add {b' : Sec B.F V} {e' : Sec E.F V}
    (r : Raw G V b e) (s : Raw G V b' e') : Raw G V (b + b') (e + e') := by
  rcases r with ⟨rfl,rfl⟩ | ⟨h,a,rfl,rfl⟩
  · simpa using s
  rcases s with ⟨rfl,rfl⟩ | ⟨k,c,rfl,rfl⟩
  · simp only [add_zero]; exact .inr ⟨h,a,rfl,rfl⟩
  · exact .inr ⟨h,a+c,(map_add _ _ _).symm,(map_add _ _ _).symm⟩

lemma Mem.add {b' : Sec B.F V} {e' : Sec E.F V}
    (r : Mem G V b e) (s : Mem G V b' e') : Mem G V (b + b') (e + e') := by
  intro x hx
  obtain ⟨Z,j,hz,a⟩ := r x hx
  obtain ⟨Y,k,hy,c⟩ := s x hx
  refine ⟨Z ⊓ Y,inf_le_left.trans j,⟨hz,hy⟩,?_⟩
  have d := (a.res (show Z ⊓ Y ≤ Z from inf_le_left)).add
    (c.res (show Z ⊓ Y ≤ Y from inf_le_right))
  simp only [restrict_twice,map_add] at d ⊢
  exact d

variable (G)
def pairs (V : Opens T) : Submodule ℂ (Sec B.F V × Sec E.F V) where
  carrier := {z | Mem G V z.1 z.2}
  zero_mem' := Raw.mem (.inl ⟨rfl,rfl⟩)
  add_mem' := fun a b => Mem.add a b
  smul_mem' := by
    intro c z h
    change Mem G V (c • z.1) (c • z.2)
    simpa only [scalar_act] using Mem.act h (times O (c • O.one V))

lemma fst_inj (V : Opens T) : Function.Injective (fun z : pairs G V => z.val.1) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext h
  exact sub_eq_zero.mp (Mem.zero (G := G) (V := V) (b := a.val.1 - b.val.1)
    (e := a.val.2 - b.val.2) (a - b).property (sub_eq_zero.mpr h))

def rst (k : W ≤ V) : pairs G V →ₗ[ℂ] pairs G W where
  toFun z := ⟨(restrict B.F k z.val.1,restrict E.F k z.val.2),Mem.res z.property k⟩
  map_add' z t := fst_inj G W (map_add (restrict B.F k).hom z.val.1 t.val.1)
  map_smul' c z := fst_inj G W (map_smul (restrict B.F k).hom c z.val.1)

def presheaf : T.Presheaf Vec where
  obj V := ModuleCat.of ℂ (pairs G V.unop)
  map i := ModuleCat.ofHom (rst G (leOfHom i.unop))
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply fst_inj G V.unop
    change B.F.obj.map (𝟙 V) _ = _
    rw [B.F.obj.map_id]
    rfl
  map_comp i j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact fst_inj G _ (restrict_twice B.F (leOfHom i.unop) (leOfHom j.unop) z.val.1).symm

def sheaf : Sh T := by
  refine ⟨presheaf G,?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι D f hf
  let z : ∀ i, pairs G (D i) := f
  obtain ⟨s,hs,us⟩ := B.F.existsUnique_gluing D (fun i => (z i).val.1)
    (fun i j => congrArg (fun t : pairs G (D i ⊓ D j) => t.val.1) (hf i j))
  obtain ⟨t,ht,_⟩ := E.F.existsUnique_gluing D (fun i => (z i).val.2)
    (fun i j => congrArg (fun t : pairs G (D i ⊓ D j) => t.val.2) (hf i j))
  have m : Mem G (iSup D) s t := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    have l : Mem G (D i) (restrict B.F (le_iSup D i) s) (restrict E.F (le_iSup D i) t) := by
      have a : restrict B.F (le_iSup D i) s = (z i).val.1 := hs i
      have c : restrict E.F (le_iSup D i) t = (z i).val.2 := ht i
      rw [a,c]
      exact (z i).property
    obtain ⟨W,k,hw,r⟩ := l x hi
    simp only [restrict_twice] at r
    exact ⟨W,k.trans (le_iSup D i),hw,r⟩
  refine ⟨(⟨(s,t),m⟩ : pairs G (iSup D)), fun i => fst_inj G _ (hs i),?_⟩
  intro a ha
  exact fst_inj G _ (us _ fun i => congrArg (fun t : pairs G (D i) => t.val.1) (ha i))

def action (p : Operator O V) : Module.End ℂ (pairs G V) where
  toFun z := ⟨(B.act p z.val.1,E.act p z.val.2),Mem.act z.property p⟩
  map_add' z t := fst_inj G V (map_add (B.act p) z.val.1 t.val.1)
  map_smul' c z := fst_inj G V (map_smul (B.act p) c z.val.1)

def scalar : Sec O.F V →ₗ[ℂ] Module.End ℂ (pairs G V) where
  toFun f := action G (times O f)
  map_add' f g := by
    apply LinearMap.ext
    intro z
    apply fst_inj G V
    change B.act (times O (f+g)) z.val.1 =
      B.act (times O f) z.val.1 + B.act (times O g) z.val.1
    rw [B.functions,B.functions,B.functions,map_add]
    rfl
  map_smul' c f := by
    apply LinearMap.ext
    intro z
    apply fst_inj G V
    change B.act (times O (c • f)) z.val.1 = c • B.act (times O f) z.val.1
    rw [B.functions,B.functions,map_smul]
    rfl

lemma scalar_fst (f : Sec O.F V) (z : pairs G V) :
    (scalar G f z).val.1 = B.mul f z.val.1 := by
  change B.act (times O f) z.val.1 = _
  rw [B.functions]

def moduleD : DModule O where
  F := sheaf G
  mul := scalar G
  unit V := by
    apply LinearMap.ext
    intro z
    apply fst_inj G V
    change (scalar G (O.one V) z).val.1 = _
    rw [scalar_fst,B.unit]
    rfl
  product f g := by
    apply LinearMap.ext
    intro z
    apply fst_inj G _
    change (scalar G (O.mul f g) z).val.1 = (scalar G f (scalar G g z)).val.1
    rw [scalar_fst,scalar_fst,scalar_fst,B.product]
    rfl
  natural h f z := by
    apply fst_inj G _
    change restrict B.F h (scalar G f z).val.1 = (scalar G _ (rst G h z)).val.1
    rw [scalar_fst,scalar_fst,B.natural]
    rfl
  act := action G
  outside p hp := by
    apply LinearMap.ext
    intro z
    apply fst_inj G _
    change B.act p z.val.1 = 0
    rw [B.outside p hp]
    rfl
  add p q hp hq := by
    apply LinearMap.ext
    intro z
    apply fst_inj G _
    exact DFunLike.congr_fun (B.add p q hp hq) z.val.1
  comp p q hp hq := by
    apply LinearMap.ext
    intro z
    apply fst_inj G _
    exact DFunLike.congr_fun (B.comp p q hp hq) z.val.1
  functions _ := rfl
  localAction h p hp z := fst_inj G _ (B.localAction h p hp z.val.1)

def first : (moduleD G).F ⟶ B.F :=
  ⟨{ app := fun V => ModuleCat.ofHom
      ((LinearMap.fst ℂ _ _).comp (pairs G V.unop).subtype)
     naturality := by intros; rfl }⟩

def second : (moduleD G).F ⟶ E.F :=
  ⟨{ app := fun V => ModuleCat.ofHom
      ((LinearMap.snd ℂ _ _).comp (pairs G V.unop).subtype)
     naturality := by intros; rfl }⟩

theorem extend (inj : DInjective E) :
    ∃ g : Family B E U, LocalHom B E g ∧
      ∀ V (h : V ≤ U) s, g ⟨V,h⟩ (G.d V s) = G.f ⟨V,h⟩ s := by
  have mono : Mono (first G) := Sheaf.mono_of_injective _ (fun V => fst_inj G V.unop)
  obtain ⟨g,hg,eq⟩ := inj (moduleD G) B (first G) mono (fun _ _ _ => rfl)
    (second G) (fun _ _ _ => rfl)
  refine ⟨fun V => (g.hom.app (op V.val)).hom,?_,?_⟩
  · intro V h s
    exact ⟨fun W k => natural g k s, fun p hp => hg p hp s⟩
  · intro V h s
    let z : pairs G V := ⟨(G.d V s,G.f ⟨V,h⟩ s),Raw.mem (.inr ⟨h,s,rfl,rfl⟩)⟩
    exact ConcreteCategory.congr_hom
      (congrArg (fun w : (moduleD G).F ⟶ E.F => w.hom.app (op V)) eq) z

end Graph

theorem horizontal_lift (C : Augmented P) (q : ℕ) (inj : DInjective E)
    (f : Family (P (q+1)) E U) (hf : LocalHom (P (q+1)) E f)
    (cycle : ∀ (W : Set.Iic U) t, f W (C.d (q+1) W.val t) = 0) :
    ∃ g : Family (P q) E U, LocalHom (P q) E g ∧
      ∀ V (h : V ≤ U) s, g ⟨V,h⟩ (C.d q V s) = f ⟨V,h⟩ s := by
  have kills (V) (h : V ≤ U) s (hs : C.d q V s = 0) : f ⟨V,h⟩ s = 0 := by
    apply local_ext
    intro x hx
    obtain ⟨W,k,hw,t,ht⟩ := C.exact q V s hs x hx
    exact ⟨W,k,hw,by rw [(hf V h s).1 W k, ← ht, cycle, map_zero]⟩
  exact Graph.extend (A := P (q+1)) (B := P q) (U := U)
    ⟨C.d q,C.linear q,C.restrict_d q,f,hf,kills⟩ inj

structure ArrowD (A B : DModule O) where
  d : ∀ V, Sec A.F V →+ Sec B.F V
  lin : ∀ V (p : Operator O V), DifferentialOperator p → ∀ s,
    d V (A.act p s) = B.act p (d V s)
  res : ∀ V W (h : W ≤ V) s, restrict B.F h (d V s) = d W (restrict A.F h s)

def diff (C : Augmented P) (q : ℕ) : ArrowD (P (q+1)) (P q) :=
  ⟨C.d q,C.linear q,C.restrict_d q⟩

theorem augmentation (C : Augmented P) (hB : StructureModule B) :
    ∃ a : ArrowD (P 0) B, (∀ V, Function.Surjective (a.d V)) ∧
      (∀ V s, a.d V s = 0 ↔ C.aug V s = 0) := by
  obtain ⟨i,hi⟩ := hB
  let d (V) := (i.inv.hom.app (op V)).hom.toAddMonoidHom.comp (C.aug V)
  have left (V) (s : Sec B.F V) :
      i.inv.hom.app (op V) (i.hom.hom.app (op V) s) = s :=
    ConcreteCategory.congr_hom
      (congrArg (fun f : B.F ⟶ B.F => f.hom.app (op V)) i.hom_inv_id) s
  have right (V) (s : Sec O.F V) :
      i.hom.hom.app (op V) (i.inv.hom.app (op V) s) = s :=
    ConcreteCategory.congr_hom
      (congrArg (fun f : O.F ⟶ O.F => f.hom.app (op V)) i.inv_hom_id) s
  have eq (V) s : i.hom.hom.app (op V) (d V s) = C.aug V s := right V _
  have inj (V) := Function.LeftInverse.injective (left V)
  refine ⟨⟨d,?_,?_⟩,?_,?_⟩
  · intro V p hp s
    apply inj V
    rw [eq,hi p hp,eq,C.aug_linear V p hp]
  · intro V W h s
    apply inj W
    rw [← natural,eq,eq,C.restrict_aug]
  · intro V t
    obtain ⟨s,hs⟩ := C.onto V (i.hom.hom.app (op V) t)
    exact ⟨s,inj V ((eq V s).trans hs)⟩
  · intro V s
    change d V s = 0 ↔ _
    rw [← (inj V).eq_iff,eq,map_zero]

theorem horizontal_lift_zero (C : Augmented P) (a : ArrowD (P 0) B)
    (ha : ∀ V s, a.d V s = 0 ↔ C.aug V s = 0) (inj : DInjective E)
    (f : Family (P 0) E U) (hf : LocalHom (P 0) E f)
    (cycle : ∀ (W : Set.Iic U) t, f W (C.d 0 W.val t) = 0) :
    ∃ g : Family B E U, LocalHom B E g ∧
      ∀ V (h : V ≤ U) s, g ⟨V,h⟩ (a.d V s) = f ⟨V,h⟩ s := by
  have kills (V) (h : V ≤ U) s (hs : a.d V s = 0) : f ⟨V,h⟩ s = 0 := by
    apply local_ext
    intro x hx
    obtain ⟨W,k,hw,t,ht⟩ := C.exact₀ V s ((ha V s).mp hs) x hx
    exact ⟨W,k,hw,by rw [(hf V h s).1 W k, ← ht, cycle, map_zero]⟩
  exact Graph.extend (A := P 0) (B := B) (U := U)
    ⟨a.d,a.lin,a.res,f,hf,kills⟩ inj

def Pre (R : Represents B E) (S : Represents A E) (u : ArrowD A B)
    (p : R.F ⟶ S.F) : Prop :=
  ∀ U s (W : Set.Iic U) t, S.e U (p.hom.app (op U) s) W t = R.e U s W (u.d W.val t)

lemma pre_exists (ops : Operators O) (R : Represents B E) (S : Represents A E)
    (u : ArrowD A B) : ∃ p, Pre R S u p := by
  let d (V) : Sec A.F V →ₗ[ℂ] Sec B.F V :=
    { toFun := u.d V
      map_add' := map_add _
      map_smul' := fun c s => by
        simpa only [scalar_act, RingHom.id_apply] using u.lin V _ (ops.mul (c • O.one V)) s }
  let a (U) : Sec R.F U →ₗ[ℂ] Family A E U :=
    { toFun := fun s W => (R.e U s W).comp (d W.val)
      map_add' := by intro s t; rw [map_add]; rfl
      map_smul' := by intro c s; rw [map_smul]; rfl }
  obtain ⟨p,hp⟩ := S.induce a (by
    intro U s V h t
    obtain ⟨r,l⟩ := R.valid U s V h (u.d V t)
    constructor
    · intro W k
      specialize r W k
      rw [u.res] at r
      exact r
    · intro p hp
      change R.e U s ⟨V,h⟩ (u.d V (A.act p t)) = _
      rw [u.lin _ _ hp]
      exact l p hp) (by intro U V h s W; dsimp [a]; rw [R.res])
  exact ⟨p,fun U s W t => by rw [hp]; rfl⟩

lemma pre_mono {R : Represents B E} {S : Represents A E} {u : ArrowD A B}
    (hu : ∀ V, Function.Surjective (u.d V)) {p : R.F ⟶ S.F} (hp : Pre R S u p) :
    Mono p := by
  apply Sheaf.mono_of_injective
  rintro ⟨U⟩ s t eq
  apply R.inj
  funext W
  apply LinearMap.ext
  intro b
  obtain ⟨a,rfl⟩ := hu W.val b
  rw [← hp, ← hp, eq]

lemma horizontal_exact {A' : DModule O} {R : Represents B E} {S : Represents A E}
    {Z : Represents A' E} {u : ArrowD A B} {v : ArrowD A' A}
    {p : R.F ⟶ S.F} {r : S.F ⟶ Z.F}
    (hp : Pre R S u p) (hr : Pre S Z v r)
    (lift : ∀ U (f : Family A E U), LocalHom A E f →
      (∀ (W : Set.Iic U) t, f W (v.d W.val t) = 0) →
      ∃ g : Family B E U, LocalHom B E g ∧
        ∀ V (h : V ≤ U) s, g ⟨V,h⟩ (u.d V s) = f ⟨V,h⟩ s) : LocallyExact p r := by
  intro U s hs x hx
  obtain ⟨g,hg,eg⟩ := lift U _ (S.valid U s) (by
    intro W t
    rw [← hr,hs,map_zero]
    rfl)
  obtain ⟨a,ha⟩ := (R.range U g).mpr hg
  refine ⟨U,le_rfl,hx,a,S.inj U ?_⟩
  funext W
  apply LinearMap.ext
  intro t
  rw [hp,ha,eg,S.res]

lemma square {A' B' : DModule O}
    {R : Represents A B} {S : Represents A' B} {Z : Represents A B'}
    {Y : Represents A' B'} {u : ArrowD A' A} {v : B.F ⟶ B'.F}
    {p : R.F ⟶ S.F} {r : R.F ⟶ Z.F} {t : S.F ⟶ Y.F} {w : Z.F ⟶ Y.F}
    (hp : Pre R S u p) (hr : Post R Z v r) (ht : Post S Y v t) (hw : Pre Z Y u w) :
    p ≫ t = r ≫ w := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro s
  apply Y.inj U.unop
  funext W
  apply LinearMap.ext
  intro a
  change Y.e U.unop (t.hom.app (op U.unop) (p.hom.app (op U.unop) s)) W a =
    Y.e U.unop (w.hom.app (op U.unop) (r.hom.app (op U.unop) s)) W a
  rw [ht,hp,hw,hr]

open CategoryTheory.Category CategoryTheory.Preadditive
namespace Total
variable {C : Type*} [Category C] [Abelian C]

structure Grid (C : Type*) [Category C] [Abelian C] where
  X : ℕ → ℕ → C
  h : ∀ i j, X i j ⟶ X (i+1) j
  v : ∀ i j, X i j ⟶ X i (j+1)
  hh : ∀ i j, h i j ≫ h (i+1) j = 0
  vv : ∀ i j, v i j ≫ v i (j+1) = 0
  hv : ∀ i j, h i j ≫ v (i+1) j + v i j ≫ h i (j+1) = 0

def Grid.flip (G : Grid C) : Grid C :=
  ⟨fun i j => G.X j i,fun i j => G.v j i,fun i j => G.h j i,
   fun i j => G.vv j i,fun i j => G.hh j i,fun i j => (add_comm _ _).trans (G.hv j i)⟩

structure Diagonal (G : Grid C) (Y : CochainComplex C ℤ) where
  inc : ∀ {n : ℤ} (i j : ℕ), (i : ℤ) + j = n → (G.X i j ⟶ Y.X n)
  pr : ∀ {n : ℤ} (i j : ℕ), (i : ℤ) + j = n → (Y.X n ⟶ G.X i j)
  same : ∀ {n} (i j : ℕ) (e : (i : ℤ) + j = n), inc i j e ≫ pr i j e = 𝟙 _
  other : ∀ {n} (i j k l : ℕ) (e : (i : ℤ) + j = n) (f : (k : ℤ) + l = n),
    i ≠ k → inc i j e ≫ pr k l f = 0
  out : ∀ {n Z} (a b : Y.X n ⟶ Z), (∀ i j e, inc i j e ≫ a = inc i j e ≫ b) → a = b
  into : ∀ {n Z} (a b : Z ⟶ Y.X n), (∀ i j e, a ≫ pr i j e = b ≫ pr i j e) → a = b
  step : ∀ {n m} (i j : ℕ) (e : (i : ℤ) + j = n) (f : n+1 = m),
    inc i j e ≫ Y.d n m =
      G.h i j ≫ inc (n := m) (i+1) j (by omega) + G.v i j ≫ inc (n := m) i (j+1) (by omega)

variable {G : Grid C} {Y : CochainComplex C ℤ}
def Diagonal.flip (D : Diagonal G Y) : Diagonal G.flip Y where
  inc i j e := D.inc j i (by omega)
  pr i j e := D.pr j i (by omega)
  same i j e := D.same j i _
  other i j k l e f h := D.other j i l k _ _ (by omega)
  out a b h := D.out a b (fun i j e => h j i (by omega))
  into a b h := D.into a b (fun i j e => h j i (by omega))
  step i j e f := (D.step j i (by omega) f).trans (add_comm _ _)

abbrev Idx (n : ℤ) := {p : ℕ × ℕ // (p.1 : ℤ) + p.2 = n}

instance (n : ℤ) : Finite (Idx n) := by
  refine Finite.of_injective (fun p => (⟨p.val.1,?_⟩ : Fin (n.toNat+1))) ?_
  · have := p.property; omega
  · rintro ⟨⟨i,j⟩,a⟩ ⟨⟨k,l⟩,b⟩ e
    have h := congrArg Fin.val e
    simp only at h a b
    exact Subtype.ext (Prod.ext h (by dsimp; omega))

section Biproduct
variable [HasFiniteBiproducts C]
namespace Grid
variable (G : Grid C)
def family (n : ℤ) (p : Idx n) := G.X p.val.1 p.val.2
abbrev obj (n : ℤ) := ⨁ (G.family n)
def incl {n : ℤ} (i j : ℕ) (e : (i : ℤ) + j = n) : G.X i j ⟶ G.obj n :=
  biproduct.ι (G.family n) ⟨(i,j),e⟩

def d (n : ℤ) : G.obj n ⟶ G.obj (n+1) :=
  biproduct.desc fun ⟨⟨i,j⟩,e⟩ =>
    G.h i j ≫ G.incl (n := n+1) (i+1) j (by dsimp at e; omega) +
    G.v i j ≫ G.incl (n := n+1) i (j+1) (by dsimp at e; omega)

lemma incl_d {n : ℤ} (i j : ℕ) (e : (i : ℤ) + j = n) :
    G.incl i j e ≫ G.d n =
    G.h i j ≫ G.incl (n := n+1) (i+1) j (by omega) +
    G.v i j ≫ G.incl (n := n+1) i (j+1) (by omega) := by
  unfold incl d
  rw [biproduct.ι_desc]
  rfl

lemma dd (n : ℤ) : G.d n ≫ G.d (n+1) = 0 := by
  apply biproduct.hom_ext'
  rintro ⟨⟨i,j⟩,e⟩
  change G.incl i j e ≫ _ = _
  rw [← assoc,incl_d,add_comp,assoc,assoc,incl_d,incl_d,comp_add,comp_add,
    ← assoc,← assoc,← assoc,← assoc,G.hh,G.vv,zero_comp,zero_comp,zero_add,add_zero,
    ← add_comp,G.hv,zero_comp,comp_zero]

def complex := CochainComplex.of G.obj G.d G.dd

def diagonal : Diagonal G G.complex where
  inc := G.incl
  pr := fun {n} i j e => biproduct.π (G.family n) ⟨(i,j),e⟩
  same := fun {n} i j e => biproduct.ι_π_self (G.family n) ⟨(i,j),e⟩
  other := fun {n} i j k l e f h =>
    biproduct.ι_π_ne (G.family n) (fun eq => h (congrArg (fun p : Idx n => p.val.1) eq))
  out a b h := biproduct.hom_ext' a b fun ⟨⟨i,j⟩,e⟩ => h i j e
  into a b h := biproduct.hom_ext a b fun ⟨⟨i,j⟩,e⟩ => h i j e
  step i j e f := by
    subst f
    change G.incl i j e ≫ CochainComplex.of.d G.obj G.d _ _ = _
    rw [CochainComplex.of_d,incl_d]
end Grid
end Biproduct

namespace Diagonal
variable (D : Diagonal G Y) {n m : ℤ} {Z : C}

def Bound (x : Z ⟶ Y.X n) (r : ℕ) : Prop :=
  ∀ i j e, r < i → x ≫ D.pr i j e = 0

lemma top (x : Z ⟶ Y.X n) (i j : ℕ) (e : (i : ℤ) + j = n) (f : n+1 = m)
    (b : D.Bound x i)
    (c : x ≫ Y.d n m ≫ D.pr (n := m) (i+1) j (by omega) = 0) :
    (x ≫ D.pr i j e) ≫ G.h i j = 0 := by
  let a := Y.d n m ≫ D.pr (n := m) (i+1) j (by omega) - D.pr i j e ≫ G.h i j
  have ha (k l : ℕ) (g : (k : ℤ) + l = n) (h : k ≠ i+1) :
      D.inc k l g ≫ a = 0 := by
    unfold a
    rw [comp_sub,← assoc,← assoc,D.step _ _ _ f,add_comp,assoc,assoc,
      D.other k (l+1) (i+1) j _ _ h,comp_zero,add_zero]
    by_cases u : k = i
    · subst k
      have : l = j := by omega
      subst l
      rw [D.same,D.same,comp_id,id_comp,sub_self]
    · rw [D.other _ _ _ _ _ _ (by omega),D.other _ _ _ _ _ _ u,comp_zero,zero_comp,sub_self]
  have zero : x ≫ a = 0 := by
    by_cases hj : j = 0
    · have : a = 0 := D.out _ _ fun k l g => by rw [ha k l g (by omega),comp_zero]
      rw [this,comp_zero]
    · have g : ((i+1 : ℕ) : ℤ) + ↑(j-1 : ℕ) = n := by omega
      have eq : a = D.pr (i+1) (j-1) g ≫ D.inc (i+1) (j-1) g ≫ a := by
        apply D.out
        intro k l p
        rw [← assoc]
        by_cases h : k = i+1
        · subst k
          have : l = j-1 := by omega
          subst l
          rw [D.same,id_comp]
        · rw [D.other _ _ _ _ _ _ h,zero_comp,ha k l p h]
      rw [eq,← assoc,b _ _ _ (by omega),zero_comp]
  unfold a at zero
  rw [comp_sub,c,zero_sub,neg_eq_zero] at zero
  rw [assoc,zero]

end Diagonal

def ExactPair {X Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z) : Prop :=
  ∀ ⦃A : C⦄ (x : A ⟶ Y), x ≫ v = 0 →
    ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (y : A' ⟶ X), π ≫ x = y ≫ u

structure Edge (G : Grid C) (L : CochainComplex C ℤ) where
  neg : ∀ n : ℤ, n < 0 → IsZero (L.X n)
  a : ∀ j : ℕ, L.X j ⟶ G.X 0 j
  mono : ∀ j, Mono (a j)
  cycle : ∀ j, a j ≫ G.h 0 j = 0
  comm : ∀ j, a j ≫ G.v 0 j = L.d j (↑(j+1 : ℕ)) ≫ a (j+1)
  exact₀ : ∀ j, ExactPair (a j) (G.h 0 j)
  exact : ∀ i j, ExactPair (G.h i j) (G.h (i+1) j)

namespace Edge
variable {L : CochainComplex C ℤ} (E : Edge G L) (D : Diagonal G Y)

def entry : ∀ n : ℤ, L.X n ⟶ Y.X n
  | .ofNat j => E.a j ≫ D.inc (n := ↑j) 0 j (by omega)
  | .negSucc _ => 0

lemma entry_nat (j : ℕ) :
    E.entry D j = E.a j ≫ D.inc (n := ↑j) 0 j (by omega) := rfl

lemma entry_mono (n : ℤ) : Mono (E.entry D n) := by
  cases n with
  | negSucc k =>
    exact ⟨fun _ _ _ => (E.neg _ (by omega)).eq_of_tgt _ _⟩
  | ofNat j =>
    have := E.mono j
    constructor
    intro Z a b e
    have e' := e =≫ D.pr (n := ↑j) 0 j (by omega)
    rw [assoc,assoc] at e'
    change a ≫ E.entry D j ≫ _ = b ≫ E.entry D j ≫ _ at e'
    rw [entry_nat,assoc,D.same,comp_id] at e'
    exact (cancel_mono (E.a j)).mp e'

def map : L ⟶ Y := CochainComplex.ofHom (E.entry D) (by
  intro n
  cases n with
  | negSucc k => exact (E.neg _ (by omega)).eq_of_src _ _
  | ofNat j =>
    change E.entry D j ≫ Y.d j (↑(j+1 : ℕ)) = L.d j (↑(j+1 : ℕ)) ≫ E.entry D (j+1 : ℕ)
    rw [entry_nat,entry_nat,assoc,D.step _ _ _ (by omega),comp_add,← assoc,E.cycle,
      zero_comp,zero_add,← assoc,E.comm,assoc])

lemma supported {Z : C} {n : ℤ} (a : Z ⟶ L.X n) : D.Bound (a ≫ (E.map D).f n) 0 := by
  intro i j e h
  cases n with
  | negSucc k => omega
  | ofNat k =>
    change (a ≫ E.entry D k) ≫ _ = _
    rw [entry_nat,assoc,assoc,D.other _ _ _ _ _ _ (by omega),comp_zero,comp_zero]

lemma reduce {n : ℤ} (r : ℕ) {Z : C} (x : Z ⟶ Y.X n)
    (b : D.Bound x r) (c : D.Bound (x ≫ Y.d n (n+1)) 0) :
    ∃ (Z' : C) (π : Z' ⟶ Z) (_ : Epi π) (a : Z' ⟶ L.X n) (y : Z' ⟶ Y.X (n-1)),
      π ≫ x = a ≫ (E.map D).f n + y ≫ Y.d (n-1) n := by
  induction r generalizing Z with
  | zero =>
    cases n with
    | negSucc k =>
      refine ⟨Z,𝟙 _,inferInstance,0,0,D.into _ _ ?_⟩
      intro i j e
      omega
    | ofNat k =>
      have e : ((0 : ℕ) : ℤ) + k = (k : ℤ) := by omega
      have h := D.top x 0 k e rfl b (by rw [← assoc]; exact c _ _ _ (by decide))
      obtain ⟨Z',π,hπ,a,ha⟩ := E.exact₀ k _ h
      refine ⟨Z',π,hπ,a,0,?_⟩
      rw [zero_comp,add_zero]
      change π ≫ x = a ≫ E.entry D k
      rw [entry_nat]
      apply D.into
      intro i j g
      rw [assoc,assoc,assoc]
      by_cases hi : i = 0
      · subst i
        change ((0 : ℕ) : ℤ) + j = (k : ℤ) at g
        have : j = k := by omega
        subst j
        rw [D.same,comp_id]
        exact ha
      · rw [b _ _ _ (by omega),D.other _ _ _ _ _ _ (by omega),comp_zero,comp_zero,comp_zero]
  | succ i ih =>
    by_cases hi : n < ↑(i+1 : ℕ)
    · exact ih x (fun k l e h => by omega) c
    let j := (n - ↑(i+1 : ℕ)).toNat
    have e : ((i+1 : ℕ) : ℤ) + j = n := by omega
    have h := D.top x (i+1) j e rfl b (by rw [← assoc]; exact c _ _ _ (by omega))
    obtain ⟨Z',π,hπ,a,ha⟩ := E.exact i j _ h
    let y := a ≫ D.inc (n := n-1) i j (by omega)
    let t := π ≫ x - y ≫ Y.d (n-1) n
    have bt : D.Bound t i := by
      intro k l g hk
      unfold t y
      rw [sub_comp,assoc,assoc a,D.step _ _ _ (by omega),comp_add,add_comp,assoc,assoc,assoc,assoc,
        D.other i (j+1) k l _ _ (by omega),comp_zero,comp_zero,add_zero]
      by_cases eq : k = i+1
      · subst k
        have : l = j := by omega
        subst l
        rw [D.same,comp_id,ha,sub_self]
      · rw [b _ _ _ (by omega),D.other _ _ _ _ _ _ (Ne.symm eq),comp_zero,comp_zero,comp_zero,sub_self]
    have ct : D.Bound (t ≫ Y.d n (n+1)) 0 := by
      unfold t
      rw [sub_comp,assoc,assoc,Y.d_comp_d,comp_zero,sub_zero]
      intro k l g hk
      rw [assoc,c k l g hk,comp_zero]
    obtain ⟨Z'',ρ,hρ,a',y',ht⟩ := ih t bt ct
    refine ⟨Z'',ρ ≫ π,inferInstance,a',y' + ρ ≫ y,?_⟩
    unfold t at ht
    rw [comp_sub,sub_eq_iff_eq_add] at ht
    rw [assoc,ht,add_comp,assoc ρ y,add_assoc]

theorem quasi : QuasiIso (E.map D) := by
  let φ := E.map D
  have hm (n) : Mono (φ.f n) := E.entry_mono D n
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (homologyMap φ n)
  have mono : Mono (homologyMap φ n) := by
    rw [mono_homologyMap_iff_up_to_refinements φ (n-1) n (n+1) (by simp) (by simp)]
    intro Z x _ y h
    have b : D.Bound (y ≫ Y.d (n-1) (n-1+1)) 0 := by
      rw [sub_add_cancel,← h]
      exact E.supported D _
    obtain ⟨Z',π,hπ,a,t,eq⟩ :=
      E.reduce D (n-1).toNat y (fun i j e hi => by omega) b
    refine ⟨Z',π,hπ,a,(cancel_mono (φ.f n)).mp ?_⟩
    change π ≫ y = a ≫ φ.f _ + _ at eq
    rw [assoc,h,← assoc,eq,add_comp,assoc,assoc,Y.d_comp_d,comp_zero,add_zero,φ.comm,assoc]
  have epi : Epi (homologyMap φ n) := by
    rw [epi_homologyMap_iff_up_to_refinements φ (n-1) n (n+1) (by simp) (by simp)]
    intro Z x h
    obtain ⟨Z',π,hπ,a,t,eq⟩ :=
      E.reduce D n.toNat x (fun i j e hi => by omega)
        (fun i j e _ => by rw [h,zero_comp])
    refine ⟨Z',π,hπ,a,?_,t,eq⟩
    change π ≫ x = a ≫ φ.f _ + _ at eq
    apply (cancel_mono (φ.f (n+1))).mp
    rw [assoc,← φ.comm,← assoc,← sub_eq_iff_eq_add.mpr eq,sub_comp,assoc,h,comp_zero,
      assoc,Y.d_comp_d,comp_zero,sub_zero,zero_comp]
  exact isIso_of_mono_of_epi _
end Edge
end Total

open Total

lemma sections_ext {F H : Sh T} {p r : F ⟶ H}
    (e : ∀ U s, p.hom.app (op U) s = r.hom.app (op U) s) : p = r := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact ConcreteCategory.hom_ext _ _ (e U.unop)

lemma pre_sq {A' : DModule O} {R : Represents B E} {S : Represents A E}
    {Z : Represents A' E} {u : ArrowD A B} {v : ArrowD A' A}
    {p : R.F ⟶ S.F} {r : S.F ⟶ Z.F} (hp : Pre R S u p) (hr : Pre S Z v r)
    (sq : ∀ V s, u.d V (v.d V s) = 0) : p ≫ r = 0 := by
  apply sections_ext
  intro U s
  apply Z.inj
  funext W
  apply LinearMap.ext
  intro t
  change Z.e U (r.hom.app (op U) (p.hom.app (op U) s)) W t = Z.e U 0 W t
  rw [hr,hp,sq,map_zero,map_zero]
  rfl

lemma post_sq {D' : DModule O} {R : Represents A E} {S : Represents A B}
    {Z : Represents A D'} {u : E.F ⟶ B.F} {v : B.F ⟶ D'.F}
    {p : R.F ⟶ S.F} {r : S.F ⟶ Z.F} (hp : Post R S u p) (hr : Post S Z v r)
    (sq : u ≫ v = 0) : p ≫ r = 0 := by
  apply sections_ext
  intro U s
  apply Z.inj
  funext W
  apply LinearMap.ext
  intro t
  change Z.e U (r.hom.app (op U) (p.hom.app (op U) s)) W t = Z.e U 0 W t
  rw [hr,hp,map_zero]
  exact ConcreteCategory.congr_hom
    (congrArg (fun w : E.F ⟶ D'.F => w.hom.app (op W.val)) sq) (R.e U s W t)

lemma exactPair {F G H : Sh T} {p : F ⟶ G} {r : G ⟶ H}
    (sq : p ≫ r = 0) (h : LocallyExact p r) : ExactPair p r :=
  fun _ x hx => ((exact_iff_local (ShortComplex.mk p r sq)).mpr h).exact_up_to_refinements x hx

def signed {F G : Sh T} (i : ℕ) (p : F ⟶ G) := if Even i then p else -p

lemma signed_zero {F G : Sh T} (p : F ⟶ G) : signed 0 p = p := by simp [signed]

lemma signed_exact {F G H : Sh T} {p : F ⟶ G} {r : G ⟶ H} (i : ℕ)
    (h : ExactPair p r) : ExactPair (signed i p) (signed i r) := by
  unfold signed
  split
  · exact h
  intro Z x hx
  rw [comp_neg,neg_eq_zero] at hx
  obtain ⟨Z',π,hπ,a,ha⟩ := h x hx
  exact ⟨Z',π,hπ,-a,by rw [neg_comp,comp_neg,neg_neg,ha]⟩

lemma signed_last {F G H : Sh T} {p : F ⟶ G} {r : G ⟶ H} (i : ℕ)
    (h : ExactPair p r) : ExactPair p (signed i r) := by
  unfold signed
  split
  · exact h
  intro Z x hx
  rw [comp_neg,neg_eq_zero] at hx
  exact h x hx

lemma signed_square {F G H I : Sh T} (i : ℕ) {p : F ⟶ G} {r : F ⟶ H}
    {t : G ⟶ I} {w : H ⟶ I} (eq : p ≫ t = r ≫ w) :
    p ≫ signed (i+1) t + signed i r ≫ w = 0 := by
  by_cases h : Even i <;> simp [signed,Nat.even_add_one,h,eq]

lemma zero_sections {F : Sh T} (h : IsZero F) (U) (s : Sec F U) : s = 0 :=
  ConcreteCategory.congr_hom (congrArg (fun f : F ⟶ F => f.hom.app (op U))
    (h.eq_of_src (𝟙 F) 0)) s

lemma Represents.zero (R : Represents A B) (h : IsZero B.F) : IsZero R.F := by
  rw [IsZero.iff_id_eq_zero]
  apply sections_ext
  intro U s
  apply R.inj
  funext W
  apply LinearMap.ext
  intro t
  exact (zero_sections h _ _).trans (zero_sections h _ _).symm

lemma delta_sq (i j k : ℤ) : delta J i j ≫ delta J j k = 0 := by
  simp [delta]

lemma eta_sq : eta J ≫ delta J 0 1 = 0 := by
  simp [eta,delta]

structure Panel (C : Augmented P) (J : Resolution M) where
  R : ∀ i j : ℕ, Represents (P i) (J.term j)
  h : ∀ i j, (R i j).F ⟶ (R (i+1) j).F
  v : ∀ i j, (R i j).F ⟶ (R i (j+1)).F
  pre : ∀ i j, Pre (R i j) (R (i+1) j) (diff C i) (h i j)
  post : ∀ i j, Post (R i j) (R i (j+1)) (delta J j (↑(j+1 : ℕ))) (v i j)

namespace Panel
variable {J} {C : Augmented P}

lemma exists_panel (J : Resolution M) (C : Augmented P) (ops : Operators O)
    (rep : ∀ A B : DModule O, Nonempty (Represents A B)) : Nonempty (Panel C J) := by
  let R (i j : ℕ) := (rep (P i) (J.term j)).some
  choose h pre using fun i j => pre_exists ops (R i j) (R (i+1) j) (diff C i)
  choose v post using fun i j => Represents.post_exists (R i j) (R i (j+1)) _ (J.linear _ _)
  exact ⟨⟨R,h,v,pre,post⟩⟩

variable (D : Panel C J)

lemma hh (i j : ℕ) : D.h i j ≫ D.h (i+1) j = 0 :=
  pre_sq (D.pre i j) (D.pre (i+1) j) (C.square i)

lemma vv (i j : ℕ) : D.v i j ≫ D.v i (j+1) = 0 :=
  post_sq (D.post i j) (D.post i (j+1)) (delta_sq J _ _ _)

def grid : Grid (Sh T) where
  X i j := (D.R i j).F
  h := D.h
  v i j := signed i (D.v i j)
  hh := D.hh
  vv i j := by
    unfold signed
    split <;> simp [D.vv]
  hv i j := signed_square i (square (D.pre i j) (D.post i j)
    (D.post (i+1) j) (D.pre i (j+1)))

lemma rows (i j : ℕ) : ExactPair (D.h i j) (D.h (i+1) j) :=
  exactPair (D.hh i j) (horizontal_exact (D.pre i j) (D.pre (i+1) j)
    (fun _ => horizontal_lift C i (J.inj _)))

lemma cols (ops : Operators O) (bases : LocalBases P n) (i j : ℕ) :
    ExactPair (D.v i j) (D.v i (j+1)) :=
  exactPair (D.vv i j) (vertical_exact ops bases i (J.linear _ _)
    (positive_exact J j (by omega)) (D.post i j) (D.post i (j+1)))

lemma left (ops : Operators O) (hB : StructureModule B) {L : CochainComplex (Sh T) ℤ}
    (hl : HomComplex B J L) : Nonempty (Edge D.grid L) := by
  obtain ⟨a,onto,ker⟩ := augmentation C hB
  obtain ⟨e,inj,range,res,comm⟩ := hl
  let S (j : ℤ) : Represents B (J.term j) :=
    ⟨L.X j,e j,inj j,range j,res j⟩
  have postL (j k : ℤ) : Post (S j) (S k) (delta J j k) (L.d j k) := comm j k
  choose p hp using fun j : ℕ => pre_exists ops (S j) (D.R 0 j) a
  have cyc (j : ℕ) : p j ≫ D.h 0 j = 0 :=
    pre_sq (hp j) (D.pre 0 j) (fun V s => (ker V _).mpr (C.aug_d V s))
  refine ⟨⟨fun j hj => (S j).zero ((J.nonneg j hj).of_iso (J.iso j).symm),
    p,fun j => pre_mono onto (hp j),cyc,?_,?_,D.rows⟩⟩
  · intro j
    change p j ≫ signed 0 (D.v 0 j) = _
    rw [signed_zero]
    exact square (hp j) (postL j (↑(j+1 : ℕ))) (D.post 0 j) (hp (j+1))
  · intro j
    exact exactPair (cyc j) (horizontal_exact (hp j) (D.pre 0 j)
      (fun _ => horizontal_lift_zero C a ker (J.inj _)))

lemma bottom (ops : Operators O) (bases : LocalBases P n) {K : CochainComplex (Sh T) ℤ}
    (hk : PreHom C M K) : Nonempty (Edge D.grid.flip K) := by
  obtain ⟨neg,e,inj,range,res,comm⟩ := hk
  let S (i : ℕ) : Represents (P i) M :=
    ⟨K.X i,e i,inj i,range i,res i⟩
  have preK (i : ℕ) : Pre (S i) (S (i+1)) (diff C i) (K.d i (↑(i+1 : ℕ))) := comm i
  choose p hp using fun i => Represents.post_exists (S i) (D.R i 0) (eta J) J.augLinear
  have mono := (zero_exact J).2
  have cyc (i : ℕ) : p i ≫ D.v i 0 = 0 :=
    post_sq (hp i) (D.post i 0) (eta_sq J)
  refine ⟨⟨neg,p,fun i => Represents.post_mono (hp i),?_,?_,?_,?_⟩⟩
  · intro i
    change p i ≫ signed i (D.v i 0) = 0
    unfold signed
    split <;> simp [cyc]
  · intro i
    exact (square (preK i) (hp i) (hp (i+1)) (D.pre i 0)).symm
  · intro i
    exact signed_last i (exactPair (cyc i) (vertical_exact ops bases i J.augLinear
      (zero_exact J).1 (hp i) (D.post i 0)))
  · intro j i
    exact signed_exact i (D.cols ops bases i j)

end Panel

/-- Both internal Hom complexes map by quasi-isomorphisms into the same total complex. -/
theorem compare : Comparison := by
  intro T O ops rep M B hB J L hl P C n bases K hk
  obtain ⟨D⟩ := Panel.exists_panel J C ops rep
  obtain ⟨l⟩ := D.left ops hB hl
  obtain ⟨k⟩ := D.bottom ops bases hk
  let _ : HasFiniteBiproducts (Sh T) := HasFiniteBiproducts.of_hasFiniteProducts
  let d := D.grid.diagonal
  have := l.quasi d
  have := k.quasi d.flip
  exact ⟨asIso (DerivedCategory.Q.map (l.map d)) ≪≫
    (asIso (DerivedCategory.Q.map (k.map d.flip))).symm⟩

end GeoVolumeTwo.SpencerHomComparison
