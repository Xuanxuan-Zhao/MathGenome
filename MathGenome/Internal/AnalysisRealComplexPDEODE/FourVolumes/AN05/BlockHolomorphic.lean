import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BlockHolomorphic
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C05_LOCAL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FineAcyclic
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Resolution
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Manifold
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter TopCat.Presheaf
open scoped ContDiff Topology
namespace FourVolumes.AN05.BlockHolomorphic
open ManifoldForms LocalDolbeault Godement CompactSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {n p q : ℕ}
section Products
open Metric
variable {K : Fin n → Set ℂ}

/-- A uniform thickening in the sup metric contains a product of planar thickenings. -/
lemma enlarge (hk : ∀ i, IsCompact (K i)) {P : Cn n → Prop}
    (h : ∀ᶠ y in 𝓝ˢ (box K), P y) :
    ∃ W : Fin n → Set ℂ, (∀ i, IsOpen (W i)) ∧ (∀ i, K i ⊆ W i) ∧
      ∀ ⦃y⦄, y ∈ box W → P y := by
  obtain ⟨U,hu,hs,ht⟩ := mem_nhdsSet_iff_exists.mp h
  obtain ⟨r,hr,hrU⟩ := (isCompact_univ_pi hk).exists_thickening_subset_open hu hs
  refine ⟨fun i => thickening r (K i), fun _ => isOpen_thickening,
    fun i => self_subset_thickening hr _, ?_⟩
  intro y hy
  have H (i : Fin n) := mem_thickening_iff.mp (hy i (Set.mem_univ i))
  choose z hz hd using H
  apply ht
  apply hrU
  exact mem_thickening_iff.mpr ⟨z,fun i _ => hz i,(dist_pi_lt_iff hr).mpr hd⟩

/-- Solve in the subspace annihilated by previously treated contractions.
The cutoff in the integration variable is one near the whole compact factor. -/
lemma removeIndex (hk : ∀ i, IsCompact (K i)) {f : Cn n → Alt n (p+q+1)}
    (s : Finset (Fin n)) (j : Fin n)
    (h : ∀ᶠ y in 𝓝ˢ (box K), ContDiffAt ℝ ∞ f y ∧ Pure p (q+1) (f y) ∧ dbar f y = 0 ∧
      ∀ i ∉ insert j s, B (unitVec i) (f y) = 0) :
    ∃ b : Cn n → Alt n (p+q), ∀ᶠ y in 𝓝ˢ (box K), ContDiffAt ℝ ∞ b y ∧ Pure p q (b y) ∧
      ∀ i ∉ s, B (unitVec i) (dbar b y) = B (unitVec i) (f y) := by
  obtain ⟨W,hw,hs,hh⟩ := enlarge hk h
  have ho : IsOpen (box W) := isOpen_set_pi Set.finite_univ fun i _ => hw i
  obtain ⟨V,hv,hsub,hcl,hc⟩ := exists_open_between_and_isCompact_closure (hk j) (hw j) (hs j)
  let L : Alt n (p+q+1) →L[ℂ] Alt n (p+q) := (2 : ℂ)⁻¹ • B (unitVec j)
  have rangeL (y) (hy : y ∈ box W) : L (f y) ∈ restricted p q s := by
    apply (restricted p q s).smul_mem
    refine ⟨Bpure _ (hh hy).2.1 _,fun i hi => Bkill _ _ _ ?_⟩
    by_cases e : i = j
    · exact .inl (by rw [e])
    exact .inr ((hh hy).2.2.2 i (by simp [e,hi]))
  obtain ⟨b,hb,hd,hj,hl⟩ := vectorSolve hw j hc hcl (restricted p q s)
    (a := L ∘ f) (fun y hy => (L.restrictScalars ℝ).contDiff.contDiffAt.comp y
      (hh hy).1) rangeL
  refine ⟨b,?_⟩
  have hW := ho.mem_nhdsSet.mpr (show box K ⊆ box W from fun y hy i hi => hs i (hy i hi))
  have hV := (hv.preimage (continuous_apply j)).mem_nhdsSet.mpr
    (show box K ⊆ _ from fun y hy => hsub (hy j trivial))
  filter_upwards [hW,hV] with y hy hyv
  refine ⟨hd y hy,(hb y).1,fun i hi => ?_⟩
  rw [Bdiff ((hd y hy).differentiableAt (by simp)) _
    (Eventually.of_forall fun z => (hb z).2 i hi)]
  change (2 : ℂ) • barD b i y = _
  by_cases he : i = j
  · subst i
    rw [hj y hy hyv]
    change (2 : ℂ) • ((2 : ℂ)⁻¹ • B (unitVec j) (f y)) = _
    exact smul_inv_smul₀ (by norm_num) _
  have hi' : i ∉ insert j s := by simp [he,hi]
  have hz (z) (hz : z ∈ box W) : barD (L ∘ f) i z = 0 := by
    have df := (hh hz).1.differentiableAt (by simp)
    rw [barD,antiComp L df,show anti n _ (fderiv ℝ f z) (unitVec i) = 0 from
      killedD df (hh hz).2.2.1 i ((ho.eventually_mem hz).mono fun _ ht =>
        (hh ht).2.2.2 i hi'),_root_.map_zero]
  rw [hl i he hz y hy,(hh hy).2.2.2 i hi']
  ext; simp

/-- Eliminate all remaining indices as germs along the product. Each step
may shrink the neighborhood while retaining every point of the compact set. -/
lemma solveNear (hk : ∀ i, IsCompact (K i)) {f : Cn n → Alt n (p+q+1)}
    (s : Finset (Fin n))
    (h : ∀ᶠ y in 𝓝ˢ (box K), ContDiffAt ℝ ∞ f y ∧ Pure p (q+1) (f y) ∧ dbar f y = 0 ∧
      ∀ i ∉ s, B (unitVec i) (f y) = 0) :
    ∃ b : Cn n → Alt n (p+q), ∀ᶠ y in 𝓝ˢ (box K), ContDiffAt ℝ ∞ b y ∧ Pure p q (b y) ∧
      dbar b y = f y := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0,h.mono fun y hy => ⟨contDiffAt_const,by intro c v; simp,
      dzero.trans (emptyZero _ hy.2.1 (fun i => hy.2.2.2 i (by simp))).symm⟩⟩
  | @insert j s hj ih =>
    obtain ⟨b,hb⟩ := removeIndex hk s j h
    have hr : ∀ᶠ y in 𝓝ˢ (box K), ContDiffAt ℝ ∞ (f - dbar b) y ∧
        Pure p (q+1) ((f - dbar b) y) ∧ dbar (f - dbar b) y = 0 ∧
        ∀ i ∉ s, B (unitVec i) ((f - dbar b) y) = 0 := by
      filter_upwards [h,hb,hb.eventually_nhdsSet] with y hy ht hn
      have hd := smoothD ht.1
      have hp := pureD (p := p) (q := q) (ht.1.differentiableAt (by simp))
        (hn.mono fun _ hz => hz.2.1)
      refine ⟨hy.1.sub hd,?_,?_,?_⟩
      · intro c v
        change f y (c • v) - dbar b y (c • v) = _ * (f y v - dbar b y v)
        erw [hy.2.1 c v,hp c v,mul_sub]
        rfl
      · rw [Dsub hy.1 hd,hy.2.2.1,squareD ht.1,sub_zero]
      · intro i hi
        rw [Pi.sub_apply,map_sub,ht.2.2 i hi,sub_self]
    obtain ⟨c,hc⟩ := ih hr
    refine ⟨b+c,?_⟩
    filter_upwards [hb,hc] with y hy hz
    refine ⟨hy.1.add hz.1,?_,?_⟩
    · intro t v
      simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,hy.2.1 t v,hz.2.1 t v,mul_add]
    rw [Dadd hy.1 hz.1,hz.2.2,Pi.sub_apply,add_sub_cancel]
end Products

section
variable {A : ComplexAtlas (ambient n)} (he : coord n ∈ A.charts n)
variable (C : Dolbeault A p) {K : Fin n → Set ℂ}
include he in
lemma primitiveNear (hk : ∀ i, IsCompact (K i)) (U : Opens (ambient n))
    (hu : box K ⊆ U) (s : (C.smooth (q+1)).sheaf.obj.obj (op U))
    (hc : (C.D (q+1)).hom.app (op U) s = 0) :
    ∃ (V : Opens (ambient n)), box K ⊆ V ∧ ∃ (i : V ⟶ U)
      (t : (C.smooth q).sheaf.obj.obj (op V)),
      (C.D q).hom.app (op V) t = (C.smooth (q+1)).sheaf.obj.map i.op s := by
  let e := coord n
  let f := (C.smooth (q+1)).ev U s
  have hf : Valid A p (q+1) false f := ((C.smooth (q+1)).image U _).mp ⟨s,rfl⟩
  have hh : ∀ᶠ y in 𝓝ˢ (box K), ContDiffAt ℝ ∞ (rep A f e he) y ∧
      Pure p (q+1) (rep A f e he y) ∧ dbar (rep A f e he) y = 0 ∧
      ∀ i ∉ (Finset.univ : Finset (Fin n)), B (unitVec i) (rep A f e he y) = 0 := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    apply nearby he (⟨x,hu hx⟩ : U) trivial
    intro z hz
    refine ⟨(hf z n e he hz).2.1,?_,?_,by simp⟩
    · rw [rep_at _ he z hz]
      exact (hf z n e he hz).1
    · unfold f
      rw [← C.formula (q+1) U s z n e he hz,hc,_root_.map_zero]
      rfl
  obtain ⟨b,hb⟩ := solveNear hk (p := p) (q := q) Finset.univ hh
  obtain ⟨W,ho,hw,hW⟩ := mem_nhdsSet_iff_exists.mp hb
  let V : Opens (ambient n) := U ⊓ ⟨W,ho⟩
  let i : V ⟶ U := homOfLE inf_le_left
  have hV : (V : Set (ambient n)) ⊆ e.source := fun _ _ => trivial
  have hv := liftValid (b := b) (p := p) (q := q) he hV (fun z =>
    ⟨(hW z.property.2).1,(hW z.property.2).2.1⟩)
  obtain ⟨t,ht⟩ := ((C.smooth q).image V _).mpr hv
  refine ⟨V,fun x hx => ⟨hu hx,hw hx⟩,i,t,(C.smooth (q+1)).inj V ?_⟩
  funext z m D
  obtain ⟨d,hd,hz⟩ := D
  rw [C.formula q V t z m d hd hz,ht,(C.smooth (q+1)).res i s z,congrD (liftRep hV hd z hz)]
  have hy := hV z.property
  have hn := ManifoldForms.natural (p := p) (q := q) (A.change d e hd he) (changeMem hz hy) b
  rw [Function.comp_apply,d.left_inv hz] at hn
  have hmem : e z.val ∈ W := z.property.2
  have eq := hn (hW hmem).1 ((ho.eventually_mem hmem).mono fun _ hu => (hW hu).2.1)
  rw [eq,pull,Function.comp_apply,d.left_inv hz,(hW hmem).2.2]
  have hr : rep A f e he (e z.val) = f (⟨z.val,z.property.1⟩ : U) n ⟨e,he,hy⟩ := rep_at f he (⟨z.val,z.property.1⟩ : U) hy
  rw [hr]
  exact ((hf (⟨z.val,z.property.1⟩ : U) m d hd hz).2.2.2 n e he hy).symm
end

open private stalk_apply from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections
section
variable {X : TopCat.{0}} {F G D : AbSheaf X} {K : Set X}
lemma mapped (f : F ⟶ G) {s U h t} (r : Represents F K s U h t) :
    Represents G K ((pullMap K f).hom.app (op ⊤) s) U h (f.hom.app (op U) t) := by
  intro x
  erw [← stalkFunctor_map_germ_apply,stalk_apply,r x,stalkFunctor_map_germ_apply]

/-- Represent a cocycle on an ambient neighborhood and shrink until its
differential vanishes there. A primitive then induces the required section. -/
lemma globalExact [LocallyCompactSpace X] [T2Space X] (hk : IsCompact K)
    (f : F ⟶ G) (g : G ⟶ D)
    (h : ∀ U : Opens X, K ⊆ U → ∀ s : G.obj.obj (op U), g.hom.app (op U) s = 0 →
      ∃ V : Opens X, K ⊆ V ∧ ∃ (i : V ⟶ U) (t : F.obj.obj (op V)),
        f.hom.app (op V) t = G.obj.map i.op s)
    (s : (inverseImage K G).obj.obj (op ⊤)) (hs : (pullMap K g).hom.app (op ⊤) s = 0) :
    ∃ t, (pullMap K f).hom.app (op ⊤) t = s := by
  obtain ⟨U,hu,a,ha⟩ := (comparison G K hk).1 s
  have hz := mapped g ha
  rw [hs] at hz
  have h0 : Represents D K 0 U hu 0 := by
    intro x
    exact (congrArg (fun z => (inverseImageStalk K D x).hom z)
      (map_zero (germ D.obj U x.val (hu x.property)).hom)).trans
        ((map_zero (inverseImageStalk K D x).hom.hom).trans
          (map_zero (germ (inverseImage K D).obj ⊤ x trivial).hom).symm)
  obtain ⟨W,hw,i,j,eq⟩ := (comparison D K hk).2.2 _ _ _ _ _ _ _ hz h0
  rw [← ConcreteCategory.comp_apply,← g.hom.naturality,ConcreteCategory.comp_apply] at eq
  obtain ⟨V,hv,k,b,hb⟩ := h W hw _ (eq.trans (map_zero (D.obj.map j.op).hom))
  obtain ⟨t,ht⟩ := ((comparison F K hk).2.1 V hv b).exists
  refine ⟨t,((comparison G K hk).2.1 V hv _).unique (mapped f ht) ?_⟩
  intro x
  rw [hb,germ_res_apply,germ_res_apply]
  exact ha x
end

section
variable {X : TopCat.{0}} {F G D : AbSheaf X}

lemma homExt {f g : F ⟶ G} (h : ∀ x : X, ∀ a : ↥(stalk F.obj x),
    (stalkFunctor AddCommGrpCat x).map f.hom a = (stalkFunctor AddCommGrpCat x).map g.hom a) :
    f = g := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro s
  apply section_ext G U.unop
  intro x hx
  simpa only [stalkFunctor_map_germ_apply] using h x (germ F.obj U.unop x hx s)

lemma localExact (f : F ⟶ G) (g : G ⟶ D) (w : f ≫ g = 0)
    (h : ∀ (U : Opens X) (x : U) (s : G.obj.obj (op U)), g.hom.app (op U) s = 0 →
      ∃ (V : Opens X) (_ : x.val ∈ V) (i : V ⟶ U) (t : F.obj.obj (op V)),
        f.hom.app (op V) t = G.obj.map i.op s) : abExact f g := by
  intro x b
  constructor
  · intro hb
    obtain ⟨U,hx,s,rfl⟩ := exists_germ_eq G.obj b
    rw [stalkFunctor_map_germ_apply] at hb
    obtain ⟨W,hw,i,j,eq⟩ := germ_eq D.obj x hx hx _ 0
      (hb.trans (map_zero (germ D.obj U x hx).hom).symm)
    rw [← ConcreteCategory.comp_apply, ← g.hom.naturality,ConcreteCategory.comp_apply] at eq
    obtain ⟨V,hv,k,t,ht⟩ := h W ⟨x,hw⟩ _ (eq.trans (map_zero (D.obj.map j.op).hom))
    refine ⟨germ F.obj V x hv t,?_⟩
    rw [stalkFunctor_map_germ_apply,ht,germ_res_apply,germ_res_apply]
  · rintro ⟨a,rfl⟩
    change ((atPoint x).map g) (((atPoint x).map f) a) = 0
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,w,Functor.map_zero]
    rfl

lemma exactZero (f : F ⟶ G) (g : G ⟶ D) (h : abExact f g) : f ≫ g = 0 := by
  apply homExt
  intro x a
  change (atPoint x).map (f ≫ g) a = (atPoint x).map (0 : F ⟶ D) a
  rw [Functor.map_comp,Functor.map_zero,ConcreteCategory.comp_apply]
  exact (h x _).mpr ⟨a,rfl⟩

lemma stalkExact (S : ShortComplex (AbSheaf X)) (h : abExact S.f S.g) : S.Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mpr
  intro x
  apply (ShortComplex.ab_exact_iff _).mpr
  exact fun b hb => (h x b).mp hb

lemma withResolution (Z : AbSheaf X) (T : ℕ → AbSheaf X)
    (i : Z ⟶ T 0) [Mono i] (d : ∀ j, T j ⟶ T (j+1))
    (h : abExact i (d 0)) (e : ∀ j, abExact (d j) (d (j+1)))
    (hg : ∀ j, Acyclic (T j))
    (hs : ∀ j (s : (T (j+1)).obj.obj (op ⊤)), (d (j+1)).hom.app (op ⊤) s = 0 →
      ∃ t, (d j).hom.app (op ⊤) t = s) : Acyclic Z := by
  let L := CochainComplex.of T d (fun j => exactZero _ _ (e j))
  have hd (j) : L.d j (j+1) = d j := CochainComplex.of_d _ _ _
  have w : i ≫ L.d 0 1 = 0 := by rw [hd]; exact exactZero _ _ h
  have h0 : (ShortComplex.mk _ _ w).Exact := by
    apply stalkExact
    change abExact i (L.d 0 1)
    rwa [hd]
  have he (j : ℕ) : (L.sc' j (j+1) (j+2)).Exact := by
    apply stalkExact
    change abExact (L.d j (j+1)) (L.d (j+1) (j+2))
    rw [hd,hd]
    exact e j
  let R := ExactResolution.ofAugmented L i w h0 he
  intro j
  obtain ⟨iso,_⟩ := ExactResolution.resolutionRule X (j+1)
  apply IsZero.of_iso _ (iso R hg)
  let M := (ExactResolution.Γ X).obj L
  apply (M.exactAt_iff_isZero_homology _).mp
  apply (M.exactAt_iff' j (j+1) (j+2) (by simp) (by simp)).mpr
  apply (ShortComplex.ab_exact_iff _).mpr
  change ∀ b : (T (j+1)).obj.obj (op ⊤), (L.d (j+1) (j+2)).hom.app (op ⊤) b = 0 →
    ∃ a, (L.d j (j+1)).hom.app (op ⊤) a = b
  rw [hd,hd]
  exact hs j
end

section
variable {X : TopCat.{0}} {A : ComplexAtlas X} (C : Dolbeault A p) (K : Set X)

lemma restrictResolution [LocallyCompactSpace X] [T2Space X] (hk : IsCompact K)
    (hg : ∀ j, Acyclic (inverseImage K (C.smooth j).sheaf))
    (h : ∀ j (U : Opens X), K ⊆ U → ∀ s : (C.smooth (j+1)).sheaf.obj.obj (op U),
      (C.D (j+1)).hom.app (op U) s = 0 →
      ∃ V : Opens X, K ⊆ V ∧ ∃ (i : V ⟶ U) (t : (C.smooth j).sheaf.obj.obj (op V)),
        (C.D j).hom.app (op V) t = (C.smooth (j+1)).sheaf.obj.map i.op s) :
    Acyclic (inverseImage K C.omega.sheaf) := by
  have mi : Mono (pullMap K C.inc) := by
    apply (mono_iff_stalk_mono _).mpr
    intro x
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro a b
    obtain ⟨a,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K C.omega.sheaf x).hom).2 a
    obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K C.omega.sheaf x).hom).2 b
    intro eq
    rw [← stalk_apply,← stalk_apply] at eq
    have inj : ∀ U : Opens X, Function.Injective (C.inc.hom.app (op U)) := by
      intro U s t he
      apply C.omega.inj U
      rw [← C.inc_ev,← C.inc_ev,he]
    exact congrArg _ (stalkFunctor_map_injective_of_app_injective (f := C.inc.hom) inj x.val
      ((ConcreteCategory.bijective_of_isIso (inverseImageStalk K (C.smooth 0).sheaf x).hom).1 eq))
  refine withResolution _ (fun j => inverseImage K (C.smooth j).sheaf)
    (pullMap K C.inc) (fun j => pullMap K (C.D j)) ?_ ?_ hg
    (fun j => globalExact hk _ _ (h j))
  · apply restrictionExact
    apply localExact _ _ C.closed
    intro U x s hs
    obtain ⟨t,ht⟩ := (LocalDolbeault.kernel C U s).mp hs
    exact ⟨U,x.property,𝟙 _,t,by simp [ht]⟩
  · exact fun j => restrictionExact K _ _ (localExact _ _ (C.square j) (exactLocal C j))
end

open Fine
section
variable {X : TopCat.{0}} {R : Rings X} {F : AbSheaf X} {K : Set X}

def ExtendsScalar (a : Scalars (inverseImage K R) ⊤) (b : Scalars R ⊤) : Prop :=
  ∀ x : TopCat.of K, (inverseImageStalk K R x).hom (rg R x.val b) = rg (inverseImage K R) x a

/-- Descend a local action by choosing ambient extensions. The choices need
not respect addition or multiplication since the action depends only on germs. -/
lemma descend (ρ : Rep R F) (hl : Local ρ)
    (φ : Scalars (inverseImage K R) ⊤ → Scalars R ⊤)
    (hφ : ∀ a, ExtendsScalar (K := K) (R := R) a (φ a))
    (part : Partitions (inverseImage K R)) : Acyclic (inverseImage K F) := by
  let Q : Rings (TopCat.of K) := inverseImage K R
  let G := inverseImage K F
  let M := fun a => pullMap K (ρ (φ a)).asHom
  have same (x : TopCat.of K) (a b : Scalars Q ⊤) (h : rg Q x a = rg Q x b) :
      opAt ρ x.val (φ a) = opAt ρ x.val (φ b) :=
    hl _ _ _ ((ConcreteCategory.bijective_of_isIso (inverseImageStalk K R x).hom).1
      ((hφ a x).trans (h.trans (hφ b x).symm)))
  have eval (x : TopCat.of K) (a : Scalars Q ⊤) (z : st F x.val) :
      atG (M a) x ((inverseImageStalk K F x).hom z) =
        (inverseImageStalk K F x).hom (opAt ρ x.val (φ a) z) :=
    (stalk_apply K (ρ (φ a)).asHom x z).symm
  have congr (x : TopCat.of K) (a : Scalars Q ⊤) (b : Scalars R ⊤)
      (h : (inverseImageStalk K R x).hom (rg R x.val b) = rg Q x a) :
      opAt ρ x.val (φ a) = opAt ρ x.val b :=
    hl _ _ _ ((ConcreteCategory.bijective_of_isIso (inverseImageStalk K R x).hom).1
      ((hφ a x).trans h.symm))
  let P : Rep Q G := {
    toFun := fun a => CategoryTheory.End.of (M a)
    map_one' := by
      apply CategoryTheory.End.ext
      apply homExt
      intro x z
      obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K F x).hom).2 z
      change atG (M 1) x _ = (atPoint x).map (𝟙 G) _
      rw [eval,congr x 1 1 (by simp [rg,Q]),map_one,(atPoint x).map_id]
      rfl
    map_zero' := by
      apply CategoryTheory.End.ext
      apply homExt
      intro x z
      obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K F x).hom).2 z
      change atG (M 0) x _ = (atPoint x).map (0 : G ⟶ G) _
      rw [eval,congr x 0 0 (by simp [rg,Q]),map_zero,Functor.map_zero]
      exact map_zero (inverseImageStalk K F x).hom.hom
    map_add' a b := by
      apply CategoryTheory.End.ext
      apply homExt
      intro x z
      obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K F x).hom).2 z
      change atG (M (a+b)) x _ = (atPoint x).map (M a + M b) _
      have h := congr x (a+b) (φ a + φ b) (by
        erw [map_add,map_add (inverseImageStalk K R x).hom.hom, hφ a x,hφ b x,map_add])
      rw [eval,h,map_add,Functor.map_add]
      change (inverseImageStalk K F x).hom.hom (_ + _) = atG (M a) x _ + atG (M b) x _
      rw [map_add,eval,eval]
    map_mul' a b := by
      apply CategoryTheory.End.ext
      apply homExt
      intro x z
      obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K F x).hom).2 z
      change atG (M (a*b)) x _ = (atPoint x).map (M b ≫ M a) _
      have h := congr x (a*b) (φ a * φ b) (by
        erw [map_mul,map_mul (inverseImageStalk K R x).hom.hom,hφ a x,hφ b x,map_mul])
      rw [eval,h,map_mul,Functor.map_comp,ConcreteCategory.comp_apply]
      change _ = atG (M a) x (atG (M b) x _)
      rw [eval,eval]
      rfl }
  have hp : Local P := by
    intro x a b h
    apply AddMonoidHom.ext
    intro z
    obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K F x).hom).2 z
    change atG (M a) x _ = atG (M b) x _
    rw [eval,eval,same x a b h]
  exact vanishes part hp
end

section
variable {A : ComplexAtlas (ambient n)} (he : coord n ∈ A.charts n)
    (S : SmoothRingSheaf A)
include he in
/-- A cutoff equal to one near the compact set extends a smooth representative
to all of affine space without changing any of its germs along the set. -/
lemma extendSmooth (K : Set (ambient n)) (hk : IsCompact K)
    (a : Scalars (inverseImage K S.ring) ⊤) :
    ∃ b : Scalars S.ring ⊤, ExtendsScalar (K := K) (R := S.ring) a b := by
  classical
  obtain ⟨U,hu,s,hs⟩ := (comparison S.ring K hk).1 a
  obtain ⟨V,hv,hkv,hvu,hcv⟩ := exists_open_between_and_isCompact_closure hk U.isOpen hu
  obtain ⟨W,hw,hkw,hwv,_⟩ := exists_open_between_and_isCompact_closure hk hv hkv
  obtain ⟨ρ,hρ,-,hr,ho⟩ := exists_contDiff_support_eq_eq_one_iff (E := Cn n) (n := ⊤)
    hv isClosed_closure hwv
  let f : Cn n → ℂ := fun x => if h : x ∈ U then S.eval U s ⟨x,h⟩ else 0
  let g : Cn n → ℂ := fun x => (ρ x : ℂ) * f x
  have hg (x : Cn n) : ContDiffAt ℝ ∞ g x := by
    by_cases hx : x ∈ U
    · apply ((Complex.ofRealCLM.contDiff.comp hρ).contDiffAt).mul
      obtain ⟨r,hd,T,ht,ht'⟩ := ((S.image U _).mp ⟨s,rfl⟩) ⟨x,hx⟩ n (coord n) he trivial
      apply ContDiffAt.congr_of_eventuallyEq (f := r) (x := x) hd
      filter_upwards [U.isOpen.mem_nhds hx,T.isOpen.mem_nhds ht] with y hy hT
      exact (dite_eq_left hy).trans (ht' ⟨y,hy⟩ hT)
    · apply ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ℂ)) contDiffAt_const
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show x ∉ closure V from
        fun h => hx (hvu h))] with y hy
      have hz : ρ y = 0 := by
        by_contra hn
        exact hy (subset_closure (hr ▸ (show y ∈ Function.support ρ from hn) : y ∈ V))
      simp [g,hz]
  have pred : (smoothPredicate A).pred (U := ⊤) (fun y => g y.val) := by
    intro x m e h hx
    refine ⟨g ∘ coord n ∘ e.symm,(hg _).comp _ (changeSmooth h he hx trivial),
      ⟨e.source,e.open_source⟩,hx,?_⟩
    intro y hy
    rw [Function.comp_apply,Function.comp_apply,e.left_inv hy]
    rfl
  obtain ⟨b,hb⟩ := (S.image ⊤ _).mpr pred
  refine ⟨b,fun x => Eq.trans ?_ (hs x)⟩
  apply congrArg (fun z => (inverseImageStalk K S.ring x).hom z)
  let T : Opens (ambient n) := ⟨W,hw⟩
  let i : T ⟶ ⊤ := homOfLE le_top
  let j : T ⟶ U := homOfLE (fun _ h => hvu (subset_closure (hwv (subset_closure h))))
  apply germ_ext S.ring.obj T (hkw x.property) i j
  apply S.inj
  funext y
  rw [S.res,S.res,hb]
  change (ρ y.val : ℂ) * f y.val = _
  rw [(ho y.val).mp (subset_closure y.property),Complex.ofReal_one,one_mul]
  exact dite_eq_left (j.le y.property)
end

section
variable {X : TopCat.{0}} {A : ComplexAtlas X} (S : SmoothRingSheaf A)
    (P : Presentation A p q false)

lemma multiply (a : Scalars S.ring ⊤) (U : Opens X) (s : Sec P.sheaf U) :
    ∃ t : Sec P.sheaf U, ∀ (x : U) m d,
      P.ev U t x m d = S.eval ⊤ a ⟨x.val,trivial⟩ • P.ev U s x m d := by
  let f := P.ev U s
  let g : ∀ x : U, ManifoldForms.Fiber A (p+q) x.val :=
    fun x m d => S.eval ⊤ a ⟨x.val,trivial⟩ • f x m d
  have hf : Valid A p q false f := (P.image U _).mp ⟨s,rfl⟩
  have hg : Valid A p q false g := by
    intro x m e he hx
    obtain ⟨hp,hd,_,hc⟩ := hf x m e he hx
    refine ⟨?_,?_,by simp,?_⟩
    · intro c v
      simp only [g,ContinuousAlternatingMap.smul_apply,hp c v,smul_eq_mul]
      ring
    · obtain ⟨r,hr,V,hv,h⟩ := (S.image ⊤ _ |>.mp ⟨a,rfl⟩) ⟨x.val,trivial⟩ m e he hx
      apply (hr.smul hd).congr_of_eventuallyEq
      have hz : ∀ᶠ z in 𝓝 (e x.val), e.symm z ∈ V →
          rep A g e he z = (r • rep A f e he) z := by
        apply nearby he x hx
        intro y hy hV
        rw [e.left_inv hy] at hV
        change rep A g e he (e y.val) = r (e y.val) • rep A f e he (e y.val)
        rw [rep_at g he y hy,rep_at f he y hy]
        exact congrArg (fun c : ℂ => c • f y m ⟨e,he,hy⟩) (h ⟨_,trivial⟩ hV)
      filter_upwards [hz,(e.continuousAt_symm (e.map_source hx)).eventually
        (V.isOpen.eventually_mem (show e.symm (e x.val) ∈ V by rwa [e.left_inv hx]))]
        with z h' hz' using h' hz'
    · intro l d hd hy
      dsimp only [g]
      rw [hc l d hd hy]
      rfl
  obtain ⟨t,ht⟩ := (P.image U _).mpr hg
  exact ⟨t,by rw [ht]; intros; rfl⟩

lemma smoothRep : ∃ ρ : Rep S.ring P.sheaf, Local ρ := by
  choose M hm using multiply S P
  let u (a : Scalars S.ring ⊤) (U : Opens X) : Sec P.sheaf U →+ Sec P.sheaf U := {
    toFun := M a U
    map_zero' := by
      apply P.inj U
      funext x m d
      rw [hm,map_zero]
      ext; simp
    map_add' := by
      intro s t
      apply P.inj U
      funext x m d
      simp only [hm,map_add,Pi.add_apply,smul_add] }
  let v (a : Scalars S.ring ⊤) : P.sheaf ⟶ P.sheaf := ⟨{
    app := fun U => AddCommGrpCat.ofHom (u a U.unop)
    naturality := by
      intro U V i
      apply AddCommGrpCat.ext
      intro s
      apply P.inj V.unop
      funext x m d
      change P.ev _ (M a _ (P.sheaf.obj.map i s)) x m d =
        P.ev _ (P.sheaf.obj.map i (M a _ s)) x m d
      erw [hm,P.res i.unop,P.res i.unop,hm]
      rfl }⟩
  let ρ : Rep S.ring P.sheaf := {
    toFun := fun a => CategoryTheory.End.of (v a)
    map_one' := by
      apply CategoryTheory.End.ext
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.ext
      intro s
      change M 1 U.unop s = s
      apply P.inj
      funext x m d
      rw [hm,map_one,Pi.one_apply,one_smul]
    map_zero' := by
      apply CategoryTheory.End.ext
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.ext
      intro s
      change M 0 U.unop s = 0
      apply P.inj
      funext x m d
      rw [hm,map_zero,Pi.zero_apply,map_zero]
      ext; simp
    map_add' := by
      intro a b
      apply CategoryTheory.End.ext
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.ext
      intro s
      change M (a+b) U.unop s = M a U.unop s + M b U.unop s
      apply P.inj
      funext x m d
      simp only [hm,map_add,Pi.add_apply]
      ext; simp [add_mul]
    map_mul' := by
      intro a b
      apply CategoryTheory.End.ext
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.ext
      intro s
      change M (a*b) U.unop s = M a U.unop (M b U.unop s)
      apply P.inj
      funext x m d
      rw [hm,hm,hm,map_mul,Pi.mul_apply,mul_smul] }
  refine ⟨ρ,?_⟩
  intro x a b hab
  apply AddMonoidHom.ext
  intro z
  obtain ⟨U,hx,s,rfl⟩ := exists_germ_eq P.sheaf.obj z
  change opAt ρ x a (gm _ _ _ _ s) = opAt ρ x b (gm _ _ _ _ s)
  rw [op_gm,op_gm]
  obtain ⟨V,hv,i,j,eq⟩ := germ_eq S.ring.obj x (show x ∈ (⊤ : Opens X) from trivial)
    (show x ∈ (⊤ : Opens X) from trivial) a b hab
  let k : U ⊓ V ⟶ U := homOfLE inf_le_left
  apply germ_ext P.sheaf.obj (U ⊓ V) ⟨hx,hv⟩ k k
  change P.sheaf.obj.map k.op (M a U s) = P.sheaf.obj.map k.op (M b U s)
  apply P.inj
  funext y m d
  rw [P.res,P.res,hm,hm]
  have e := congrFun (congrArg (S.eval V) eq) (⟨y.val,y.property.2⟩ : V)
  rw [S.res,S.res] at e
  exact congrArg (fun c : ℂ => c • P.ev U s (k y) m d) e
end

lemma productAcyclic {A : ComplexAtlas (ambient n)} (he : coord n ∈ A.charts n)
    (C : Dolbeault A p) (K : Fin n → Set ℂ) (hk : ∀ i, IsCompact (K i)) :
    Acyclic (inverseImage (X := ambient n) (box K) C.omega.sheaf) := by
  have hc : IsCompact (box K) := isCompact_univ_pi hk
  apply restrictResolution C _ hc _ (fun _ => primitiveNear he C hk)
  intro j
  obtain ⟨S⟩ := Manifold.smoothRingExists A
  obtain ⟨ρ,hρ⟩ := smoothRep S (C.smooth j)
  choose φ hφ using extendSmooth he S (box K) hc
  exact descend ρ hρ φ hφ (Fine.compact A S (box K) hc).1

def standard (n : ℕ) : ComplexAtlas (ambient n) where
  hausdorff := inferInstanceAs (T2Space (Cn n))
  charts m := {e | m = n ∧ HEq e (coord n)}
  cover x := ⟨n,coord n,⟨rfl,HEq.rfl⟩,trivial⟩
  change := by
    rintro i j e d ⟨rfl,he⟩ ⟨rfl,hd⟩
    obtain rfl := eq_of_heq he
    obtain rfl := eq_of_heq hd
    exact selfChange _

/-- Evaluating on the empty tuple identifies holomorphic zero-forms with
scalar functions admitting locally convergent polydisc series. -/
lemma scalarSections {A : ComplexAtlas (ambient n)} (he : coord n ∈ A.charts n)
    (P : Presentation A 0 0 true) (U : Opens (ambient n)) (f : Cn n → ℂ) :
    HolomorphicOn f U ↔ ∃! s : P.sheaf.obj.obj (op U),
      ∀ x : U, P.ev U s x n ⟨coord n,he,trivial⟩ 0 = f x.val := by
  constructor
  · intro hf
    let one : Alt n 0 := ContinuousAlternatingMap.constOfIsEmpty ℝ (Cn n) (Fin 0) (1 : ℂ)
    let b : Cn n → Alt n 0 := fun x => f x • one
    have val (x : Cn n) v : b x v = f x := by
      change f x * 1 = f x
      exact mul_one _
    have hu : IsOpen (U : Set (Cn n)) := U.isOpen
    have hv := liftValid (b := b) (p := 0) (q := 0) (V := U) he (fun _ _ => trivial)
      (fun x => ⟨(((holoSmooth hu hf).restrict_scalars ℝ).contDiffAt
        (hu.mem_nhds x.property)).smul contDiffAt_const,by intro c v; simp [val]⟩)
    have hv' : Valid A 0 0 true (liftForm (V := U) A (coord n) b) := by
      intro x m d hd hx
      obtain ⟨h1,h2,_,h4⟩ := hv x m d hd hx
      refine ⟨h1,h2,fun _ => ?_,h4⟩
      let c : Alt m 0 := ContinuousAlternatingMap.constOfIsEmpty ℝ (Cn m) (Fin 0) (1 : ℂ)
      have diff := changeDiff hd he hx (show x.val ∈ (coord n).source from trivial)
      have mem : (coord n ∘ d.symm) (d x.val) ∈ U := by
        rw [Function.comp_apply,d.left_inv hx]
        exact x.property
      have df := ((holomorphicIff hu).mp hf).differentiableAt (hu.mem_nhds mem)
      apply ((df.comp _ diff).smul (differentiableAt_const c)).congr_of_eventuallyEq
      apply nearby hd x hx
      intro y hy
      rw [rep_at _ hd y hy]
      ext v
      change b y.val _ = f ((coord n ∘ d.symm) (d y.val)) * 1
      rw [val,Function.comp_apply,d.left_inv hy,mul_one]
      rfl
    obtain ⟨s,hs⟩ := (P.image U _).mpr hv'
    refine ⟨s,fun x => ?_,fun t ht => P.inj U ?_⟩
    · rw [hs]
      exact val _ _
    rw [hs]
    funext x m D
    obtain ⟨d,hd,hx⟩ := D
    have h := ((P.image U _).mp ⟨t,rfl⟩) x m d hd hx
    rw [h.2.2.2 n (coord n) he trivial]
    ext v
    simp only [liftForm,ContinuousAlternatingMap.compContinuousLinearMap_apply,val]
    exact (congrArg (P.ev U t x n ⟨coord n,he,trivial⟩)
      (by funext i; exact Fin.elim0 i)).trans (ht x)
  · rintro ⟨s,hs,_⟩
    let L : Alt n 0 →L[ℂ] ℂ :=
      { toFun := fun a => a 0
        map_add' := by intros; rfl
        map_smul' := by intros; rfl
        cont := by fun_prop }
    apply (holomorphicIff U.isOpen).mpr
    intro x hx
    have h := ((P.image U _).mp ⟨s,rfl⟩) ⟨x,hx⟩ n (coord n) he trivial
    apply DifferentiableAt.differentiableWithinAt
    apply (L.differentiableAt.comp _ (h.2.2.1 rfl)).congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    change f y = rep A (P.ev U s) (coord n) he (coord n y) 0
    rw [rep_at _ he (⟨y,hy⟩ : U) trivial]
    exact (hs ⟨y,hy⟩).symm

theorem vanishing : Expected := by
  intro n
  refine ⟨⟨standard n,rfl,HEq.rfl⟩,?_⟩
  intro A he C
  constructor
  · intro Q
    let K : Fin n → Set ℂ := fun i => {z | z.re ∈ Set.Icc (Q.val.1 i).re (Q.val.2 i).re ∧
      z.im ∈ Set.Icc (Q.val.1 i).im (Q.val.2 i).im}
    have eq : blockSet Q = box K := by ext; simp [blockSet,box,Set.pi,K]
    apply Eq.mpr (congrArg (fun T : Set (ambient n) => Acyclic (inverseImage T C.omega.sheaf)) eq)
    exact productAcyclic he C K (fun _ => isCompact_Icc.reProdIm isCompact_Icc)
  · intro Q
    have eq : planarBlockSet Q = box (fun i => (Q i).val) := by
      ext; simp [planarBlockSet,box,Set.pi]
    apply Eq.mpr (congrArg (fun T : Set (ambient n) => Acyclic (inverseImage T C.omega.sheaf)) eq)
    exact productAcyclic he C _ (fun i => (Q i).property.1)
end FourVolumes.AN05.BlockHolomorphic
