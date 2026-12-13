import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricCharts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR01
import Batteries.Tactic.OpenPrivate

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace GeoVolumeTwo.ToricCharts
open Toric AddMonoidAlgebra
universe u

theorem surjection : ToricChartsSpec.surjection.{u} := by
  intro k _ N _ h σ τ hs ht h₁ h₂
  obtain ⟨e,hz,hp,hn⟩ := ConeDual.separator h hs ht h₁ h₂
  have he : e ∈ chartMonoid σ := by
    intro x hx
    by_cases hy : x ∈ τ
    · exact (hz x ⟨hx,hy⟩).ge
    · exact (hp x ⟨hx,hy⟩).le
  have he' : -e ∈ chartMonoid τ := by
    intro x hx
    change 0 ≤ extendCharacter N (-e) x
    rw [map_neg, LinearMap.neg_apply, neg_nonneg]
    by_cases hy : x ∈ σ
    · exact (hz x ⟨hy,hx⟩).le
    · exact (hn x ⟨hx,hy⟩).le
  intro p
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | single m c =>
    obtain ⟨n,hmem⟩ := Gordan.shift hs.1 he m.val (by
      intro x hx hzero
      apply m.property x
      exact ⟨hx,by_contra fun hy => (hp x ⟨hx,hy⟩).ne' hzero⟩)
    let a : chartMonoid σ := ⟨_,hmem⟩
    let b : chartMonoid τ := ⟨_,(chartMonoid τ).nsmul_mem he' n⟩
    refine ⟨single a c ⊗ₜ[k] single b (1:k),?_⟩
    unfold overlapMap
    rw [Algebra.TensorProduct.lift_tmul]
    simp only [restrictRing, mapDomainAlgHom_apply, mapDomain_single, single_mul_single, mul_one]
    congr 1
    apply Subtype.ext
    change m.val + n • e + n • (-e) = m.val
    rw [smul_neg,add_neg_cancel_right]

variable {N : Type u} [AddCommGroup N] {σ τ ρ : Set (RealSpace N)}
  (k : Type u) [Field k]

lemma faceMap_comp (a : ρ ⊆ τ) (b : τ ⊆ σ) :
    faceMap k a ≫ faceMap k b = faceMap k (a.trans b) := by
  unfold faceMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change mapDomain _ (mapDomain _ x) = mapDomain _ x
  induction x using AddMonoidAlgebra.induction_linear <;> simp_all only [mapDomain_add, mapDomain_single, mapDomain_zero]; rfl

lemma faceMap_id : faceMap k (Set.Subset.refl σ) = 𝟙 _ := by
  unfold faceMap
  rw [← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change mapDomain _ x = x
  induction x using AddMonoidAlgebra.induction_linear <;> simp_all only [mapDomain_add, mapDomain_single, mapDomain_zero]; rfl

lemma faceMap_over (a : τ ⊆ σ) :
    faceMap k a ≫ (chartOver k σ).hom = (chartOver k τ).hom := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (restrictRing k a).comp_algebraMap

open private clearDenoms from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR01

/-- Any integral exposing character gives the same open immersion. -/
lemma exposed (hs : RationalPolyhedral σ) (i : τ ⊆ σ) (e : chartMonoid σ)
    (he : ∀ x ∈ σ, extendCharacter N e.val x = 0 ↔ x ∈ τ) :
    IsOpenImmersion (faceMap k i) ∧ Set.range (faceMap k i) =
      (PrimeSpectrum.basicOpen (single e (1:k)) : Set (PrimeSpectrum (chartRing k σ))) := by
  let j := AddSubmonoid.inclusion (show chartMonoid σ ≤ chartMonoid τ from
    fun _ hm x hx => hm x (i hx))
  let F := (restrictRing k i).toRingHom
  let S := Submonoid.powers (single e (1:k))
  let := F.toAlgebra
  have hu : IsUnit (F (single e 1)) := by
    have hn : -e.val ∈ chartMonoid τ := by
      intro x hx
      change 0 ≤ extendCharacter N (-e.val) x
      rw [map_neg, LinearMap.neg_apply, (he x (i hx)).mpr hx, neg_zero]
    let b : chartMonoid τ := ⟨_,hn⟩
    refine isUnit_iff_exists_inv.mpr ⟨single b 1,?_⟩
    change mapDomain j (single e (1:k)) * single b 1 = 1
    rw [mapDomain_single,single_mul_single,show j e + b = 0 from Subtype.ext (add_neg_cancel _),
      mul_one]
    rfl
  have : IsLocalization.Away (single e (1:k)) (chartRing k τ) := by
    change IsLocalization S (chartRing k τ)
    constructor
    constructor
    · rintro ⟨_,n,rfl⟩
      change IsUnit (F (_ ^ n))
      rw [map_pow]
      exact hu.pow n
    · apply clearDenoms F S
      intro m c
      obtain ⟨n,hn⟩ := Gordan.shift hs e.property m.val
        (fun x hx h => m.property x ((he x hx).mp h))
      let a : chartMonoid σ := ⟨_,hn⟩
      refine ⟨(single a c, ⟨single e 1 ^ n,n,rfl⟩),?_⟩
      change single m c * mapDomain j (single e (1:k) ^ n) = mapDomain j (single a c)
      rw [single_pow,one_pow,mapDomain_single,mapDomain_single,single_mul_single,mul_one,
        show m + j (n • e) = j a from Subtype.ext rfl]
    · intro x y eq
      have inj : Function.Injective j := fun _ _ h =>
        Subtype.ext (congrArg (fun m : chartMonoid τ => m.val) h)
      exact ⟨1,congrArg ((1 : S).val * ·) (mapDomain_injective (R := k) inj eq)⟩
  exact ⟨IsOpenImmersion.of_isLocalization (S := chartRing k τ) (single e (1:k)),
    PrimeSpectrum.localization_away_comap_range (chartRing k τ) (single e (1:k))⟩

variable {Δ : Set (Set (RealSpace N))}

lemma exposing (H : IsFan Δ) (s : σ ∈ Δ) (t : τ ∈ Δ) (i : τ ⊆ σ) :
    ∃ e : chartMonoid σ, ∀ x ∈ σ, extendCharacter N e.val x = 0 ↔ x ∈ τ := by
  have h := (H.2.1.2.2.2 σ s τ t).1
  rw [Set.inter_eq_self_of_subset_right i] at h
  obtain ⟨_,e,he,hz,hp⟩ := ConeDual.expose H.1 (H.2.1.2.1 σ s).1 h
  exact ⟨⟨e,he⟩,fun x hx => ⟨fun h0 => by_contra fun hy => (hp x ⟨hx,hy⟩).ne' h0,hz x⟩⟩

lemma common (H : IsFan Δ) (s : σ ∈ Δ) (t : τ ∈ Δ) : σ ∩ τ ∈ Δ :=
  H.2.1.2.2.1 σ s _ (H.2.1.2.2.2 σ s τ t).1

lemma inter_range (H : IsFan Δ) (s : σ ∈ Δ) (t : τ ∈ Δ) (r : ρ ∈ Δ)
    (i : τ ⊆ σ) (j : ρ ⊆ σ) :
    Set.range (faceMap k i) ∩ Set.range (faceMap k j) =
      Set.range (faceMap k (show τ ∩ ρ ⊆ σ from Set.inter_subset_left.trans i)) := by
  obtain ⟨a,ha⟩ := exposing H s t i
  obtain ⟨b,hb⟩ := exposing H s r j
  have h (x) (hx : x ∈ σ) : extendCharacter N (a+b).val x = 0 ↔ x ∈ τ ∩ ρ := by
    change extendCharacter N (a.val+b.val) x = 0 ↔ _
    rw [map_add,LinearMap.add_apply,add_eq_zero_iff_of_nonneg
      (show 0 ≤ extendCharacter N a.val x from a.property x hx)
      (show 0 ≤ extendCharacter N b.val x from b.property x hx), ha x hx,hb x hx]
    rfl
  have hs := (H.2.1.2.1 σ s).1
  rw [(exposed k hs i a ha).2,(exposed k hs j b hb).2,
    (exposed k hs (Set.inter_subset_left.trans i) (a+b) h).2]
  have eq := PrimeSpectrum.basicOpen_mul (single a (1:k)) (single b 1)
  rw [single_mul_single,mul_one] at eq
  rw [eq]
  rfl

def diagram (Δ : Set (Set (RealSpace N))) : Δ ⥤ Scheme.{u} where
  obj s := chartSpec k s.val
  map f := faceMap k (leOfHom f)
  map_id _ := faceMap_id k
  map_comp f g := (faceMap_comp k (leOfHom f) (leOfHom g)).symm

lemma diagram_open (H : IsFan Δ) {i j : Δ} (f : i ⟶ j) :
    IsOpenImmersion ((diagram k Δ).map f) := by
  obtain ⟨a,ha⟩ := exposing H j.property i.property (leOfHom f)
  exact (exposed k (H.2.1.2.1 _ j.property).1 (leOfHom f) a ha).1

lemma directed (H : IsFan Δ) : (diagram k Δ ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro i j s f g x y h
  let l : Δ := ⟨i.val ∩ j.val,common H i.property j.property⟩
  let a : l ⟶ i := homOfLE Set.inter_subset_left
  let b : l ⟶ j := homOfLE Set.inter_subset_right
  let D := diagram k Δ
  change D.map f x = D.map g y at h
  have mem : D.map f x ∈ Set.range (D.map (a ≫ f)) :=
    (inter_range k H s.property i.property j.property (leOfHom f) (leOfHom g)) ▸
      (show D.map f x ∈ Set.range (D.map f) ∩ Set.range (D.map g) from
        ⟨⟨x,rfl⟩,⟨y,h.symm⟩⟩)
  obtain ⟨z,hz⟩ := mem
  have : IsOpenImmersion (D.map f) := diagram_open k H f
  have : IsOpenImmersion (D.map g) := diagram_open k H g
  refine ⟨l,a,b,z,(D.map f).isOpenEmbedding.injective ?_,(D.map g).isOpenEmbedding.injective ?_⟩
  · rw [D.map_comp] at hz
    exact hz
  · rw [Subsingleton.elim (a ≫ f) (b ≫ g),D.map_comp] at hz
    exact hz.trans h

def structureCocone (Δ : Set (Set (RealSpace N))) : Cocone (diagram k Δ) where
  pt := Spec (CommRingCat.of k)
  ι := {
    app := fun i => (chartOver k i.val).hom
    naturality := by
      intro i j f
      exact (faceMap_over k (show i.val ⊆ j.val from leOfHom f)).trans
        (Category.comp_id (chartOver k i.val).hom).symm }

theorem glue : ToricChartsSpec.glue.{u} := by
  intro k _ N _ Δ H
  let D := diagram k Δ
  have op : ∀ {i j : Δ} (f : i ⟶ j), IsOpenImmersion (D.map f) := diagram_open k H
  have dir : (D ⋙ Scheme.forget).IsLocallyDirected := directed k H
  refine ⟨⟨H,Over.mk (colimit.desc D (structureCocone k Δ)),
    fun σ h => colimit.ι D ⟨σ,h⟩, fun σ h => colimit.ι_desc (structureCocone k Δ) ⟨σ,h⟩,
    fun σ h => Scheme.IsLocallyDirected.instIsOpenImmersionι D ⟨σ,h⟩,?_,?_,?_⟩⟩
  · intro x
    obtain ⟨i,y,e⟩ := (Scheme.IsLocallyDirected.openCover D).exists_eq x
    exact ⟨i.val,i.property,y,e⟩
  · intro σ h τ ht e
    exact colimit.w D (homOfLE (show (⟨τ,ht⟩ : Δ) ≤ ⟨σ,h⟩ from e))
  · intro σ h τ ht
    let i : Δ := ⟨σ,h⟩
    let j : Δ := ⟨τ,ht⟩
    let l : Δ := ⟨σ ∩ τ,common H h ht⟩
    let a : l ⟶ i := homOfLE Set.inter_subset_left
    let b : l ⟶ j := homOfLE Set.inter_subset_right
    change Set.range (colimit.ι D i) ∩ Set.range (colimit.ι D j) = Set.range (colimit.ι D l)
    ext x
    constructor
    · rintro ⟨⟨y,rfl⟩,⟨z,hz⟩⟩
      obtain ⟨m,f,g,w,hw,_⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff D).mp hz.symm
      let c : m ⟶ l := homOfLE (Set.subset_inter (leOfHom f) (leOfHom g))
      refine ⟨D.map c w,?_⟩
      rw [← Scheme.Hom.comp_apply,colimit.w,← hw,← Scheme.Hom.comp_apply,colimit.w]
    · rintro ⟨y,rfl⟩
      exact ⟨⟨D.map a y,by rw [← Scheme.Hom.comp_apply,colimit.w]⟩,
        ⟨D.map b y,by rw [← Scheme.Hom.comp_apply,colimit.w]⟩⟩

variable {k} {l : Type u} [Field l] {P : Type u} [AddCommGroup P]
  {Θ : Set (Set (RealSpace P))} {α β : Set (RealSpace P)}

def atlasCover (A : Atlas k Δ) : A.X.left.OpenCover where
  I₀ := Δ
  X i := chartSpec k i.val
  f i := A.j i.val i.property
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_,fun i => A.immersion _ _⟩
    intro x
    obtain ⟨s,h,y,hy⟩ := A.covers x
    exact ⟨⟨s,h⟩,y,hy⟩

set_option backward.isDefEq.respectTransparency false in
lemma atlasDesc (A : Atlas k Δ) {Y : Scheme.{u}}
    (p : ∀ s ∈ Δ, chartSpec k s ⟶ Y)
    (hp : ∀ s hs t ht (i : t ⊆ s), faceMap k i ≫ p s hs = p t ht) :
    ∃! q : A.X.left ⟶ Y, ∀ s hs, A.j s hs ≫ q = p s hs := by
  let U := atlasCover A
  let f : ∀ i : U.I₀, U.X i ⟶ Y := fun i => p i.val i.property
  have h : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ f i = pullback.snd _ _ ≫ f j := by
    intro i j
    let a := U.f i
    let b := U.f j
    let c := A.j _ (common A.fan i.property j.property)
    have : IsOpenImmersion c := A.immersion _ _
    have e : Set.range (pullback.fst a b ≫ a) ⊆ Set.range c := by
      change _ ⊆ Set.range (A.j _ _)
      rw [← A.overlap _ i.property _ j.property]
      rintro _ ⟨x,rfl⟩
      exact ⟨⟨pullback.fst a b x,rfl⟩,⟨pullback.snd a b x,by
        rw [pullback.condition]; rfl⟩⟩
    let d := IsOpenImmersion.lift c _ e
    have hd : d ≫ c = pullback.fst a b ≫ a := IsOpenImmersion.lift_fac _ _ _
    have ha : d ≫ faceMap k (show i.val ∩ j.val ⊆ i.val from Set.inter_subset_left) =
        pullback.fst a b := by
      apply (cancel_mono a).mp
      rw [Category.assoc, show faceMap k Set.inter_subset_left ≫ a = c from A.restrict _ i.property _ (common A.fan i.property j.property) _,hd]
    have hb : d ≫ faceMap k (show i.val ∩ j.val ⊆ j.val from Set.inter_subset_right) =
        pullback.snd a b := by
      apply (cancel_mono b).mp
      rw [Category.assoc, show faceMap k Set.inter_subset_right ≫ b = c from A.restrict _ j.property _ (common A.fan i.property j.property) _,hd,pullback.condition]
    change pullback.fst a b ≫ p _ _ = pullback.snd a b ≫ p _ _
    rw [← ha,← hb,Category.assoc,Category.assoc,hp _ _ _ (common A.fan i.property j.property),
      hp _ _ _ (common A.fan i.property j.property)]
  refine ⟨U.glueMorphisms f h,fun s hs => U.ι_glueMorphisms f h ⟨s,hs⟩,?_⟩
  intro q hq
  exact U.hom_ext _ _ fun i => (hq _ i.property).trans (U.ι_glueMorphisms f h i).symm

variable (a : l →+* k) (f : N →ₗ[ℤ] P)

lemma dual_mem (h : Set.MapsTo (realMap f) σ α) (m : chartMonoid α) :
    m.val.comp f ∈ chartMonoid σ := by
  intro x hx
  have eq : extendCharacter N (m.val.comp f) x =
      extendCharacter P m.val (realMap f x) := by
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul r n => rfl
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  change 0 ≤ extendCharacter N (m.val.comp f) x
  rw [eq]
  exact m.property _ (h hx)

def dualMonoid (h : Set.MapsTo (realMap f) σ α) : chartMonoid α →+ chartMonoid σ where
  toFun m := ⟨_,dual_mem f h m⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

def dualRing (h : Set.MapsTo (realMap f) σ α) : chartRing l α →+* chartRing k σ :=
  (mapDomainRingHom k (dualMonoid f h)).comp (mapRingHom (chartMonoid α) a)

def dualChart (h : Set.MapsTo (realMap f) σ α) : chartSpec k σ ⟶ chartSpec l α :=
  Spec.map (CommRingCat.ofHom (dualRing a f h))

lemma dual_single (h : Set.MapsTo (realMap f) σ α) (m : chartMonoid α) (c : l) :
    dualRing a f h (single m c) = single (dualMonoid f h m) (a c) := by
  unfold dualRing
  rw [RingHom.comp_apply,mapRingHom_single]
  exact mapDomain_single

lemma dual_naturality (h : Set.MapsTo (realMap f) σ α)
    (g : Set.MapsTo (realMap f) τ β) (i : τ ⊆ σ) (j : β ⊆ α) :
    faceMap k i ≫ dualChart a f h = dualChart a f g ≫ faceMap l j := by
  unfold dualChart faceMap
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    change restrictRing k i (dualRing a f h (single m c)) =
      dualRing a f g (restrictRing l j (single m c))
    simp only [restrictRing,dual_single,mapDomainAlgHom_apply,mapDomain_single]
    rfl

lemma dual_agree (B : Atlas l Θ) (u : α ∈ Θ) (v : β ∈ Θ)
    (h : Set.MapsTo (realMap f) σ α) (g : Set.MapsTo (realMap f) τ β) (i : τ ⊆ σ) :
    faceMap k i ≫ dualChart a f h ≫ B.j α u = dualChart a f g ≫ B.j β v := by
  have w := common B.fan u v
  have r : Set.MapsTo (realMap f) τ (α ∩ β) := fun _ hx => ⟨h (i hx),g hx⟩
  have d := dual_naturality a f g r (Set.Subset.refl _) Set.inter_subset_right
  rw [faceMap_id,Category.id_comp] at d
  rw [← Category.assoc,dual_naturality a f h r i Set.inter_subset_left,
    Category.assoc,B.restrict _ u _ w,d,Category.assoc,B.restrict _ v _ w]

def Chartwise (A : Atlas k Δ) (B : Atlas l Θ) (p : A.X.left ⟶ B.X.left) : Prop :=
  ∀ σ hs α ht (h : Set.MapsTo (realMap f) σ α),
    A.j σ hs ≫ p = dualChart a f h ≫ B.j α ht

lemma atlasMap (A : Atlas k Δ) (B : Atlas l Θ) (hf : Compatible f Δ Θ) :
    ∃! p, Chartwise a f A B p := by
  choose t ht h using hf
  let q := fun s hs => dualChart a f (h s hs) ≫ B.j _ (ht s hs)
  obtain ⟨p,hp,hu⟩ := atlasDesc A q fun s hs r hr =>
    dual_agree a f B (ht s hs) (ht r hr) (h s hs) (h r hr)
  refine ⟨p,?_,fun p' hp' => hu p' fun s hs => hp' s hs _ (ht s hs) (h s hs)⟩
  intro s hs α u g
  have e := dual_agree a f B (ht s hs) u (h s hs) g (Set.Subset.refl s)
  rw [faceMap_id,Category.id_comp] at e
  exact (hp s hs).trans e

lemma chartwise_over (A : Atlas k Δ) (B : Atlas l Θ) (hf : Compatible f Δ Θ)
    (p : A.X.left ⟶ B.X.left) (hp : Chartwise a f A B p) :
    p ≫ B.X.hom = A.X.hom ≫ Spec.map (CommRingCat.ofHom a) := by
  apply (atlasCover A).hom_ext
  intro i
  obtain ⟨t,ht,h⟩ := hf _ i.property
  change A.j _ i.property ≫ _ = A.j _ i.property ≫ _
  rw [← Category.assoc,hp _ i.property _ ht h,Category.assoc,B.over,← Category.assoc,A.over]
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change dualRing a f h (single 0 c) = single 0 (a c)
  rw [dual_single,map_zero]

lemma induced_chartwise (A : Model k Δ) (B : Model l Θ)
    (p : A.X.left ⟶ B.X.left) (hp : Induced A B a f p) :
    Chartwise a f A.toAtlas B.toAtlas p := by
  intro s hs t ht h
  obtain ⟨r,hr,e⟩ := hp.2.2.1 s hs t ht h
  have eq : r = dualRing a f h := by
    apply RingHom.ext
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single m c =>
      obtain ⟨_,hm⟩ := hr m c
      rw [dual_single,hm]
      rfl
  subst r
  exact e

lemma induced_unique (A : Model k Δ) (B : Model l Θ)
    (p q : A.X.left ⟶ B.X.left) (hp : Induced A B a f p) (hq : Induced A B a f q) : p = q :=
  (atlasMap a f A.toAtlas B.toAtlas hp.1).unique
    (induced_chartwise a f A B p hp) (induced_chartwise a f A B q hq)

open CartesianMonoidalCategory MonObj GrpObj
open scoped CategoryTheory.Obj

def torusMap : (torus k N).left ⟶ (torus l P).left :=
  Spec.map (CommRingCat.ofHom ((mapDomainRingHom k
    (Module.Dual.transpose f).toAddMonoidHom).comp (mapRingHom (Character P) a)))

lemma torus_id (k : Type u) [Field k] (N : Type u) [AddCommGroup N] :
    torusMap (RingHom.id k) (LinearMap.id : N →ₗ[ℤ] N) = 𝟙 _ := by
  unfold torusMap
  change Spec.map _ = 𝟙 (Spec _)
  rw [← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    change mapDomain _ (mapRingHom _ _ (single m c)) = single m c
    rw [mapRingHom_single,mapDomain_single]
    rfl

lemma compatible_id {Δ' : Set (Set (RealSpace N))} (sub : Δ ⊆ Δ') :
    Compatible LinearMap.id Δ Δ' := by
  intro σ hs
  refine ⟨σ,sub hs,?_⟩
  rw [realMap,LinearMap.baseChange_id]
  exact fun _ hx => hx

set_option backward.isDefEq.respectTransparency false in
theorem identity : ToricChartsSpec.identity.{u} := by
  intro k _ N _ Δ A
  let := A.group
  let := A.action
  refine ⟨compatible_id (Set.Subset.refl _),?_,?_,?_,?_⟩
  · change 𝟙 _ ≫ _ = _ ≫ Spec.map (𝟙 _)
    rw [Spec.map_id,Category.comp_id,Category.id_comp]
  · intro s hs t ht h
    rw [realMap,LinearMap.baseChange_id] at h
    have i : s ⊆ t := fun _ hx => h hx
    refine ⟨(restrictRing k i).toRingHom,?_,?_⟩
    · intro m c
      refine ⟨fun x hx => m.property x (i hx),?_⟩
      exact mapDomain_single
    · rw [Category.comp_id]
      exact (A.restrict _ ht _ hs i).symm
  · change _ ≫ 𝟙 _ = torusMap _ _ ≫ _
    rw [torus_id,Category.id_comp,Category.comp_id]
  · intro Z W e g g' hg
    change g.left ≫ torusMap _ _ = _ at hg
    rw [torus_id,Category.comp_id] at hg
    have he : e ≫ W.hom = Z.hom := by
      rw [← Over.w g',← Category.assoc,← hg,Over.w g]
    let d : Z ⟶ W := Over.homMk e he
    have eq : g = d ≫ g' := Over.OverMorphism.ext hg
    constructor
    · intro x y hx
      rw [Category.comp_id] at hx ⊢
      have ex : x = d ≫ y := Over.OverMorphism.ext hx
      rw [eq,ex,← comp_lift,Category.assoc]
      rfl
    · intro s t hs
      change s.left ≫ torusMap _ _ = _ at hs
      change (g * s).left ≫ torusMap _ _ = _
      rw [torus_id,Category.comp_id] at hs ⊢
      have es : s = d ≫ t := Over.OverMorphism.ext hs
      rw [eq,es,← MonObj.comp_mul]
      rfl

variable {r : Type u} [Field r] {Q : Type u} [AddCommGroup Q]
  {Λ : Set (Set (RealSpace Q))} {δ : Set (RealSpace Q)}
  (b : r →+* l) (g : P →ₗ[ℤ] Q)

lemma maps_comp (h : Set.MapsTo (realMap f) σ α) (i : Set.MapsTo (realMap g) α δ) :
    Set.MapsTo (realMap (g.comp f)) σ δ := by
  rw [realMap,LinearMap.baseChange_comp]
  exact fun _ hx => i (h hx)

lemma compatible_comp (h : Compatible f Δ Θ) (i : Compatible g Θ Λ) :
    Compatible (g.comp f) Δ Λ := by
  intro s hs
  obtain ⟨t,ht,u⟩ := h s hs
  obtain ⟨d,hd,v⟩ := i t ht
  exact ⟨d,hd,maps_comp f g u v⟩

lemma dual_comp (h : Set.MapsTo (realMap f) σ α) (i : Set.MapsTo (realMap g) α δ) :
    dualChart a f h ≫ dualChart b g i =
      dualChart (a.comp b) (g.comp f) (maps_comp f g h i) := by
  unfold dualChart
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    change dualRing a f h (dualRing b g i (single m c)) = dualRing _ _ _ (single m c)
    rw [dual_single,dual_single,dual_single]
    rfl

lemma torus_comp : torusMap a f ≫ torusMap b g = torusMap (a.comp b) (g.comp f) := by
  unfold torusMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    change mapDomain _ (mapRingHom _ _ (mapDomain _ (mapRingHom _ _ (single m c)))) =
      mapDomain _ (mapRingHom _ _ (single m c))
    simp only [mapRingHom_single,mapDomain_single]
    rfl

lemma chartwise_comp (A : Atlas k Δ) (B : Atlas l Θ) (C : Atlas r Λ)
    (h : Compatible f Δ Θ) (i : Compatible g Θ Λ) (p : A.X.left ⟶ B.X.left)
    (q : B.X.left ⟶ C.X.left) (hp : Chartwise a f A B p) (hq : Chartwise b g B C q) :
    Chartwise (a.comp b) (g.comp f) A C (p ≫ q) := by
  intro s hs d hd w
  obtain ⟨t,ht,u⟩ := h s hs
  obtain ⟨d',hd',v⟩ := i t ht
  have e := dual_agree (a.comp b) (g.comp f) C hd' hd (maps_comp f g u v) w (Set.Subset.refl s)
  rw [faceMap_id,Category.id_comp] at e
  rw [← Category.assoc,hp _ hs _ ht u,Category.assoc,hq _ ht _ hd' v,
    ← Category.assoc,dual_comp,e]

lemma torus_over : torusMap a f ≫ (torus l P).hom =
    (torus k N).hom ≫ Spec.map (CommRingCat.ofHom a) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change mapDomain _ (mapRingHom _ _ (single 0 c)) = single 0 (a c)
  rw [mapRingHom_single,mapDomain_single,map_zero]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem composition : ToricChartsSpec.composition.{u} := by
  intro k l r _ _ _ N P Q _ _ _ Δ Θ Λ A B C a b f g p q hp hq
  let := A.group
  let := B.group
  let := C.group
  let := A.action
  let := B.action
  let := C.action
  have hf := compatible_comp f g hp.1 hq.1
  have hc := chartwise_comp a f b g A.toAtlas B.toAtlas C.toAtlas hp.1 hq.1 p q
    (induced_chartwise a f A B p hp) (induced_chartwise b g B C q hq)
  refine ⟨hf,chartwise_over _ _ _ _ hf _ hc,?_,?_,?_⟩
  · intro s hs t ht h
    exact ⟨dualRing _ _ h,fun m c => ⟨dual_mem _ h m,dual_single _ _ h m c⟩,hc s hs t ht h⟩
  · change _ = torusMap (a.comp b) (g.comp f) ≫ _
    rw [← torus_comp,← Category.assoc,hp.2.2.2.1,Category.assoc,hq.2.2.2.1,Category.assoc]
    rfl
  · intro Z W e t t' ht
    let V : SchemeOverRing l := Over.mk (Z.hom ≫ Spec.map (CommRingCat.ofHom a))
    let u : V ⟶ torus l P := Over.homMk (t.left ≫ torusMap a f)
      (by rw [Category.assoc,torus_over,← Category.assoc,Over.w]; rfl)
    have H := hp.2.2.2.2 Z V (𝟙 Z.left) t u (Category.id_comp _).symm
    change t.left ≫ torusMap (a.comp b) (g.comp f) = _ at ht
    rw [← torus_comp,← Category.assoc] at ht
    have I := hq.2.2.2.2 V W e u t' ht
    constructor
    · intro x y hx
      let z : V ⟶ B.X := Over.homMk (x.left ≫ p)
        (by rw [Category.assoc,hp.2.1,← Category.assoc,Over.w]; rfl)
      have h₁ := H.1 x z (Category.id_comp _).symm
      rw [Category.id_comp] at h₁
      rw [← Category.assoc] at hx ⊢
      rw [h₁]
      exact I.1 z y hx
    · intro x y hx
      let z : V ⟶ torus l P := Over.homMk (x.left ≫ torusMap a f)
        (by rw [Category.assoc,torus_over,← Category.assoc,Over.w]; rfl)
      have h₁ := H.2 x z (Category.id_comp _).symm
      rw [Category.id_comp] at h₁
      change x.left ≫ torusMap (a.comp b) (g.comp f) = _ at hx
      change (t * x).left ≫ torusMap (a.comp b) (g.comp f) = _
      rw [← torus_comp,← Category.assoc] at hx ⊢
      change (t * x).left ≫ torusMap a f = (u * z).left at h₁
      rw [h₁]
      exact I.2 z y hx

variable {Z : Scheme.{u}}

lemma read_map {R S : CommRingCat.{u}} (p : Z ⟶ Spec S) (φ : R ⟶ S) (c : R) :
    readChar (p ≫ Spec.map φ) c = readChar p (φ.hom c) := by
  unfold readChar
  have e := ΓSpec.adjunction.homEquiv_naturality_right_symm p φ.op
  exact congrArg (fun z => z.unop.hom c) e

lemma chart_ext (x y : Z ⟶ chartSpec k σ)
    (ho : x ≫ (chartOver k σ).hom = y ≫ (chartOver k σ).hom)
    (h : ∀ m : chartMonoid σ, readChar x (single m (1:k)) = readChar y (single m (1:k))) :
    x = y := by
  apply (ΓSpec.adjunction.homEquiv Z (Opposite.op (CommRingCat.of (chartRing k σ)))).symm.injective
  apply Quiver.Hom.unop_inj
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    have hc : readChar x (single 0 c) = readChar y (single 0 c) := by
      have e := congrArg (fun p => readChar p c) ho
      change readChar (A := CommRingCat.of k) (x ≫ Spec.map _) c = readChar (A := CommRingCat.of k) (y ≫ Spec.map _) c at e
      rw [read_map,read_map] at e
      exact e
    rw [show single m c = single 0 c * single m (1:k) by rw [single_mul_single,zero_add,_root_.mul_one],
      map_mul,map_mul]
    exact congrArg₂ (· * ·) hc (h m)

lemma chartwise_torus (A : Model k Δ) (B : Model l Θ) (hf : Compatible f Δ Θ)
    (p : A.X.left ⟶ B.X.left) (hp : Chartwise a f A.toAtlas B.toAtlas p) :
    A.embedding.left ≫ p = torusMap a f ≫ B.embedding.left := by
  obtain ⟨t,ht,h⟩ := hf _ A.fan.2.2
  rw [← A.onChart _ A.fan.2.2,Category.assoc,hp _ _ _ ht h,← B.onChart _ ht,
    ← Category.assoc,← Category.assoc]
  congr 1
  unfold dualChart torusMap
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    change inclusion k _ (dualRing a f h (single m c)) =
      mapDomain _ (mapRingHom _ _ (inclusion l _ (single m c)))
    rw [dual_single,inclusion_single,inclusion_single,mapRingHom_single,mapDomain_single]
    rfl

lemma dual_over (h : Set.MapsTo (realMap f) σ α) :
    dualChart a f h ≫ (chartOver l α).hom =
      (chartOver k σ).hom ≫ Spec.map (CommRingCat.ofHom a) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change dualRing a f h (single 0 c) = single 0 (a c)
  rw [dual_single,map_zero]

def changeBasePoint {X U : SchemeOverRing k} {V : SchemeOverRing l}
    (p : U.left ⟶ V.left) (hp : p ≫ V.hom = U.hom ≫ Spec.map (CommRingCat.ofHom a))
    (x : X ⟶ U) : (Over.map (Spec.map (CommRingCat.ofHom a))).obj X ⟶ V :=
  Over.homMk (x.left ≫ p) (by rw [Category.assoc,hp,← Category.assoc,Over.w]; rfl)

lemma dual_read (h : Set.MapsTo (realMap f) σ α) (x : Z ⟶ chartSpec k σ) (m : chartMonoid α) :
    readChar (x ≫ dualChart a f h) (single m (1:l)) =
      readChar x (single (dualMonoid f h m) (1:k)) := by
  unfold dualChart
  rw [read_map]
  change readChar x (dualRing a f h (single m 1)) = _
  rw [dual_single,map_one]

lemma torus_read (x : Z ⟶ (torus k N).left) (m : Character P) :
    readChar (x ≫ torusMap a f) (chi l m) = readChar x (chi k (m.comp f)) := by
  unfold torusMap chi
  rw [read_map]
  change readChar x (mapDomain _ (mapRingHom _ _ (single m 1))) = _
  rw [mapRingHom_single,mapDomain_single,map_one]
  rfl

def chartIn (A : Atlas k Δ) (s : σ ∈ Δ) : chartOver k σ ⟶ A.X :=
  Over.homMk (A.j σ s) (A.over σ s)

abbrev act (A : Model k Δ) {U : SchemeOverRing k} (t : U ⟶ torus k N) (x : U ⟶ A.X) :
    U ⟶ A.X :=
  letI := A.group
  letI := A.action
  lift t x ≫ leftMap (torus k N) A.X

lemma act_pre (A : Model k Δ) {U V : SchemeOverRing k} (e : V ⟶ U)
    (t : U ⟶ torus k N) (x : U ⟶ A.X) :
    act A (e ≫ t) (e ≫ x) = e ≫ act A t x := by
  unfold act
  rw [← comp_lift, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
lemma local_equivariant (A : Model k Δ) (B : Model l Θ)
    (p : A.X.left ⟶ B.X.left) (hp : Chartwise a f A.toAtlas B.toAtlas p)
    (s : σ ∈ Δ) (u : α ∈ Θ) (h : Set.MapsTo (realMap f) σ α)
    {U : SchemeOverRing k} (t : U ⟶ torus k N) (x : U ⟶ chartOver k σ) :
    (act A t (x ≫ chartIn A.toAtlas s)).left ≫ p =
      (act B (changeBasePoint a (torusMap a f) (torus_over a f) t)
        (changeBasePoint a (dualChart a f h) (dual_over a f h) x ≫ chartIn B.toAtlas u)).left := by
  let V := (Over.map (Spec.map (CommRingCat.ofHom a))).obj U
  let t' : V ⟶ torus l P := changeBasePoint a (torusMap a f) (torus_over a f) t
  let x' : V ⟶ chartOver l α := changeBasePoint a (dualChart a f h) (dual_over a f h) x
  obtain ⟨y,ey,hy⟩ := A.coaction σ s U t x
  obtain ⟨z,ez,hz⟩ := B.coaction α u V t' x'
  have eq : y.left ≫ dualChart a f h = z.left := by
    apply chart_ext
    · rw [Category.assoc,dual_over,← Category.assoc,Over.w,Over.w]
      rfl
    · intro m
      rw [dual_read,hy,hz]
      change _ = readChar (t.left ≫ torusMap a f) (chi l m.val) *
        readChar (x.left ≫ dualChart a f h) (single m (1:l))
      rw [torus_read,dual_read]
      rfl
  change y.left ≫ A.j σ s = (act A t (x ≫ chartIn A.toAtlas s)).left at ey
  change z.left ≫ B.j α u = (act B t' (x' ≫ chartIn B.toAtlas u)).left at ez
  rw [← ey,Category.assoc,hp _ s _ u h,← Category.assoc,eq]
  exact ez

set_option backward.isDefEq.respectTransparency false in
lemma equivariant_on_chart (A : Model k Δ) (B : Model l Θ)
    (p : A.X.left ⟶ B.X.left) (hp : Chartwise a f A.toAtlas B.toAtlas p)
    (s : σ ∈ Δ) (u : α ∈ Θ) (h : Set.MapsTo (realMap f) σ α)
    {U : SchemeOverRing k} {W : SchemeOverRing l}
    (e : U.left ⟶ W.left) (t : U ⟶ torus k N) (t' : W ⟶ torus l P)
    (ht : t.left ≫ torusMap a f = e ≫ t'.left)
    (x : U ⟶ chartOver k σ) (y : W ⟶ B.X) (hx : x.left ≫ A.j σ s ≫ p = e ≫ y.left) :
    (act A t (x ≫ chartIn A.toAtlas s)).left ≫ p = e ≫ (act B t' y).left := by
  rw [local_equivariant a f A B p hp s u h]
  let V := (Over.map (Spec.map (CommRingCat.ofHom a))).obj U
  let d : V ⟶ W := Over.homMk e (by
    rw [← Over.w t',← Category.assoc,← ht,Category.assoc,torus_over,← Category.assoc,Over.w]
    rfl)
  have et : changeBasePoint a (torusMap a f) (torus_over a f) t = d ≫ t' :=
    Over.OverMorphism.ext ht
  have ex : changeBasePoint a (dualChart a f h) (dual_over a f h) x ≫ chartIn B.toAtlas u =
      d ≫ y := by
    apply Over.OverMorphism.ext
    rw [hp _ s _ u h,← Category.assoc] at hx
    exact hx
  rw [et,ex,act_pre]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma chartwise_equivariant (A : Model k Δ) (B : Model l Θ) (hf : Compatible f Δ Θ)
    (p : A.X.left ⟶ B.X.left) (hp : Chartwise a f A.toAtlas B.toAtlas p)
    {U : SchemeOverRing k} {W : SchemeOverRing l}
    (e : U.left ⟶ W.left) (t : U ⟶ torus k N) (t' : W ⟶ torus l P)
    (ht : t.left ≫ torusMap a f = e ≫ t'.left)
    (x : U ⟶ A.X) (y : W ⟶ B.X) (hx : x.left ≫ p = e ≫ y.left) :
    (act A t x).left ≫ p = e ≫ (act B t' y).left := by
  apply Scheme.Cover.hom_ext ((atlasCover A.toAtlas).pullback₁ x.left)
  intro i
  let j := A.j _ i.property
  let V : SchemeOverRing k := Over.mk (pullback.fst x.left j ≫ U.hom)
  let d : V ⟶ U := Over.homMk (pullback.fst x.left j) rfl
  let z : V ⟶ chartOver k i.val := Over.homMk (pullback.snd x.left j) (by
    rw [← A.over _ i.property,← Category.assoc,← pullback.condition,Category.assoc,Over.w]
    rfl)
  have hz : z ≫ chartIn A.toAtlas i.property = d ≫ x :=
    Over.OverMorphism.ext (pullback.condition (f := x.left) (g := j)).symm
  obtain ⟨α,u,h⟩ := hf _ i.property
  have et : (d ≫ t).left ≫ torusMap a f = (d.left ≫ e) ≫ t'.left := by
    rw [Over.comp_left,Category.assoc,ht,Category.assoc]
  have ex : z.left ≫ j ≫ p = (d.left ≫ e) ≫ y.left := by
    change pullback.snd x.left j ≫ j ≫ p = _
    rw [← pullback.condition_assoc,hx,Category.assoc]
    rfl
  have E := equivariant_on_chart a f A B p hp i.property u h _ _ _ et z y ex
  rw [hz,act_pre,Over.comp_left,Category.assoc,Category.assoc] at E
  exact E

set_option backward.isDefEq.respectTransparency false in
lemma chartwise_induced (A : Model k Δ) (B : Model l Θ) (hf : Compatible f Δ Θ)
    (p : A.X.left ⟶ B.X.left) (hp : Chartwise a f A.toAtlas B.toAtlas p) :
    Induced A B a f p := by
  let := A.group
  let := B.group
  have hT := chartwise_torus a f A B hf p hp
  refine ⟨hf,chartwise_over _ _ _ _ hf _ hp,?_,hT,?_⟩
  · intro s hs t ht h
    exact ⟨dualRing _ _ h,fun m c => ⟨dual_mem _ h m,dual_single _ _ h m c⟩,hp s hs t ht h⟩
  intro U W e t t' ht
  have H := chartwise_equivariant a f A B hf p hp e t t' ht
  refine ⟨H,?_⟩
  intro x y hx
  change x.left ≫ torusMap a f = _ at hx
  have h := H (x ≫ A.embedding) (y ≫ B.embedding) (by
    rw [Over.comp_left,Over.comp_left,Category.assoc,hT,← Category.assoc,hx,Category.assoc])
  unfold act at h
  rw [A.translation,B.translation,Over.comp_left,Over.comp_left,Category.assoc,hT,
    ← Category.assoc,← Category.assoc e] at h
  have := B.openT
  exact (cancel_mono B.embedding.left).mp h

theorem maps : ToricChartsSpec.maps.{u} := by
  intro k l _ _ N P _ _ Δ Θ A B a f hf
  obtain ⟨p,hp,hu⟩ := atlasMap a f A.toAtlas B.toAtlas hf
  exact ⟨p,chartwise_induced a f A B hf p hp,fun q hq => hu q (induced_chartwise a f A B q hq)⟩

lemma subfan_restriction {Δ' : Set (Set (RealSpace N))} (A : Atlas k Δ) (B : Atlas k Δ')
    (sub : Δ ⊆ Δ') (p : A.X.left ⟶ B.X.left)
    (hp : Chartwise (RingHom.id k) LinearMap.id A B p) (s : σ ∈ Δ) :
    A.j σ s ≫ p = B.j σ (sub s) := by
  have h : Set.MapsTo (realMap (LinearMap.id : N →ₗ[ℤ] N)) σ σ := by
    rw [realMap,LinearMap.baseChange_id]
    exact fun _ hx => hx
  have e : dualChart (RingHom.id k) LinearMap.id h = 𝟙 _ := by
    unfold dualChart
    rw [← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single m c =>
      change dualRing _ _ _ (single m c) = single m c
      rw [dual_single]
      rfl
  rw [hp _ s _ (sub s) h,e,Category.id_comp]

lemma atlas_open {Δ' : Set (Set (RealSpace N))} (A : Atlas k Δ) (B : Atlas k Δ')
    (sub : Δ ⊆ Δ') (p : A.X.left ⟶ B.X.left)
    (hp : ∀ σ h, A.j σ h ≫ p = B.j σ (sub h)) : IsOpenImmersion p := by
  have loc (σ) (h : σ ∈ Δ) : IsOpenImmersion (A.j σ h ≫ p) := by
    rw [hp]
    exact B.immersion _ _
  have stalk (x : A.X.left) : IsIso (p.stalkMap x) := by
    obtain ⟨s,hs,y,rfl⟩ := A.covers x
    have := A.immersion s hs
    have e : IsIso ((A.j s hs ≫ p).stalkMap y) := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at e
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (p.stalkMap (A.j s hs y)) ((A.j s hs).stalkMap y) inferInstance e
  apply IsOpenImmersion.of_isIso_stalkMap
  refine .of_continuous_injective_isOpenMap p.continuous ?_ ?_
  · intro x y h
    obtain ⟨s,hs,v,rfl⟩ := A.covers x
    obtain ⟨t,ht,w,rfl⟩ := A.covers y
    have m : p (A.j s hs v) ∈ Set.range (B.j s (sub hs)) ∩ Set.range (B.j t (sub ht)) := by
      rw [← hp _ hs,← hp _ ht]
      exact ⟨⟨v,rfl⟩,⟨w,h.symm⟩⟩
    rw [B.overlap,← hp _ (common A.fan hs ht)] at m
    obtain ⟨z,hz⟩ := m
    have e : A.j _ (common A.fan hs ht) z ∈
        Set.range (A.j s hs) ∩ Set.range (A.j t ht) := by
      rw [A.overlap]
      exact ⟨z,rfl⟩
    obtain ⟨⟨v',ev⟩,⟨w',ew⟩⟩ := e
    have ev' : v' = v := (A.j s hs ≫ p).isOpenEmbedding.injective
      ((congrArg p ev).trans hz)
    have ew' : w' = w := (A.j t ht ≫ p).isOpenEmbedding.injective
      ((congrArg p ew).trans (hz.trans h))
    subst v'
    subst w'
    exact ev.trans ew.symm
  · intro U hU
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hs,y,rfl⟩ := A.covers x
    refine ⟨(A.j s hs ≫ p) '' (A.j s hs ⁻¹' U),?_,
      (A.j s hs ≫ p).isOpenEmbedding.isOpenMap _ (hU.preimage (A.j s hs).continuous),⟨y,hx,rfl⟩⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hz,rfl⟩

theorem subfan : ToricChartsSpec.subfan.{u} := by
  intro k _ N _ Δ Δ' A B sub
  obtain ⟨p,hp,_⟩ := maps A B (RingHom.id k) LinearMap.id (compatible_id sub)
  exact ⟨p,hp,atlas_open A.toAtlas B.toAtlas sub p fun _ h =>
    subfan_restriction _ _ sub p (induced_chartwise _ _ A B p hp) h⟩

def coeffMap (σ : Set (RealSpace N)) : chartSpec k σ ⟶ chartSpec l σ :=
  Spec.map (CommRingCat.ofHom (mapRingHom (chartMonoid σ) a))

open scoped AlgebraMonoidAlgebra in
lemma coeff_pullback (σ : Set (RealSpace N)) :
    IsPullback (coeffMap a σ) (chartOver k σ).hom (chartOver l σ).hom
      (Spec.map (CommRingCat.ofHom a)) := by
  let := a.toAlgebra
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout l (chartRing l σ) k (chartRing k σ))

lemma coeff_restrict (i : τ ⊆ σ) :
    faceMap k i ≫ coeffMap a σ = coeffMap a τ ≫ faceMap l i := by
  unfold faceMap coeffMap
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    change restrictRing k i (mapRingHom _ _ (single m c)) =
      mapRingHom _ _ (restrictRing l i (single m c))
    simp only [restrictRing,mapRingHom_single,mapDomainAlgHom_apply,mapDomain_single]

lemma coeff_chart (A : Atlas k Δ) (B : Atlas l Δ) (p : A.X.left ⟶ B.X.left)
    (hp : Chartwise a LinearMap.id A B p) (s : σ ∈ Δ) :
    A.j σ s ≫ p = coeffMap a σ ≫ B.j σ s := by
  have h : Set.MapsTo (realMap (LinearMap.id : N →ₗ[ℤ] N)) σ σ := by
    rw [realMap,LinearMap.baseChange_id]
    exact fun _ hx => hx
  rw [hp _ s _ s h]
  congr 1
  unfold dualChart coeffMap
  congr 2
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    rw [dual_single,mapRingHom_single]
    rfl

lemma coeff_compare (A : Atlas k Δ) (B : Atlas l Δ) (s : σ ∈ Δ) (t : τ ∈ Δ)
    (x : Z ⟶ chartSpec k σ) (y : Z ⟶ chartSpec k τ)
    (h : x ≫ coeffMap a σ ≫ B.j σ s = y ≫ coeffMap a τ ≫ B.j τ t)
    (e : x ≫ (chartOver k σ).hom = y ≫ (chartOver k τ).hom) :
    x ≫ A.j σ s = y ≫ A.j τ t := by
  have w := common B.fan s t
  have := B.immersion _ w
  have m : Set.range (x ≫ coeffMap a σ ≫ B.j σ s) ⊆ Set.range (B.j _ w) := by
    rw [← B.overlap _ s _ t]
    rintro _ ⟨z,rfl⟩
    refine ⟨⟨(x ≫ coeffMap a σ) z,rfl⟩,⟨(y ≫ coeffMap a τ) z,?_⟩⟩
    rw [h]
    rfl
  let d := IsOpenImmersion.lift (B.j _ w) _ m
  have hd : d ≫ B.j _ w = x ≫ coeffMap a σ ≫ B.j σ s := IsOpenImmersion.lift_fac _ _ _
  have aux {ρ : Set (RealSpace N)} (r : ρ ∈ Δ) (i : σ ∩ τ ⊆ ρ) (z : Z ⟶ chartSpec k ρ)
      (hz : d ≫ B.j _ w = z ≫ coeffMap a ρ ≫ B.j ρ r) :
      d ≫ faceMap l i = z ≫ coeffMap a ρ := by
    have := B.immersion _ r
    apply (cancel_mono (B.j ρ r)).mp
    rw [Category.assoc,B.restrict _ r _ w,hz,Category.assoc]
  have hx := aux s Set.inter_subset_left x hd
  have eq : d ≫ (chartOver l (σ ∩ τ)).hom =
      (x ≫ (chartOver k σ).hom) ≫ Spec.map (CommRingCat.ofHom a) := by
    rw [← faceMap_over l (show σ ∩ τ ⊆ σ from Set.inter_subset_left),← Category.assoc,hx,
      Category.assoc,(coeff_pullback a σ).w,Category.assoc]
  let v := (coeff_pullback a _).lift d _ eq
  have hv : v ≫ coeffMap a _ = d := (coeff_pullback a _).lift_fst _ _ _
  have hb : v ≫ (chartOver k _).hom = x ≫ (chartOver k σ).hom :=
    (coeff_pullback a _).lift_snd _ _ _
  have fac {ρ : Set (RealSpace N)} (r : ρ ∈ Δ) (i : σ ∩ τ ⊆ ρ) (z : Z ⟶ chartSpec k ρ)
      (hz : d ≫ B.j _ w = z ≫ coeffMap a ρ ≫ B.j ρ r)
      (eb : x ≫ (chartOver k σ).hom = z ≫ (chartOver k ρ).hom) :
      v ≫ A.j _ w = z ≫ A.j ρ r := by
    have hvz : v ≫ faceMap k i = z := by
      apply (coeff_pullback a ρ).hom_ext
      · rw [Category.assoc,coeff_restrict,← Category.assoc,hv,aux r i z hz]
      · rw [Category.assoc,faceMap_over,hb,eb]
    rw [← hvz,Category.assoc,A.restrict _ r _ w]
  exact (fac s Set.inter_subset_left x hd rfl).symm.trans
    (fac t Set.inter_subset_right y (hd.trans h) e)

lemma cover_compare (A : Atlas k Δ) (x y : Z ⟶ A.X.left)
    (h : ∀ {V : Scheme.{u}} (d : V ⟶ Z) {s t} (hs : s ∈ Δ) (ht : t ∈ Δ)
      (v : V ⟶ chartSpec k s) (w : V ⟶ chartSpec k t),
      d ≫ x = v ≫ A.j s hs → d ≫ y = w ≫ A.j t ht → d ≫ x = d ≫ y) : x = y := by
  apply Scheme.Cover.hom_ext ((atlasCover A).pullback₁ x)
  intro i
  let u := A.j _ i.property
  let d := pullback.fst x u
  apply Scheme.Cover.hom_ext ((atlasCover A).pullback₁ (d ≫ y))
  intro j
  let b := A.j _ j.property
  let c := pullback.fst (d ≫ y) b
  change c ≫ d ≫ x = c ≫ d ≫ y
  rw [← Category.assoc,← Category.assoc]
  apply h _ i.property j.property (c ≫ pullback.snd x u) (pullback.snd (d ≫ y) b)
  · unfold d
    rw [Category.assoc,pullback.condition,Category.assoc]
  · rw [Category.assoc]
    exact pullback.condition

lemma coeff_ext (A : Atlas k Δ) (B : Atlas l Δ) (p : A.X.left ⟶ B.X.left)
    (hp : Chartwise a LinearMap.id A B p)
    (x y : Z ⟶ A.X.left) (h : x ≫ p = y ≫ p) (e : x ≫ A.X.hom = y ≫ A.X.hom) : x = y := by
  apply cover_compare A
  intro V d s t hs ht v w hv hw
  rw [hv,hw]
  apply coeff_compare a A B hs ht
  · rw [← coeff_chart a A B p hp hs,← coeff_chart a A B p hp ht,
      ← Category.assoc,← hv,← Category.assoc w,← hw,Category.assoc,h,Category.assoc]
  · rw [← A.over s hs,← A.over t ht,← Category.assoc,← hv,← Category.assoc w,← hw,
      Category.assoc,e,Category.assoc]

set_option backward.isDefEq.respectTransparency false in
lemma coeff_global (A : Atlas k Δ) (B : Atlas l Δ) (p : A.X.left ⟶ B.X.left)
    (hp : Chartwise a LinearMap.id A B p) :
    IsPullback p A.X.hom B.X.hom (Spec.map (CommRingCat.ofHom a)) := by
  refine IsPullback.mk' (chartwise_over a _ A B (compatible_id (Set.Subset.refl _)) p hp)
    (fun _ _ _ h e => coeff_ext a A B p hp _ _ h e) ?_
  intro V x y h
  let U : V.OpenCover := (atlasCover B).pullback₁ x
  have loc (i : U.I₀) : ∃ d : U.X i ⟶ A.X.left,
      d ≫ p = U.f i ≫ x ∧ d ≫ A.X.hom = U.f i ≫ y := by
    let j := B.j _ i.property
    let z := pullback.snd x j
    have ez : z ≫ (chartOver l i.val).hom = (U.f i ≫ y) ≫ Spec.map (CommRingCat.ofHom a) := by
      rw [← B.over _ i.property,Category.assoc,← h]
      exact (pullback.condition_assoc (f := x) (g := j) B.X.hom).symm
    let d := (coeff_pullback a i.val).lift z _ ez
    refine ⟨d ≫ A.j _ i.property,?_,?_⟩
    · rw [Category.assoc,coeff_chart a A B p hp i.property,← Category.assoc,
        show d ≫ coeffMap a i.val = z from (coeff_pullback a i.val).lift_fst _ _ _]
      exact (pullback.condition (f := x) (g := j)).symm
    · rw [Category.assoc,A.over]
      exact (coeff_pullback a i.val).lift_snd _ _ _
  choose d hd he using loc
  have compat (i j) : pullback.fst (U.f i) (U.f j) ≫ d i = pullback.snd _ _ ≫ d j := by
    apply coeff_ext a A B p hp
    · rw [Category.assoc,Category.assoc,hd,hd,pullback.condition_assoc]
    · rw [Category.assoc,Category.assoc,he,he,pullback.condition_assoc]
  refine ⟨U.glueMorphisms d compat,U.hom_ext _ _ ?_,U.hom_ext _ _ ?_⟩
  · intro i
    rw [← Category.assoc,U.ι_glueMorphisms,hd]
  · intro i
    rw [← Category.assoc,U.ι_glueMorphisms,he]

theorem extension : ToricChartsSpec.extension.{u} := by
  intro k l _ _ N _ Δ A B a
  obtain ⟨p,hp,_⟩ := maps A B a LinearMap.id (compatible_id (Set.Subset.refl _))
  exact ⟨p,hp,coeff_global a A.toAtlas B.toAtlas p (induced_chartwise _ _ A B p hp)⟩

lemma chartDomain (A : Atlas k Δ) (s : σ ∈ Δ) : IsDomain (chartRing k σ) :=
  (TOR01.normal A.fan.1 (A.fan.2.1.2.1 _ s) k).1

lemma atlas_normal (A : Atlas k Δ) (x : A.X.left) :
    IsIntegrallyClosed (A.X.left.presheaf.stalk x) := by
  obtain ⟨s,hs,y,rfl⟩ := A.covers x
  have := A.immersion s hs
  let R := CommRingCat.of (chartRing k s)
  let z : PrimeSpectrum R := y
  have : IsDomain R := chartDomain A hs
  have : IsIntegrallyClosed R := (TOR01.normal A.fan.1 (A.fan.2.1.2.1 _ hs) k).2
  have : IsIntegrallyClosed (Localization.AtPrime z.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ _ z.asIdeal.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv
    ((asIso ((A.j s hs).stalkMap y) ≪≫ Spec.stalkIso R z).symm.commRingCatIsoToRingEquiv)

lemma atlas_finite (A : Atlas k Δ) : LocallyOfFiniteType A.X.hom ∧ QuasiCompact A.X.hom := by
  constructor
  · have : ∀ i, IsAffine ((atlasCover A).X i) := fun i => inferInstanceAs (IsAffine (chartSpec k i.val))
    apply HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType) (atlasCover A)
    intro i
    apply (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
    change LocallyOfFiniteType (A.j _ i.property ≫ _)
    rw [A.over]
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (chartRing k i.val))))
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    apply RingHom.finiteType_algebraMap.mpr
    apply AddMonoidAlgebra.finiteType_iff_fg.mpr
    apply (AddMonoid.fg_iff_addSubmonoid_fg _).mpr
    obtain ⟨s,hs,e⟩ := (TOR01.monoid A.fan.1 (A.fan.2.1.2.1 _ i.property)).1
    exact (AddSubmonoid.fg_iff _).mpr ⟨s,e,hs⟩
  · have : Finite (atlasCover A).I₀ := A.fan.2.1.1.to_subtype
    have : ∀ i, CompactSpace ((atlasCover A).X i) := fun i =>
      inferInstanceAs (CompactSpace (chartSpec k i.val))
    have := (atlasCover A).compactSpace
    exact quasiCompact_of_compactSpace _

def torusIn (k : Type u) [Field k] (σ : Set (RealSpace N)) :
    (torus k N).left ⟶ chartSpec k σ :=
  Spec.map (CommRingCat.ofHom (inclusion k (chartMonoid σ)).toRingHom)

lemma zero_iso (k : Type u) [Field k] (N : Type u) [AddCommGroup N] :
    IsIso (torusIn k ({0} : Set (RealSpace N))) := by
  let S := chartMonoid ({0} : Set (RealSpace N))
  let e : S ≃+ Character N := AddEquiv.ofBijective S.subtype
    ⟨Subtype.val_injective,fun m => ⟨⟨m,by unfold S; rw [Gordan.zeroCone]; trivial⟩,rfl⟩⟩
  let E := (mapDomainRingEquiv k e).toCommRingCatIso
  exact inferInstanceAs (IsIso (Spec.map E.hom))

lemma zero_sub (hs : RationalPolyhedral σ) : ({0} : Set (RealSpace N)) ⊆ σ := by
  obtain ⟨r,w,rfl⟩ := hs
  exact Set.singleton_subset_iff.mpr (ConeDual.combCone (toReal N ∘ w)).zero

lemma torus_face (k : Type u) [Field k] (i : τ ⊆ σ) :
    torusIn k τ ≫ faceMap k i = torusIn k σ := by
  unfold torusIn faceMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    change inclusion k _ (restrictRing k i (single m c)) = inclusion k _ (single m c)
    simp only [restrictRing,mapDomainAlgHom_apply,mapDomain_single,inclusion_single]
    rfl

lemma torus_over_chart (k : Type u) [Field k] (σ : Set (RealSpace N)) :
    torusIn k σ ≫ (chartOver k σ).hom = (torus k N).hom := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (inclusion k _).comp_algebraMap

def embedding (A : Atlas k Δ) : torus k N ⟶ A.X :=
  Over.homMk (torusIn k _ ≫ A.j _ A.fan.2.2)
    (by rw [Category.assoc,A.over,torus_over_chart])

lemma embed_eq (A : Atlas k Δ) (s : σ ∈ Δ) :
    torusIn k σ ≫ A.j σ s = (embedding A).left := by
  rw [← torus_face k (zero_sub (A.fan.2.1.2.1 _ s).1),Category.assoc,A.restrict _ s _ A.fan.2.2]
  rfl

lemma embed_open (A : Atlas k Δ) : IsOpenImmersion (embedding A).left := by
  have := zero_iso k N
  have := A.immersion _ A.fan.2.2
  exact inferInstanceAs (IsOpenImmersion (torusIn k _ ≫ A.j _ A.fan.2.2))

lemma embed_dense (A : Atlas k Δ) : DenseRange (embedding A).left := by
  have : IsDomain (Laurent k (Character N)) :=
    (Laurent.factorial k _ (Laurent.characterLattice A.fan.1)).1
  intro x
  obtain ⟨σ,s,y,rfl⟩ := A.covers x
  have := chartDomain A s
  have := A.immersion σ s
  have := embed_open A
  have : IsOpenImmersion (torusIn k σ) := by
    have : IsOpenImmersion (torusIn k σ ≫ A.j σ s) := by rw [embed_eq]; assumption
    exact IsOpenImmersion.of_comp _ (A.j σ s)
  have : Nonempty (torus k N).left := inferInstanceAs (Nonempty (Spec (CommRingCat.of (Laurent k (Character N)))))
  have h := IsOpenMap.denseRange_of_isPreirreducibleSpace _ (torusIn k σ).isOpenEmbedding.isOpenMap
  apply h.induction_on y (p := fun z => A.j σ s z ∈ closure (Set.range (embedding A).left))
    (isClosed_closure.preimage (A.j σ s).continuous)
  intro z
  apply subset_closure
  exact ⟨z,by rw [← embed_eq A s]; rfl⟩

lemma atlas_integral (A : Atlas k Δ) : AlgebraicGeometry.IsIntegral A.X.left := by
  have : IsDomain (Laurent k (Character N)) :=
    (Laurent.factorial k _ (Laurent.characterLattice A.fan.1)).1
  have : IrreducibleSpace (torus k N).left := inferInstanceAs (IrreducibleSpace (Spec (CommRingCat.of (Laurent k (Character N)))))
  have : IrreducibleSpace A.X.left := by
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set A.X.left)
    rw [← (show Dense (Set.range (embedding A).left) from embed_dense A).closure_eq,← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ (embedding A).left.continuous.continuousOn).closure
  have red (i : (atlasCover A).I₀) : AlgebraicGeometry.IsReduced ((atlasCover A).X i) := by
    have := chartDomain A i.property
    exact inferInstanceAs (AlgebraicGeometry.IsReduced (chartSpec k i.val))
  have := AlgebraicGeometry.IsReduced.of_openCover _ (atlasCover A)
  exact isIntegral_of_irreducibleSpace_of_isReduced _


def overlapDiag (k : Type u) [Field k] (σ τ : Set (RealSpace N)) :
    chartSpec k (σ ∩ τ) ⟶ pullback (chartOver k σ).hom (chartOver k τ).hom :=
  Spec.map (CommRingCat.ofHom (overlapMap k σ τ).toRingHom) ≫
    (pullbackSpecIso k (chartRing k σ) (chartRing k τ)).inv

lemma overlap_closed (A : Atlas k Δ) (s : σ ∈ Δ) (t : τ ∈ Δ) :
    IsClosedImmersion (overlapDiag k σ τ) := by
  have h := A.fan.2.1.2.2.2 σ s τ t
  have := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (overlapMap k σ τ).toRingHom)
    (surjection k A.fan.1 (A.fan.2.1.2.1 _ s) (A.fan.2.1.2.1 _ t) h.1 h.2)
  unfold overlapDiag
  infer_instance

set_option backward.isDefEq.respectTransparency false in
lemma overlap_fst (k : Type u) [Field k] (σ τ : Set (RealSpace N)) :
    overlapDiag k σ τ ≫ pullback.fst _ _ = faceMap k Set.inter_subset_left := by
  unfold overlapDiag faceMap
  erw [Category.assoc,pullbackSpecIso_inv_fst,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change overlapMap k σ τ (x ⊗ₜ[k] 1) = restrictRing k Set.inter_subset_left x
  rw [overlapMap,Algebra.TensorProduct.lift_tmul,map_one,_root_.mul_one]

set_option backward.isDefEq.respectTransparency false in
lemma overlap_snd (k : Type u) [Field k] (σ τ : Set (RealSpace N)) :
    overlapDiag k σ τ ≫ pullback.snd _ _ = faceMap k Set.inter_subset_right := by
  unfold overlapDiag faceMap
  erw [Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change overlapMap k σ τ (1 ⊗ₜ[k] x) = restrictRing k Set.inter_subset_right x
  rw [overlapMap,Algebra.TensorProduct.lift_tmul,map_one,_root_.one_mul]

def pairOpen (A : Atlas k Δ) (s : σ ∈ Δ) (t : τ ∈ Δ) :
    pullback (chartOver k σ).hom (chartOver k τ).hom ⟶ pullback A.X.hom A.X.hom :=
  pullback.map _ _ _ _ (A.j _ s) (A.j _ t) (𝟙 _)
    ((Category.comp_id _).trans (A.over _ s).symm)
    ((Category.comp_id _).trans (A.over _ t).symm)

lemma pair_immersion (A : Atlas k Δ) (s : σ ∈ Δ) (t : τ ∈ Δ) :
    IsOpenImmersion (pairOpen A s t) := by
  have := A.immersion _ s
  have := A.immersion _ t
  unfold pairOpen
  infer_instance

lemma pair_diagonal (A : Atlas k Δ) (s : σ ∈ Δ) (t : τ ∈ Δ) :
    overlapDiag k σ τ ≫ pairOpen A s t = A.j _ (common A.fan s t) ≫ pullback.diagonal A.X.hom := by
  unfold pairOpen
  unfold pullback.map
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,← Category.assoc,overlap_fst,A.restrict _ s _ (common A.fan s t),
      Category.assoc,pullback.diagonal_fst,Category.comp_id]
  · rw [Category.assoc,pullback.lift_snd,← Category.assoc,overlap_snd,A.restrict _ t _ (common A.fan s t),
      Category.assoc,pullback.diagonal_snd,Category.comp_id]

lemma local_diagonal (A : Atlas k Δ) (s : σ ∈ Δ) (t : τ ∈ Δ) :
    pairOpen A s t ⁻¹' Set.range (pullback.diagonal A.X.hom) = Set.range (overlapDiag k σ τ) := by
  ext z
  constructor
  · rintro ⟨x,hx⟩
    have m : x ∈ Set.range (A.j σ s) ∩ Set.range (A.j τ t) := by
      constructor
      · refine ⟨pullback.fst (chartOver k σ).hom (chartOver k τ).hom z,?_⟩
        have e := congrArg (pullback.fst A.X.hom A.X.hom) hx
        unfold pairOpen pullback.map at e
        rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,pullback.diagonal_fst,pullback.lift_fst] at e
        exact e.symm
      · refine ⟨pullback.snd (chartOver k σ).hom (chartOver k τ).hom z,?_⟩
        have e := congrArg (pullback.snd A.X.hom A.X.hom) hx
        unfold pairOpen pullback.map at e
        rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,pullback.diagonal_snd,pullback.lift_snd] at e
        exact e.symm
    rw [A.overlap] at m
    obtain ⟨w,rfl⟩ := m
    have := pair_immersion A s t
    refine ⟨w,(pairOpen A s t).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,pair_diagonal]
    exact hx
  · rintro ⟨w,rfl⟩
    exact ⟨A.j _ (common A.fan s t) w,by rw [← Scheme.Hom.comp_apply,← pair_diagonal]; rfl⟩

lemma atlas_separated (A : Atlas k Δ) : IsSeparated A.X.hom := by
  constructor
  apply IsClosedImmersion.of_isPreimmersion
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨σ,s,hs⟩ := A.covers (pullback.fst A.X.hom A.X.hom x)
  obtain ⟨τ,t,ht⟩ := A.covers (pullback.snd A.X.hom A.X.hom x)
  have m : x ∈ Set.range (pairOpen A s t) := by
    unfold pairOpen
    rw [Scheme.Pullback.range_map]
    exact ⟨hs,ht⟩
  obtain ⟨y,rfl⟩ := m
  have := pair_immersion A s t
  have := overlap_closed A s t
  refine ⟨pairOpen A s t '' (pairOpen A s t ⁻¹' (Set.range (pullback.diagonal A.X.hom))ᶜ),
    Set.image_preimage_subset _ _,(pairOpen A s t).isOpenEmbedding.isOpenMap _ ?_,⟨y,hx,rfl⟩⟩
  rw [Set.preimage_compl,local_diagonal]
  exact (overlapDiag k σ τ).isClosedEmbedding.isClosed_range.isOpen_compl

open Opposite
variable {M : Type u} [AddCommMonoid M] {U V : SchemeOverRing k}

abbrev monSpec (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] : SchemeOverRing k :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))

def sectionsMap {R : Type u} [CommRing R] (p : Z ⟶ Spec (CommRingCat.of R)) :
    R →+* Γ(Z, ⊤) :=
  ((ΓSpec.adjunction.homEquiv Z (op (CommRingCat.of R))).symm p).unop.hom

lemma sections_comp {R S : Type u} [CommRing R] [CommRing S]
    (p : Z ⟶ Spec (CommRingCat.of S)) (φ : R →+* S) :
    sectionsMap (p ≫ Spec.map (CommRingCat.ofHom φ)) = (sectionsMap p).comp φ :=
  RingHom.ext (read_map p (CommRingCat.ofHom φ))

lemma sections_injective {R : Type u} [CommRing R] :
    Function.Injective (sectionsMap (Z := Z) (R := R)) := by
  intro p q h
  apply (ΓSpec.adjunction.homEquiv Z (op (CommRingCat.of R))).symm.injective
  apply Quiver.Hom.unop_inj
  exact CommRingCat.hom_ext h

def evalPoint (x : U ⟶ monSpec k M) : Multiplicative M →* Γ(U.left, ⊤) :=
  (sectionsMap x.left).toMonoidHom.comp (AddMonoidAlgebra.of k M)

lemma evalPoint_inj : Function.Injective (evalPoint (U := U) (M := M)) := by
  intro x y e
  apply Over.OverMorphism.ext
  apply sections_injective
  have hc (z : U ⟶ monSpec k M) :
      (sectionsMap z.left).comp (algebraMap k (AddMonoidAlgebra k M)) = sectionsMap U.hom := by
    rw [← sections_comp]
    exact congrArg sectionsMap (Over.w z)
  apply RingHom.ext
  intro z
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    rw [show single m c = single 0 c * single m (1:k) by
      rw [single_mul_single,zero_add,_root_.mul_one],map_mul,map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun ((hc x).trans (hc y).symm) c)
      (DFunLike.congr_fun e (.ofAdd m))

lemma evalPoint_surj : Function.Surjective (evalPoint (U := U) (M := M)) := by
  intro φ
  let := (sectionsMap U.hom).toAlgebra
  let F := AddMonoidAlgebra.lift k Γ(U.left, ⊤) M φ
  let x := ΓSpec.adjunction.homEquiv U.left (op (CommRingCat.of (AddMonoidAlgebra k M)))
    (CommRingCat.ofHom F.toRingHom).op
  have hx : sectionsMap x = F.toRingHom := by
    unfold sectionsMap x
    erw [Equiv.symm_apply_apply]
    rfl
  have hover : x ≫ (monSpec k M).hom = U.hom := by
    apply sections_injective
    rw [show (monSpec k M).hom = Spec.map (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k M))) from rfl,sections_comp,hx]
    exact F.comp_algebraMap
  refine ⟨Over.homMk x hover,?_⟩
  apply MonoidHom.ext
  intro m
  change sectionsMap x (AddMonoidAlgebra.of k M m) = _
  rw [hx]
  exact AddMonoidAlgebra.lift_of φ m

def pointsEquiv (U : SchemeOverRing k) (M : Type u) [AddCommMonoid M] :
    (U ⟶ monSpec k M) ≃ (Multiplicative M →* Γ(U.left, ⊤)) :=
  Equiv.ofBijective evalPoint ⟨evalPoint_inj,evalPoint_surj⟩

lemma eval_pre (d : V ⟶ U) (x : U ⟶ monSpec k M) (m : Multiplicative M) :
    evalPoint (d ≫ x) m = (Scheme.Γ.map d.left.op).hom (evalPoint x m) := by
  have e := ΓSpec.adjunction.homEquiv_naturality_left_symm d.left
    (show U.left ⟶ Scheme.Spec.obj (op (CommRingCat.of (AddMonoidAlgebra k M))) from x.left)
  exact congrArg (fun z => z.unop.hom (AddMonoidAlgebra.of k M m)) e

def unitPts (k : Type u) [Field k] (N : Type u) [AddCommGroup N] :
    (SchemeOverRing k)ᵒᵖ ⥤ GrpCat.{u} where
  obj U := GrpCat.of (Multiplicative (Character N) →* Γ(U.unop.left, ⊤)ˣ)
  map d := GrpCat.ofHom (MonoidHom.compHom (Units.map (Scheme.Γ.map d.unop.left.op).hom.toMonoidHom))
  map_id U := by
    apply GrpCat.hom_ext
    ext x m
    rfl
  map_comp d e := by
    apply GrpCat.hom_ext
    ext x m
    rfl

def unitPtsEquiv (U : SchemeOverRing k) (N : Type u) [AddCommGroup N] :
    (U ⟶ torus k N) ≃ (Multiplicative (Character N) →* Γ(U.left, ⊤)ˣ) where
  toFun x := (evalPoint x).toHomUnits
  invFun y := (pointsEquiv U (Character N)).symm ((Units.coeHom _).comp y)
  left_inv x := (pointsEquiv U (Character N)).symm_apply_apply x
  right_inv y := by
    apply MonoidHom.ext
    intro m
    apply Units.ext
    exact DFunLike.congr_fun ((pointsEquiv U (Character N)).apply_symm_apply
      ((Units.coeHom _).comp y)) m

def torusRep (k : Type u) [Field k] (N : Type u) [AddCommGroup N] :
    (unitPts k N ⋙ forget _).RepresentableBy (torus k N) where
  homEquiv := fun {U} => unitPtsEquiv U N
  homEquiv_comp := by
    intro U V d x
    apply MonoidHom.ext
    intro m
    apply Units.ext
    exact eval_pre d x m

@[instance_reducible] def torusGroup (k : Type u) [Field k] (N : Type u) [AddCommGroup N] :
    GrpObj (torus k N) := GrpObj.ofRepresentableBy _ (unitPts k N) (torusRep k N)

attribute [local instance] torusGroup

lemma eval_mul (t x : U ⟶ torus k N) (m : Multiplicative (Character N)) :
    evalPoint (t * x) m = evalPoint t m * evalPoint x m := by
  let e := yonedaGrpObjIsoOfRepresentableBy _ (unitPts k N) (torusRep k N)
  have h : unitPtsEquiv U N (t*x) = unitPtsEquiv U N t * unitPtsEquiv U N x :=
    map_mul (e.hom.app (op U)).hom t x
  exact congrArg Units.val (DFunLike.congr_fun h m)

lemma eval_one (m : Multiplicative (Character N)) :
    evalPoint (1 : U ⟶ torus k N) m = 1 := by
  let e := yonedaGrpObjIsoOfRepresentableBy _ (unitPts k N) (torusRep k N)
  have h : unitPtsEquiv U N 1 = 1 := map_one (e.hom.app (op U)).hom
  exact congrArg Units.val (DFunLike.congr_fun h m)

lemma basis_eval {n : ℕ} (b : Module.Basis (Fin n) ℤ (Character N))
    (G : Type u) [CommGroup G] :
    Function.Bijective (fun φ : Multiplicative (Character N) →* G =>
      fun i => φ (.ofAdd (b i))) := by
  constructor
  · intro φ ψ h
    have eq : φ.toAdditiveRight.toIntLinearMap = ψ.toAdditiveRight.toIntLinearMap := by
      apply b.ext
      exact fun i => congrArg Additive.ofMul (congrFun h i)
    exact MonoidHom.ext fun m => congrArg Additive.toMul (DFunLike.congr_fun eq m.toAdd)
  · intro y
    let z := b.constr ℤ (fun i => Additive.ofMul (y i))
    refine ⟨z.toAddMonoidHom.toMultiplicativeLeft,?_⟩
    funext i
    change (z (b i)).toMul = y i
    simp [z]

def projection (m : Character N) : torus k N ⟶ gm (Spec (CommRingCat.of k)) :=
  (gmEquiv _).symm (unitPtsEquiv (torus k N) N (𝟙 _) (.ofAdd m))

lemma projection_eval (t : U ⟶ torus k N) (m : Character N) :
    gmEquiv U (t ≫ projection m) = unitPtsEquiv U N t (.ofAdd m) := by
  apply Units.ext
  have h : gmEquiv U (t ≫ projection m) =
      Units.map (Scheme.Γ.map t.left.op).hom.toMonoidHom
        (gmEquiv (torus k N) (projection m)) :=
    (gmRep _).homEquiv_comp t _
  rw [h]
  unfold projection
  erw [Equiv.apply_symm_apply]
  have e := eval_pre t (𝟙 (torus k N)) (.ofAdd m)
  rw [Category.comp_id] at e
  exact e.symm

lemma split_bijective {n : ℕ} (b : Module.Basis (Fin n) ℤ (Character N))
    (U : SchemeOverRing k) :
    Function.Bijective (fun t : U ⟶ torus k N => fun i => t ≫ projection (b i)) := by
  have h := (basis_eval b Γ(U.left, ⊤)ˣ).comp (unitPtsEquiv U N).bijective
  constructor
  · intro t x e
    apply h.1
    funext i
    exact (projection_eval t (b i)).symm.trans
      ((congrArg (gmEquiv U) (congrFun e i)).trans (projection_eval x (b i)))
  · intro y
    obtain ⟨t,ht⟩ := h.2 (fun i => gmEquiv U (y i))
    exact ⟨t,funext fun i => (gmEquiv U).injective ((projection_eval t (b i)).trans (congrFun ht i))⟩

lemma projection_mul (t x : U ⟶ torus k N) (m : Character N) :
    (t * x) ≫ projection m = (t ≫ projection m) * (x ≫ projection m) := by
  apply (gmEquiv U).injective
  have e (a b : U ⟶ gm (Spec (CommRingCat.of k))) :
      gmEquiv U (a * b) = gmEquiv U a * gmEquiv U b :=
    map_mul ((gmIso _).hom.app (op U)).hom a b
  rw [e,projection_eval,projection_eval,projection_eval]
  exact Units.ext (eval_mul t x (.ofAdd m))

def chartAct (t : U ⟶ torus k N) (x : U ⟶ chartOver k σ) : U ⟶ chartOver k σ :=
  (pointsEquiv U (chartMonoid σ)).symm
    (((evalPoint t).comp (chartMonoid σ).subtype.toMultiplicative) * evalPoint x)

lemma eval_chartAct (t : U ⟶ torus k N) (x : U ⟶ chartOver k σ)
    (m : Multiplicative (chartMonoid σ)) :
    evalPoint (chartAct t x) m =
      evalPoint t (.ofAdd m.toAdd.val) * evalPoint x m :=
  DFunLike.congr_fun ((pointsEquiv U (chartMonoid σ)).apply_symm_apply _) m

lemma chart_pre (d : V ⟶ U) (t : U ⟶ torus k N) (x : U ⟶ chartOver k σ) :
    chartAct (d ≫ t) (d ≫ x) = d ≫ chartAct t x := by
  apply evalPoint_inj
  apply MonoidHom.ext
  intro m
  rw [eval_chartAct,eval_pre,eval_pre,eval_pre,eval_chartAct]
  exact (map_mul (Scheme.Γ.map d.left.op).hom (evalPoint t (.ofAdd m.toAdd.val)) (evalPoint x m)).symm

def overFace (k : Type u) [Field k] (i : τ ⊆ σ) : chartOver k τ ⟶ chartOver k σ :=
  Over.homMk (faceMap k i) (faceMap_over k i)

lemma eval_face (i : τ ⊆ σ) (x : U ⟶ chartOver k τ) (m : Multiplicative (chartMonoid σ)) :
    evalPoint (x ≫ overFace k i) m =
      evalPoint x (.ofAdd ⟨m.toAdd.val,fun y hy => m.toAdd.property y (i hy)⟩) := by
  change sectionsMap (x.left ≫ Spec.map (CommRingCat.ofHom (restrictRing k i).toRingHom))
    (single m.toAdd 1) = _
  rw [sections_comp,RingHom.comp_apply]
  change sectionsMap x.left (mapDomain _ (single m.toAdd 1)) = _
  rw [mapDomain_single]
  rfl

lemma chart_face (i : τ ⊆ σ) (t : U ⟶ torus k N) (x : U ⟶ chartOver k τ) :
    chartAct t (x ≫ overFace k i) = chartAct t x ≫ overFace k i := by
  apply evalPoint_inj
  apply MonoidHom.ext
  intro m
  rw [eval_chartAct,eval_face,eval_face,eval_chartAct]
  rfl

lemma chart_one (x : U ⟶ chartOver k σ) : chartAct (1 : U ⟶ torus k N) x = x := by
  apply evalPoint_inj
  apply MonoidHom.ext
  intro m
  rw [eval_chartAct,eval_one,_root_.one_mul]

lemma chart_mul (t g : U ⟶ torus k N) (x : U ⟶ chartOver k σ) :
    chartAct (t * g) x = chartAct t (chartAct g x) := by
  apply evalPoint_inj
  apply MonoidHom.ext
  intro m
  rw [eval_chartAct,eval_mul,eval_chartAct,eval_chartAct,_root_.mul_assoc]

lemma face_in (A : Atlas k Δ) (s : σ ∈ Δ) (t : τ ∈ Δ) (i : τ ⊆ σ) :
    overFace k i ≫ chartIn A s = chartIn A t := Over.OverMorphism.ext (A.restrict _ s _ t i)

lemma chart_agree (A : Atlas k Δ) (s : σ ∈ Δ) (t : τ ∈ Δ)
    (g : U ⟶ torus k N) (x : U ⟶ chartOver k σ) (y : U ⟶ chartOver k τ)
    (h : x ≫ chartIn A s = y ≫ chartIn A t) :
    chartAct g x ≫ chartIn A s = chartAct g y ≫ chartIn A t := by
  have w := common A.fan s t
  have := A.immersion _ w
  let p := x ≫ chartIn A s
  have m : Set.range p.left ⊆ Set.range (A.j _ w) := by
    rw [← A.overlap _ s _ t]
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨x.left z,rfl⟩,⟨y.left z,by unfold p; rw [h]; rfl⟩⟩
  let d := IsOpenImmersion.lift (A.j _ w) p.left m
  have hd : d ≫ A.j _ w = p.left := IsOpenImmersion.lift_fac _ _ _
  let z : U ⟶ chartOver k (σ ∩ τ) :=
    Over.homMk d (by rw [← A.over _ w,← Category.assoc,hd,Over.w])
  have aux {ρ : Set (RealSpace N)} (r : ρ ∈ Δ) (i : σ ∩ τ ⊆ ρ)
      (v : U ⟶ chartOver k ρ) (ev : p = v ≫ chartIn A r) :
      chartAct g v ≫ chartIn A r = chartAct g z ≫ chartIn A w := by
    have eq : v = z ≫ overFace k i := by
      apply Over.OverMorphism.ext
      have := A.immersion _ r
      apply (cancel_mono (A.j _ r)).mp
      change (v ≫ chartIn A r).left = ((z ≫ overFace k i) ≫ chartIn A r).left
      rw [← ev,Category.assoc,face_in A r w]
      exact hd.symm
    rw [eq,chart_face,Category.assoc,face_in A r w]
  exact (aux s Set.inter_subset_left x rfl).trans (aux t Set.inter_subset_right y h).symm

abbrev sourceOver (U : SchemeOverRing k) {Y : Scheme.{u}} (d : Y ⟶ U.left) : SchemeOverRing k :=
  Over.mk (d ≫ U.hom)

def overArrow {Y : Scheme.{u}} (d : Y ⟶ U.left) : sourceOver U d ⟶ U :=
  Over.homMk d rfl

def pointCover (A : Atlas k Δ) (x : U ⟶ A.X) : U.left.OpenCover :=
  (atlasCover A).pullback₁ x.left

lemma pointCover_factor (A : Atlas k Δ) (x : U ⟶ A.X) (i : (pointCover A x).I₀) :
    ∃ z : sourceOver U ((pointCover A x).f i) ⟶ chartOver k i.val,
      overArrow (U := U) ((pointCover A x).f i) ≫ x = z ≫ chartIn A i.property := by
  let j := A.j _ i.property
  have e : pullback.snd x.left j ≫ (chartOver k i.val).hom = pullback.fst x.left j ≫ U.hom := by
    rw [← A.over _ i.property]
    change pullback.snd x.left j ≫ j ≫ A.X.hom = _
    rw [← pullback.condition_assoc,Over.w]
  exact ⟨Over.homMk (pullback.snd x.left j) e,Over.OverMorphism.ext pullback.condition⟩

lemma point_ext (A : Atlas k Δ) (x y z : U ⟶ A.X)
    (h : ∀ {W : SchemeOverRing k} (d : W ⟶ U) {s} (hs : s ∈ Δ)
      (v : W ⟶ chartOver k s), d ≫ x = v ≫ chartIn A hs → d ≫ y = d ≫ z) : y = z := by
  apply Over.OverMorphism.ext
  apply (pointCover A x).hom_ext
  intro i
  obtain ⟨v,hv⟩ := pointCover_factor A x i
  exact congrArg Over.Hom.left (h _ i.property v hv)

set_option backward.isDefEq.respectTransparency false in
lemma action_glue (A : Atlas k Δ) (g : U ⟶ torus k N) (x : U ⟶ A.X) :
    ∃ y : U ⟶ A.X, ∀ {W : SchemeOverRing k} (d : W ⟶ U) {s} (hs : s ∈ Δ)
      (v : W ⟶ chartOver k s), d ≫ x = v ≫ chartIn A hs →
      d ≫ y = chartAct (d ≫ g) v ≫ chartIn A hs := by
  let C := pointCover A x
  let D (i : C.I₀) := sourceOver U (C.f i)
  let u (i : C.I₀) : D i ⟶ U := overArrow (C.f i)
  choose v hv using pointCover_factor A x
  let q (i : C.I₀) : D i ⟶ A.X := chartAct (u i ≫ g) (v i) ≫ chartIn A i.property
  have aux (i : C.I₀) {W : SchemeOverRing k} (d : W ⟶ D i) :
      d ≫ q i = chartAct ((d ≫ u i) ≫ g) (d ≫ v i) ≫ chartIn A i.property := by
    unfold q
    rw [Category.assoc,chart_pre,Category.assoc]
  have fac (i : C.I₀) {W : SchemeOverRing k} (d : W ⟶ D i) :
      (d ≫ u i) ≫ x = (d ≫ v i) ≫ chartIn A i.property := by
    rw [Category.assoc,Category.assoc,show u i ≫ x = _ from hv i]
  have compat (i j : C.I₀) :
      pullback.fst (C.f i) (C.f j) ≫ (q i).left = pullback.snd _ _ ≫ (q j).left := by
    let a := pullback.fst (C.f i) (C.f j)
    let b := pullback.snd (C.f i) (C.f j)
    let W := sourceOver (D i) a
    let f : W ⟶ D i := overArrow (U := D i) a
    let t : W ⟶ D j := Over.homMk b (by
      change b ≫ C.f j ≫ U.hom = a ≫ C.f i ≫ U.hom
      exact (pullback.condition_assoc _).symm)
    have E : f ≫ u i = t ≫ u j := Over.OverMorphism.ext pullback.condition
    suffices f ≫ q i = t ≫ q j from congrArg Over.Hom.left this
    rw [aux,aux,E]
    apply chart_agree
    rw [← fac,← fac,E]
  let p := C.glueMorphisms (fun i => (q i).left) compat
  have ep (i) : C.f i ≫ p = (q i).left := C.ι_glueMorphisms _ compat i
  have hp : p ≫ A.X.hom = U.hom := by
    apply C.hom_ext
    intro i
    rw [← Category.assoc,ep,Over.w]
    rfl
  let y : U ⟶ A.X := Over.homMk p hp
  refine ⟨y,?_⟩
  intro W d s hs z hz
  apply Over.OverMorphism.ext
  apply Scheme.Cover.hom_ext (C.pullback₁ d.left)
  intro i
  let a := pullback.fst d.left (C.f i)
  let b := pullback.snd d.left (C.f i)
  let T := sourceOver W a
  let f : T ⟶ W := overArrow a
  let t : T ⟶ D i := Over.homMk b (by
    change b ≫ C.f i ≫ U.hom = a ≫ W.hom
    unfold b a
    rw [← pullback.condition_assoc,Over.w])
  have E : f ≫ d = t ≫ u i := Over.OverMorphism.ext pullback.condition
  have ey : u i ≫ y = q i := Over.OverMorphism.ext (ep i)
  suffices f ≫ d ≫ y = f ≫ chartAct (d ≫ g) z ≫ chartIn A hs from congrArg Over.Hom.left this
  rw [← Category.assoc,E,Category.assoc,ey,aux,← E,Category.assoc,← Category.assoc f (chartAct (d ≫ g) z),
    ← chart_pre]
  apply chart_agree
  rw [← fac,← E,Category.assoc,hz,Category.assoc]

open MonoidalCategory

def actionMap (A : Atlas k Δ) : torus k N ⊗ A.X ⟶ A.X :=
  (action_glue A (fst _ _) (snd _ _)).choose

lemma action_on_chart (A : Atlas k Δ) (s : σ ∈ Δ)
    (g : U ⟶ torus k N) (x : U ⟶ chartOver k σ) :
    lift g (x ≫ chartIn A s) ≫ actionMap A = chartAct g x ≫ chartIn A s := by
  have e := (action_glue A (fst _ _) (snd _ _)).choose_spec
    (lift g (x ≫ chartIn A s)) s x (lift_snd _ _)
  rw [lift_fst] at e
  exact e

lemma action_one (A : Atlas k Δ) (x : U ⟶ A.X) :
    lift (1 : U ⟶ torus k N) x ≫ actionMap A = x := by
  apply point_ext A x
  intro W d s hs v hv
  rw [comp_lift_assoc,hv,MonObj.comp_one,action_on_chart,chart_one]

lemma action_mul (A : Atlas k Δ) (g t : U ⟶ torus k N) (x : U ⟶ A.X) :
    lift (g * t) x ≫ actionMap A = lift g (lift t x ≫ actionMap A) ≫ actionMap A := by
  apply point_ext A x
  intro W d s hs v hv
  rw [comp_lift_assoc,comp_lift_assoc,comp_lift_assoc,hv,MonObj.comp_mul,
    action_on_chart,action_on_chart,action_on_chart,chart_mul]

@[instance_reducible] def torusAction (A : Atlas k Δ) : ModObj (torus k N) A.X where
  smul := actionMap A
  one_smul := by
    let T := torus k N
    change η[T] ▷ A.X ≫ actionMap A = (λ_ A.X).hom
    have h (W : SchemeOverRing k) (e : W ⟶ 𝟙_ (SchemeOverRing k)) (x : W ⟶ A.X) :
        lift e x ≫ η[T] ▷ A.X ≫ actionMap A = lift e x ≫ (λ_ A.X).hom := by
      rw [lift_whiskerRight_assoc,lift_leftUnitor_hom,Subsingleton.elim e (toUnit W)]
      exact action_one A x
    specialize h _ (fst (𝟙_ (SchemeOverRing k)) A.X) (snd _ _)
    rw [lift_fst_snd,Category.id_comp,Category.id_comp] at h
    exact h
  mul_smul := by
    let T := torus k N
    change μ[T] ▷ A.X ≫ actionMap A = (α_ T T A.X).hom ≫ T ◁ actionMap A ≫ actionMap A
    have h (W : SchemeOverRing k) (g t : W ⟶ T) (x : W ⟶ A.X) :
        lift (lift g t) x ≫ μ[T] ▷ A.X ≫ actionMap A =
        lift (lift g t) x ≫ (α_ T T A.X).hom ≫ T ◁ actionMap A ≫ actionMap A := by
      rw [lift_whiskerRight_assoc,lift_lift_associator_hom_assoc,lift_whiskerLeft_assoc]
      exact action_mul A g t x
    specialize h _ (fst (T ⊗ T) A.X ≫ fst T T) (fst (T ⊗ T) A.X ≫ snd T T) (snd _ _)
    rw [lift_comp_fst_snd,lift_fst_snd,Category.id_comp,Category.id_comp] at h
    exact h

def torusChart (k : Type u) [Field k] (σ : Set (RealSpace N)) :
    torus k N ⟶ chartOver k σ :=
  Over.homMk (torusIn k σ) (torus_over_chart k σ)

lemma eval_torusChart (x : U ⟶ torus k N) (m : Multiplicative (chartMonoid σ)) :
    evalPoint (x ≫ torusChart k σ) m = evalPoint x (.ofAdd m.toAdd.val) := by
  change sectionsMap (x.left ≫ Spec.map (CommRingCat.ofHom (inclusion k (chartMonoid σ)).toRingHom))
    (single m.toAdd 1) = _
  rw [sections_comp,RingHom.comp_apply]
  change sectionsMap x.left (inclusion k _ (single m.toAdd 1)) = _
  rw [inclusion_single]
  rfl

lemma translate (A : Atlas k Δ) (t x : U ⟶ torus k N) :
    lift t (x ≫ embedding A) ≫ actionMap A = (t * x) ≫ embedding A := by
  let s := ({0} : Set (RealSpace N))
  have e : embedding A = torusChart k s ≫ chartIn A A.fan.2.2 := Over.OverMorphism.ext rfl
  have h : chartAct t (x ≫ torusChart k s) = (t * x) ≫ torusChart k s := by
    apply evalPoint_inj
    apply MonoidHom.ext
    intro m
    rw [eval_chartAct,eval_torusChart,eval_torusChart,eval_mul]
  rw [e,← Category.assoc,action_on_chart,h,Category.assoc]

theorem construction : ToricChartsSpec.construction.{u} := by
  intro k _ N _ Δ H
  obtain ⟨A⟩ := glue k H
  refine ⟨{
    toAtlas := A
    separated := atlas_separated A
    integral := atlas_integral A
    normal := atlas_normal A
    finiteType := atlas_finite A
    embedding := embedding A
    openT := embed_open A
    dense := embed_dense A
    onChart := fun _ s => embed_eq A s
    group := torusGroup k N
    action := torusAction A
    translation := fun _ g t => translate A g t
    coaction := ?_
    split := ?_
  }⟩
  · intro σ hs Z g x
    refine ⟨chartAct g x,?_,fun m => eval_chartAct g x (.ofAdd m)⟩
    exact congrArg Over.Hom.left (action_on_chart A hs g x).symm
  · intro n b
    refine ⟨fun i => projection (b i),fun Z => ⟨split_bijective b Z,?_,?_⟩⟩
    · intro g i
      exact congrArg Units.val (projection_eval g (b i))
    · intro g t i
      exact projection_mul g t (b i)

end GeoVolumeTwo.ToricCharts
