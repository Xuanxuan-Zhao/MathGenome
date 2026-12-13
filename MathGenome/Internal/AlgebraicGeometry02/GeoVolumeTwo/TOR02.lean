import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricOrbits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TOR02

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj
universe u
namespace GeoVolumeTwo.TOR02
open Toric ToricCharts ToricOrbits AddMonoidAlgebra
variable {k : Type u} [Field k] {N P : Type u} [AddCommGroup N] [AddCommGroup P]
  {Δ : Set (Set (RealSpace N))} {Θ : Set (Set (RealSpace P))}
  {σ : Set (RealSpace N)} {τ : Set (RealSpace P)}

theorem gluing : TOR02Spec.gluing.{u} := by
  intro k _ _ N _ Δ h
  obtain ⟨A⟩ := construction k h
  exact ⟨A,strata A⟩

/-- Evaluation at the neutral point of the split torus. -/
def augment (k : Type u) [Field k] (N : Type u) [AddCommGroup N] :
    Laurent k (Character N) →ₐ[k] k :=
  AddMonoidAlgebra.lift k _ _ 1

def pull (k : Type u) [Field k] (f : N →ₗ[ℤ] P) :
    Laurent k (Character P) →+* Laurent k (Character N) :=
  (mapDomainRingHom k (Module.Dual.transpose f).toAddMonoidHom).comp
    (AddMonoidAlgebra.mapRingHom (Character P) (RingHom.id k))

lemma pull_single (f : N →ₗ[ℤ] P) (m : Character P) (c : k) :
    pull k f (single m c) = single (m.comp f) c := by
  change mapDomain _ (mapRingHom _ _ (single m c)) = _
  rw [mapRingHom_single,mapDomain_single]
  rfl

lemma chi_inj (k : Type u) [Field k] : Function.Injective (chi k (M := Character N)) :=
  single_left_injective one_ne_zero

lemma recover (hn : IsLattice N) (hp : IsLattice P)
    (r : Laurent k (Character P) →+* Laurent k (Character N))
    (hc : ∀ c : k, r (single 0 c) = single 0 c)
    (he : ∀ m, augment k N (r (chi k m)) = 1) :
    ∃ f : N →ₗ[ℤ] P, r = pull k f := by
  have h (m : Character P) : ∃ n : Character N, r (chi k m) = chi k n := by
    obtain ⟨c,n,e⟩ := (Laurent.units (Laurent.characterLattice hn) _).mp
      ((chi_isUnit k m).map r)
    have a := he m
    rw [e,map_smul] at a
    have b : (c : k) = 1 := by simpa [augment,chi,lift_single] using a
    exact ⟨n,by rw [e,b,one_smul]⟩
  choose d hd using h
  let D : Character P →+ Character N :=
    { toFun := d
      map_zero' := by apply chi_inj k; rw [← hd,chi_zero,map_one,chi_zero]
      map_add' := by
        intro a b
        apply chi_inj k
        rw [← hd,chi_add,map_mul,hd,hd,chi_add] }
  obtain ⟨_,_⟩ := hp
  let f := (Module.evalEquiv ℤ P).symm.toLinearMap.comp
    ((Module.Dual.transpose D.toIntLinearMap).comp (Module.Dual.eval ℤ N))
  have eq (m : Character P) : m.comp f = d m := by
    ext x
    exact DFunLike.congr_fun ((Module.evalEquiv ℤ P).apply_symm_apply
      ((Module.Dual.transpose D.toIntLinearMap) (Module.Dual.eval ℤ N x))) m
  refine ⟨f,RingHom.ext fun x => ?_⟩
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | single m c =>
    rw [pull_single,eq,show single m c = single 0 c * chi k m by simp [chi],
      map_mul,hc,hd]
    simp [chi]

lemma pull_inj (hp : IsLattice P) (k : Type u) [Field k] {f g : N →ₗ[ℤ] P}
    (h : torusMap (RingHom.id k) f = torusMap (RingHom.id k) g) : f = g := by
  obtain ⟨_,_⟩ := hp
  have e : CommRingCat.ofHom (pull k f) = CommRingCat.ofHom (pull k g) :=
    Spec.map_injective h
  ext x
  apply (Module.evalEquiv ℤ P).injective
  ext m
  have a : pull k f (single m 1) = pull k g (single m 1) :=
    congrArg (fun t => t.hom (single m 1)) e
  rw [pull_single,pull_single] at a
  exact DFunLike.congr_fun (chi_inj k a) x

open private supportInChart from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR01

/-- A denominator nonvanishing at the orbit has a term annihilating the cone.
Multiplication by a single character translates this term without cancellation. -/
lemma regularCharacter (I : Ideal (chartRing k σ))
    (hI : ∀ (m : chartMonoid σ) (c : k), ¬ annihilates σ m.val → single m c ∈ I)
    (m : Character N) (a d : chartRing k σ) (hd : d ∉ I)
    (he : inclusion k _ d * chi k m = inclusion k _ a) : m ∈ chartMonoid σ := by
  classical
  have ex : ∃ n ∈ d.coeff.support, annihilates σ n.val := by
    by_contra! h
    apply hd
    rw [← sum_coeff_single d]
    exact I.sum_mem fun n hn => hI _ _ (h n hn)
  obtain ⟨n,hn,hz⟩ := ex
  have hm : n.val + m ∈ chartMonoid σ := by
    apply supportInChart _ a
    rw [← he,chi,coeff_mul_single_add,mul_one]
    change (mapDomain (chartMonoid σ).subtype d).coeff n.val ≠ 0
    rw [coeff_mapDomain]
    have hi : Function.Injective (chartMonoid σ).subtype := Subtype.val_injective
    exact (Finsupp.mapDomain_apply_of_injective hi d.coeff n).symm ▸
      Finsupp.mem_support_iff.mp hn
  intro x hx
  have e := hm x hx
  simpa [pairing,hz x hx] using e

lemma fromDual (hp : IsLattice P) (ht : RationalPolyhedral τ) (f : N →ₗ[ℤ] P)
    (h : ∀ m : chartMonoid τ, m.val.comp f ∈ chartMonoid σ) :
    Set.MapsTo (realMap f) σ τ := by
  intro x hx
  rw [← ConeDual.bidual hp ht]
  intro m hm
  obtain ⟨r,w,e⟩ := ConeDual.genDual hp ht
  rw [e] at hm
  obtain ⟨a,ha,rfl⟩ := hm
  rw [LinearMap.sum_apply]
  apply Finset.sum_nonneg
  intro i _
  have hi : w i ∈ chartMonoid τ := by
    change extendCharacter P (w i) ∈ dualCone τ
    rw [e]
    exact ConeDual.combMem _ i
  have hi' : 0 ≤ extendCharacter N ((w i).comp f) x := h ⟨_,hi⟩ x hx
  rw [extendComp] at hi'
  exact mul_nonneg (ha i) hi'

lemma localChart (B : Model k Θ) {R : Type u} [CommRing R] [IsLocalRing R]
    (p : Spec (CommRingCat.of R) ⟶ B.X.left) :
    ∃ τ, ∃ ht : τ ∈ Θ, ∃ b : chartRing k τ →+* R,
      Spec.map (CommRingCat.ofHom b) ≫ B.j τ ht = p := by
  obtain ⟨τ,ht,h⟩ := B.covers (p (IsLocalRing.closedPoint R))
  let := B.immersion τ ht
  have sub : Set.range p ⊆ Set.range (B.j τ ht) := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map p.continuous).mem_open
      (B.j τ ht).isOpenEmbedding.isOpen_range h
  obtain ⟨b,hb⟩ := Spec.map_surjective (IsOpenImmersion.lift _ _ sub)
  exact ⟨τ,ht,b.hom,by change Spec.map b ≫ _ = _; rw [hb,IsOpenImmersion.lift_fac]⟩

abbrev sp {R S : Type u} [CommRing R] [CommRing S] (r : R →+* S) :=
  Spec.map (CommRingCat.ofHom r)

lemma sp_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (r : R →+* S) (s : S →+* T) : sp s ≫ sp r = sp (s.comp r) :=
  (Spec.map_comp _ _).symm

lemma sp_inj {R S : Type u} [CommRing R] [CommRing S] {r s : R →+* S}
    (h : sp r = sp s) : r = s :=
  congrArg (fun a => a.hom) (Spec.map_injective h)

variable (A : Model k Δ) (B : Model k Θ) (p : A.X.left ⟶ B.X.left) (f : N →ₗ[ℤ] P)

set_option maxHeartbeats 800000 in
lemma compareGeneric (htor : A.embedding.left ≫ p = torusMap (RingHom.id k) f ≫ B.embedding.left)
    (hs : σ ∈ Δ) (ht : τ ∈ Θ)
    {R K : Type u} [CommRing R] [CommRing K] (a : chartRing k σ →+* R)
    (b : chartRing k τ →+* R) (hb : sp b ≫ B.j τ ht = sp a ≫ A.j σ hs ≫ p)
    (v : R →+* K) (j : Laurent k (Character N) →+* K)
    (hv : v.comp a = j.comp (inclusion k (chartMonoid σ)).toRingHom)
    (m : chartMonoid τ) : v (b (single m 1)) = j (chi k (m.val.comp f)) := by
  let := B.immersion τ ht
  have eq : sp v ≫ sp b = sp j ≫ sp (pull k f) ≫ sp (inclusion k (chartMonoid τ)).toRingHom := by
    apply (cancel_mono (B.j τ ht)).mp
    rw [Category.assoc,hb,← Category.assoc,sp_comp,hv,← sp_comp,
      Category.assoc,← Category.assoc (sp (inclusion k (chartMonoid σ)).toRingHom),
      A.onChart,htor,Category.assoc,Category.assoc,B.onChart]
    rfl
  rw [sp_comp,sp_comp,sp_comp] at eq
  have e := DFunLike.congr_fun (sp_inj eq) (single m 1)
  change v (b _) = j (pull k f (inclusion k _ (single m 1))) at e
  rw [inclusion_single,pull_single] at e
  exact e

lemma orbitPrime (k : Type u) [Field k] (σ : Set (RealSpace N)) :
    ∃ I : Ideal (chartRing k σ), I.IsPrime ∧
      ∀ (m : chartMonoid σ) (c : k), ¬ annihilates σ m.val → single m c ∈ I := by
  let s := starRing k (Set.Subset.refl σ)
  let t := (AddMonoidAlgebra.lift k k _ 1).comp s
  refine ⟨RingHom.ker t,RingHom.ker_isPrime t,fun m c h => ?_⟩
  change t (single m c) = 0
  simp [t,s,starDead k _ m c h]

set_option maxHeartbeats 1000000 in
/-- Map the local scheme at the distinguished orbit point into one target chart.
Comparison over the Laurent fraction field makes each pulled back chart monomial
a regular character there. The integral dual inequalities then imply containment. -/
lemma fanCondition (htor : A.embedding.left ≫ p = torusMap (RingHom.id k) f ≫ B.embedding.left) :
    Compatible f Δ Θ := by
  intro σ hs
  obtain ⟨I,hI,dead⟩ := orbitPrime k σ
  let R := Localization.AtPrime I
  let a := algebraMap (chartRing k σ) R
  obtain ⟨τ,ht,b,hb⟩ := localChart B (sp a ≫ A.j σ hs ≫ p)
  refine ⟨τ,ht,fromDual B.fan.1 (B.fan.2.1.2.1 _ ht).1 f ?_⟩
  intro m
  let L := Laurent k (Character N)
  let : IsDomain L := (Laurent.factorial k _ (Laurent.characterLattice A.fan.1)).1
  let K := FractionRing L
  let j := algebraMap L K
  have inj : Function.Injective j := IsFractionRing.injective L K
  let i := (inclusion k (chartMonoid σ)).toRingHom
  have un : ∀ y : I.primeCompl, IsUnit ((j.comp i) y.val) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    intro hy
    have h : y.val = 0 := inclusion_injective k _ (inj (by
      change j (i y.val) = j 0
      rw [map_zero]
      exact hy))
    exact y.property (h ▸ I.zero_mem)
  let v : R →+* K := IsLocalization.lift un
  have hv : v.comp a = j.comp i := IsLocalization.lift_comp un
  have e := compareGeneric A B p f htor hs ht a b hb v j hv m
  obtain ⟨⟨z,d⟩,hd⟩ := IsLocalization.surj I.primeCompl (b (single m 1))
  apply regularCharacter I dead _ z d.val d.property
  apply inj
  rw [map_mul, mul_comm,← e]
  have eq (x) : j (inclusion k (chartMonoid σ) x) = v (a x) :=
    DFunLike.congr_fun hv.symm x
  rw [eq,eq,← map_mul]
  exact congrArg v hd

open MonObj GrpObj CartesianMonoidalCategory ModObj

/-- Identify the group unit of an arbitrary model by its action on the zero chart. -/
lemma neutral (Z : SchemeOverRing k) (m : Character N) :
    letI := A.group
    sectionsMap (1 : Z ⟶ torus k N).left (chi k m) = 1 := by
  let := A.group
  let := A.action
  let g : Z ⟶ torus k N := 1
  let σ : Set (RealSpace N) := {0}
  have hs : σ ∈ Δ := A.fan.2.2
  let x := g ≫ torusChart k σ
  obtain ⟨y,hy,he⟩ := A.coaction σ hs Z g x
  have ex : x ≫ chartIn A.toAtlas hs = g ≫ A.embedding := by
    apply Over.OverMorphism.ext
    change (g.left ≫ torusIn k σ) ≫ A.j σ hs = g.left ≫ _
    rw [Category.assoc]
    exact congrArg (g.left ≫ ·) (A.onChart σ hs)
  have ey : y = x := by
    let := A.immersion σ hs
    apply Over.OverMorphism.ext
    apply (cancel_mono (A.j σ hs)).mp
    change y.left ≫ A.j σ hs = (lift g (x ≫ chartIn A.toAtlas hs) ≫ leftMap _ A.X).left at hy
    rw [hy,ex,A.translation,show g * g = g from one_mul g,← ex]
    rfl
  subst y
  let n : chartMonoid σ := ⟨m,by
    rintro z (rfl : z = 0)
    simp [pairing]⟩
  have eq : evalPoint x (.ofAdd n) =
      sectionsMap g.left (chi k m) * evalPoint x (.ofAdd n) := he n
  have hu : IsUnit (evalPoint x (.ofAdd n)) := by
    unfold x
    rw [eval_torusChart]
    exact (chi_isUnit k m).map (sectionsMap g.left)
  exact hu.mul_left_inj.mp (eq.symm.trans (_root_.one_mul _).symm)

lemma neutralMap (Z : SchemeOverRing k) :
    letI := A.group
    sectionsMap (1 : Z ⟶ torus k N).left =
      (sectionsMap Z.hom).comp (augment k N).toRingHom := by
  let := A.group
  let g : Z ⟶ torus k N := 1
  have hc : (sectionsMap g.left).comp (algebraMap k (Laurent k (Character N))) =
      sectionsMap Z.hom := by
    rw [← sections_comp]
    exact congrArg sectionsMap (Over.w g)
  apply RingHom.ext
  intro z
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | single m c =>
    have ec : sectionsMap g.left (single 0 c) = sectionsMap Z.hom c :=
      DFunLike.congr_fun hc c
    change sectionsMap g.left (single m c) = sectionsMap Z.hom (augment k N (single m c))
    rw [show single m c = single 0 c * chi k m by simp [chi],map_mul,ec,neutral A Z m]
    simp [augment,chi,lift_single]

lemma overBase (h : Induced A B (RingHom.id k) f p) : p ≫ B.X.hom = A.X.hom := by
  rw [h.2.1]
  change A.X.hom ≫ Spec.map (𝟙 _) = _
  rw [Spec.map_id,Category.comp_id]

set_option maxHeartbeats 800000 in
lemma forward (h : Induced A B (RingHom.id k) f p) : ToricMorphism A B p := by
  have ho := overBase A B p f h
  have ht : torusMap (RingHom.id k) f ≫ (torus k P).hom = (torus k N).hom := by
    rw [torus_over]
    change _ ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id,Category.comp_id]
  let t : torus k N ⟶ torus k P := Over.homMk _ ht
  refine ⟨ho,t,h.2.2.2.1,?_⟩
  intro Z g
  have e := h.2.2.2.2 Z Z (𝟙 _) g (g ≫ t) (by rw [Category.id_comp]; rfl)
  constructor
  · intro s
    have a := e.2 s (s ≫ t) (by rw [Category.id_comp]; rfl)
    rw [Category.id_comp] at a
    exact Over.OverMorphism.ext a
  · intro x
    have a := e.1 x (x ≫ Over.homMk p ho) (by rw [Category.id_comp]; rfl)
    rw [Category.id_comp] at a
    exact a

set_option maxHeartbeats 800000 in
lemma converse (h : ToricMorphism A B p) : ∃! g, Induced A B (RingHom.id k) g p := by
  let := A.group
  let := B.group
  obtain ⟨ho,t,ht,hm⟩ := h
  obtain ⟨φ,hφ⟩ := Spec.map_surjective t.left
  let r : Laurent k (Character P) →+* Laurent k (Character N) := φ.hom
  have hr : sp r = t.left := hφ
  have hc (c : k) : r (single 0 c) = single 0 c := by
    have e : sp r ≫ sp (algebraMap k (Laurent k (Character P))) =
        sp (algebraMap k (Laurent k (Character N))) := hr.symm ▸ Over.w t
    rw [sp_comp] at e
    exact DFunLike.congr_fun (sp_inj e) c
  have he (m : Character P) : augment k N (r (chi k m)) = 1 := by
    let Z : SchemeOverRing k := Over.mk (𝟙 (Spec (CommRingCat.of k)))
    let G : (Z ⟶ torus k N) →* (Z ⟶ torus k P) :=
      MonoidHom.mk' (fun x => x ≫ t) (fun x => (hm Z x).1)
    have e : (1 : Z ⟶ torus k N).left ≫ sp r = (1 : Z ⟶ torus k P).left := by
      rw [hr]
      exact congrArg (fun x => x.left) (map_one G)
    have a := neutral B Z m
    rw [← e,sections_comp,neutralMap A,RingHom.comp_apply,RingHom.comp_apply] at a
    let : Nontrivial Γ(Z.left, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.injective.nontrivial
    apply (sectionsMap Z.hom).injective
    rw [map_one]
    exact a
  rw [← hr] at ht
  obtain ⟨g,hg'⟩ := recover A.fan.1 B.fan.1 r hc he
  rw [hg'] at ht
  have hg := fanCondition A B p g ht
  obtain ⟨q,hq,_⟩ := maps A B (RingHom.id k) g hg
  let := A.integral
  let := B.separated
  let : IsDominant A.embedding.left := ⟨A.dense⟩
  have eq : p = q :=
    ext_of_isDominant_of_isSeparated B.X.hom (ho.trans (overBase A B q g hq).symm)
      A.embedding.left (ht.trans hq.2.2.2.1.symm)
  refine ⟨g,eq.symm ▸ hq,?_⟩
  intro l hl
  let := B.openT
  apply pull_inj B.fan.1 k
  apply (cancel_mono B.embedding.left).mp
  exact hl.2.2.2.1.symm.trans ht

theorem classification : TOR02Spec.classification.{u} := by
  intro k _ _ N P _ _ Δ Θ A B
  refine ⟨?_,converse A B⟩
  intro f hf
  obtain ⟨p,hp,hu⟩ := maps A B (RingHom.id k) f hf
  exact ⟨p,⟨forward A B p f hp,hp⟩,fun q hq => hu q hq.2⟩

end GeoVolumeTwo.TOR02
