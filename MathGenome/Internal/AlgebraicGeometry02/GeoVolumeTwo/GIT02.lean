import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GIT02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitClosed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitOrbits
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

open LinearAlgebraicGroups RepTheorySurvey.Invariants.Specs PrimeSpectrum
open GeoVolumeTwo.GitClosed AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.GIT02
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {A : Type u} [CommRing A] [Algebra k A] (ρ : RationalAlgebraAction H A)
  {K : Type u} [Field K] [Algebra k K]

open CategoryTheory.Limits
open Algebra.TensorProduct (includeLeft includeRight)
abbrev sp {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :=
  Spec.map (CommRingCat.ofHom f)

abbrev p := sp (B ρ).val.toRingHom

variable {T Z : Scheme.{u}} (q : Spec (.of A) ⟶ Z)

def Compatible (c : T ⟶ Spec (.of (B ρ))) (v : T ⟶ Z) : Prop :=
  ∀ {W : Scheme.{u}} (t : W ⟶ T) (a : W ⟶ Spec (.of A)),
    t ≫ c = a ≫ p ρ → t ≫ v = a ≫ q

lemma Compatible.pre {c : T ⟶ Spec (.of (B ρ))} {v : T ⟶ Z}
    (h : Compatible ρ q c v) {W : Scheme.{u}} (w : W ⟶ T) :
    Compatible ρ q (w ≫ c) (w ≫ v) := by
  intro D t a e
  rw [← Category.assoc] at e ⊢
  exact h _ _ e

lemma extSpec {U V : Scheme.{u}} (a b : U ⟶ V)
    (h : ∀ (C : CommRingCat.{u}) (t : Spec C ⟶ U), t ≫ a = t ≫ b) : a = b := by
  apply U.affineCover.hom_ext
  intro i
  exact h _ _

lemma spCancel {C D E : Type u} [CommRing C] [CommRing D] [CommRing E]
    (f : C →+* D) (hf : Function.Injective f) (a b : Spec (.of C) ⟶ Spec (.of E))
    (h : sp f ≫ a = sp f ≫ b) : a = b := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective a
  obtain ⟨b,rfl⟩ := Spec.map_surjective b
  unfold sp at h
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  apply congrArg Spec.map
  ext x
  exact hf (congrArg (fun m => CommRingCat.Hom.hom m x) (Spec.map_injective h))

lemma compatAffine (red : rationalLinearlyReductive H) {E : CommRingCat.{u}}
    (c : T ⟶ Spec (.of (B ρ))) (a b : T ⟶ Spec E)
    (h : ∀ {W : Scheme.{u}} (t : W ⟶ T) (x : W ⟶ Spec (.of A)),
      t ≫ c = x ≫ p ρ → t ≫ a = t ≫ b) : a = b := by
  apply extSpec
  intro C t
  obtain ⟨f,hf⟩ := Spec.map_surjective (t ≫ c)
  letI := f.hom.toAlgebra
  have pb := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct (B ρ) C A)
  apply spCancel (algebraMap C (C ⊗[B ρ] A)) (GitClosed.universalEqualizer ρ red C).1
  rw [← Category.assoc, ← Category.assoc]
  apply h _ (sp (includeRight : A →ₐ[B ρ] C ⊗[B ρ] A).toRingHom)
  rw [Category.assoc, ← hf]
  exact pb.w

lemma compatUnique (red : rationalLinearlyReductive H)
    {c : T ⟶ Spec (.of (B ρ))} {a b : T ⟶ Z}
    (ha : Compatible ρ q c a) (hb : Compatible ρ q c b) : a = b := by
  haveI : Surjective (p ρ) := ⟨(GitClosed.images ρ red).1⟩
  have pt (t : T) : a t = b t := by
    obtain ⟨w,rfl⟩ := (pullback.fst c (p ρ)).surjective t
    exact congrArg (fun f : pullback c (p ρ) ⟶ Z => f w)
      ((ha _ _ pullback.condition).trans (hb _ _ pullback.condition).symm)
  apply Scheme.Cover.hom_ext (Z.affineCover.pullback₁ a)
  intro i
  let l := pullback.fst a (Z.affineCover.f i)
  let j := Z.affineCover.f i
  have rng (v : T ⟶ Z) (e : ∀ t, a t = v t) : Set.range ⇑(l ≫ v) ⊆ Set.range ⇑j := by
    rintro _ ⟨w,rfl⟩
    refine ⟨pullback.snd a j w, ?_⟩
    rw [Scheme.Hom.comp_apply, ← e]
    exact congrArg (fun f : pullback a j ⟶ Z => f w) pullback.condition.symm
  let u := IsOpenImmersion.lift j (l ≫ a) (rng a fun _ => rfl)
  let v := IsOpenImmersion.lift j (l ≫ b) (rng b pt)
  have eu : u ≫ j = l ≫ a := IsOpenImmersion.lift_fac _ _ _
  have ev : v ≫ j = l ≫ b := IsOpenImmersion.lift_fac _ _ _
  change l ≫ a = l ≫ b
  rw [← eu, ← ev]
  suffices u = v by rw [this]
  apply compatAffine ρ red (l ≫ c)
  intro W t x e
  change t ≫ u = t ≫ v
  apply (cancel_mono j).mp
  rw [Category.assoc, Category.assoc, eu, ev]
  exact ((ha.pre ρ q l) t x e).trans ((hb.pre ρ q l) t x e).symm

lemma ringDesc {R S D : Type u} [CommRing R] [CommRing S] [CommRing D]
    (f : R →+* S) (hf : Function.Injective f) (g : D →+* S)
    (h : ∀ d, ∃ r, f r = g d) : ∃ l : D →+* R, f.comp l = g := by
  choose l hl using h
  exact ⟨{ toFun := l
           map_one' := hf (by simp [hl])
           map_zero' := hf (by simp [hl])
           map_mul' := fun x y => hf (by simp [hl])
           map_add' := fun x y => hf (by simp [hl]) }, RingHom.ext hl⟩

def invariant : Prop :=
  sp (actionOver ρ).toRingHom ≫ q = sp (projectionOver ρ).toRingHom ≫ q

lemma localFactor (red : rationalLinearlyReductive H) (hq : invariant ρ q)
    {C E : CommRingCat.{u}} (c : Spec C ⟶ Spec (.of (B ρ)))
    (j : Spec E ⟶ Z) [IsOpenImmersion j]
    (hr : ∀ x, p ρ x ∈ Set.range ⇑c → q x ∈ Set.range ⇑j) :
    ∃ v, Compatible ρ q c v := by
  obtain ⟨f,rfl⟩ := Spec.map_surjective c
  letI := f.hom.toAlgebra
  let l := algebraMap C (C ⊗[B ρ] A)
  let r := (includeRight : A →ₐ[B ρ] C ⊗[B ρ] A).toRingHom
  have pb : IsPullback (sp l) (sp r) (Spec.map f) (p ρ) :=
    isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct (B ρ) C A)
  have rng : Set.range ⇑(sp r ≫ q) ⊆ Set.range ⇑j := by
    rintro _ ⟨x,rfl⟩
    exact hr _ ⟨sp l x, congrArg (fun g : Spec (.of (C ⊗[B ρ] A)) ⟶ _ => g x) pb.w⟩
  obtain ⟨g,hg⟩ := Spec.map_surjective (IsOpenImmersion.lift j _ rng)
  have fac : Spec.map g ≫ j = sp r ≫ q := hg ▸ IsOpenImmersion.lift_fac _ _ _
  let m (a : A →ₐ[B ρ] A ⊗[k] H) :=
    (Algebra.TensorProduct.map (AlgHom.id (B ρ) C) a).toRingHom
  let s := (includeRight : A ⊗[k] H →ₐ[B ρ] C ⊗[B ρ] (A ⊗[k] H)).toRingHom
  have e (a : A →ₐ[B ρ] A ⊗[k] H) :
      sp (m a) ≫ Spec.map g ≫ j = sp s ≫ sp a.toRingHom ≫ q := by
    rw [fac, ← Category.assoc, ← Category.assoc]
    congr 1
    unfold sp
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have eq : sp (m (actionOver ρ)) ≫ Spec.map g =
      sp (m (projectionOver ρ)) ≫ Spec.map g := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, e, e, show _ = _ from hq]
  unfold sp at eq
  rw [← Spec.map_comp, ← Spec.map_comp] at eq
  obtain ⟨d,hd⟩ := ringDesc l (GitClosed.universalEqualizer ρ red C).1 g.hom fun z =>
    ((GitClosed.universalEqualizer ρ red C).2 _).mpr
      (congrArg (fun m => CommRingCat.Hom.hom m z) (Spec.map_injective eq))
  refine ⟨sp d ≫ j, ?_⟩
  intro W t a w
  have hl : sp l ≫ sp d = Spec.map g := by
    unfold sp
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hd)
  rw [← pb.lift_fst t a w, Category.assoc, ← Category.assoc (sp l), hl, fac,
    ← Category.assoc, pb.lift_snd]

lemma glueFactor (red : rationalLinearlyReductive H)
    (𝒰 : (Spec (.of (B ρ))).OpenCover)
    (h : ∀ i, ∃ v, Compatible ρ q (𝒰.f i) v) :
    ∃! f, p ρ ≫ f = q := by
  choose v hv using h
  have agree (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ v i = pullback.snd _ _ ≫ v j := by
    have hi : Compatible ρ q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) (pullback.fst _ _ ≫ v i) := Compatible.pre ρ q (hv i) (pullback.fst (𝒰.f i) (𝒰.f j))
    rw [pullback.condition] at hi
    exact compatUnique ρ q red hi (Compatible.pre ρ q (hv j) _)
  let f := 𝒰.glueMorphisms v agree
  have hf : p ρ ≫ f = q := by
    apply Scheme.Cover.hom_ext (𝒰.pullback₁ (p ρ))
    intro i
    change pullback.fst (p ρ) (𝒰.f i) ≫ (p ρ ≫ f) = _
    rw [← Category.assoc, pullback.condition, Category.assoc,
      show 𝒰.f i ≫ f = v i from 𝒰.ι_glueMorphisms _ _ _]
    exact hv i _ _ pullback.condition.symm
  have uniq (g) (hg : p ρ ≫ g = q) : Compatible ρ q (𝟙 _) g := by
    intro W t x e
    rw [Category.comp_id] at e
    rw [e, Category.assoc, hg]
  exact ⟨f,hf,fun g hg => compatUnique ρ q red (uniq g hg) (uniq f hf)⟩

lemma stablePre (hq : invariant ρ q) (s : Set Z) : stableSet ρ (q ⁻¹' s) := by
  change (sp (actionOver ρ).toRingHom ≫ q) ⁻¹' s =
    (sp (projectionOver ρ).toRingHom ≫ q) ⁻¹' s
  rw [show _ = _ from hq]
section Descent

variable [IsAlgClosed k] [Algebra.Smooth k H] [Algebra.FiniteType k A]

omit [IsAlgClosed k] in
lemma finiteSpec (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R] :
    LocallyOfFiniteType (sp (algebraMap k R)) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

lemma neighborhoods (red : rationalLinearlyReductive H) (hq : invariant ρ q)
    [LocallyOfFiniteType q] [JacobsonSpace Z]
    (y : Spec (.of (B ρ))) :
    ∃ (E : CommRingCat.{u}) (j : Spec E ⟶ Z), IsOpenImmersion j ∧
      ∃ U : (Spec (.of (B ρ))).Opens, y ∈ U ∧ ∀ x, p ρ x ∈ U → q x ∈ Set.range ⇑j := by
  haveI : Algebra.FiniteType k (B ρ) := (GIT01.reynoldsHilbert red).1.1 ρ
  haveI := finiteSpec (k := k) (B ρ)
  haveI := finiteSpec (k := k) A
  haveI := LocallyOfFiniteType.jacobsonSpace (sp (algebraMap k (B ρ)))
  haveI := LocallyOfFiniteType.jacobsonSpace (sp (algebraMap k A))
  obtain ⟨z,hz,hzc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty y).closure isClosed_closure.isLocallyClosed
  obtain ⟨w,hw⟩ := (show Function.Surjective ⇑(p ρ) from (GitClosed.images ρ red).1) z
  obtain ⟨x,hx,hxc⟩ := nonempty_inter_closedPoints
    (show (p ρ ⁻¹' {z}).Nonempty from ⟨w, hw⟩)
    ((mem_closedPoints_iff.mp hzc).preimage (p ρ).continuous).isLocallyClosed
  have hqc : IsClosed {q x} := q.closedPoints_subset_preimage_closedPoints hxc
  obtain ⟨E,j,hj,t,ht⟩ := Scheme.exists_Spec_apply_eq (q x)
  let D := q ⁻¹' (Set.range ⇑j)ᶜ
  have hd : IsClosed D := (j.isOpenEmbedding.isOpen_range.isClosed_compl).preimage q.continuous
  obtain ⟨_,hc,hs⟩ := GitClosed.closedSets ρ red D hd (stablePre ρ q hq _)
  let U : (Spec (.of (B ρ))).Opens := ⟨(p ρ '' D)ᶜ,hc.isOpen_compl⟩
  have hzU : z ∈ U := by
    have dis := hs _ (hqc.preimage q.continuous) (stablePre ρ q hq {q x})
      (Set.disjoint_left.mpr fun a ha he => ha ⟨t,ht.trans (Eq.symm he)⟩)
    exact fun h => Set.disjoint_left.mp dis h ⟨x,rfl,hx⟩
  obtain ⟨_,hu,rfl⟩ := mem_closure_iff.mp hz U U.isOpen hzU
  exact ⟨E,j,hj,U,hu,fun a ha => Classical.byContradiction fun hn => ha ⟨a,hn,rfl⟩⟩

theorem categoricalProof (red : rationalLinearlyReductive H) : categorical ρ := by
  intro Z _ _ q hq inv
  haveI := LocallyOfFiniteType.jacobsonSpace Z.hom
  haveI : LocallyOfFiniteType (q ≫ Z.hom) := hq.symm ▸ finiteSpec (k := k) A
  haveI := locallyOfFiniteType_of_comp q Z.hom
  choose E j hj U hu hr using neighborhoods ρ q red inv
  let 𝒱 := (Spec (.of (B ρ))).openCoverOfIsOpenCover U (by
    exact TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x =>
      TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hu x⟩))
  let 𝒰 := 𝒱.affineRefinement.openCover
  have h (i : 𝒰.I₀) : ∃ v, Compatible ρ q (𝒰.f i) v := by
    apply localFactor ρ q red inv (𝒱.affineRefinement.f i) (j i.1)
    rintro x ⟨a,ha⟩
    apply hr
    rw [← ha]
    exact ((𝒱.X i.1).affineCover.f i.2 a).property
  obtain ⟨f,hf,hunique⟩ := glueFactor ρ q red 𝒰 h
  refine ⟨f,⟨?_,hf⟩,fun g hg => hunique g hg.2⟩
  apply spCancel (B ρ).val.toRingHom (fun _ _ h => Subtype.ext h)
  rw [← Category.assoc, show sp _ ≫ f = q from hf, hq, ← Spec.map_comp]
  rfl
end Descent

open WithConv Topology
abbrev GP (H : HopfAlgebraCategory k) (K : Type u) [Field K] [Algebra k K] :=
  WithConv (H →ₐ[k] K)

def act (x : A →ₐ[k] K) (g : GP H K) : A →ₐ[k] K :=
  (GIT.pair (H := H) x g.ofConv).comp ρ.coaction

lemma actOne (x : A →ₐ[k] K) : act ρ x 1 = x := by
  ext a
  have h (z : A ⊗[k] H) :
      GIT.pair (H := H) x (1 : GP H K).ofConv z =
      x (TensorProduct.rid k A ((Coalgebra.counit (R := k) (A := H)).lTensor A z)) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ h1 h2 => simp [h1,h2]
    | tmul b c =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, Algebra.smul_def, mul_comm]
      rfl
  exact (h (ρ.coaction a)).trans (congrArg x (ρ.counit a))

lemma actMul (x : A →ₐ[k] K) (g h : GP H K) :
    act ρ (act ρ x g) h = act ρ x (g * h) := by
  let gh := GIT.pair (H := H) g.ofConv h.ofConv
  let L := Algebra.TensorProduct.lift x gh (fun _ _ => Commute.all _ _)
  have t (z : A ⊗[k] H) (w : H) :
      L (TensorProduct.assoc k A H H (z ⊗ₜ[k] w)) =
        GIT.pair (H := H) x g.ofConv z * h.ofConv w := by
    induction z using TensorProduct.inductionOn with
    | add _ _ e f => simp [TensorProduct.add_tmul,e,f,add_mul]
    | tmul a b =>
      change x a * (g.ofConv b * h.ofConv w) = x a * g.ofConv b * h.ofConv w
      rw [mul_assoc]
  have l (z : A ⊗[k] H) :
      L (TensorProduct.assoc k A H H (ρ.coaction.toLinearMap.rTensor H z)) =
        GIT.pair (H := H) (act ρ x g) h.ofConv z := by
    induction z using TensorProduct.inductionOn with
    | add _ _ e f => simp [e,f]
    | tmul a b => rw [LinearMap.rTensor_tmul]; exact t _ _
  have r (z : A ⊗[k] H) :
      L ((Coalgebra.comul (R := k) (A := H)).lTensor A z) =
        GIT.pair (H := H) x (g*h).ofConv z := by
    induction z using TensorProduct.inductionOn with
    | add _ _ e f => simp [e,f]
    | tmul a b => rw [LinearMap.lTensor_tmul]; rfl
  ext a
  exact (l _).symm.trans ((congrArg L (ρ.coassoc a)).trans (r _))

variable {D : Type u} [CommRing D] [Algebra k D]
def ev (x : D →ₐ[k] K) : K ⊗[k] D →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) x (fun _ _ => Commute.all _ _)

def pt (x : D →ₐ[k] K) : PrimeSpectrum (K ⊗[k] D) :=
  ⟨RingHom.ker (ev x).toRingHom, RingHom.ker_isPrime _⟩

lemma ev_ext (f : K ⊗[k] D →ₐ[K] K) :
    f = ev ((f.restrictScalars k).comp includeRight) := by
  ext d
  simp [ev]

lemma pt_inj : Function.Injective (pt (k := k) (K := K) (D := D)) := by
  intro x y h
  ext a
  let z := (1 : K) ⊗ₜ[k] a - x a ⊗ₜ[k] (1 : D)
  have hz : z ∈ (pt x).asIdeal := by
    change ev x z = 0
    simp [z,ev]
  rw [h] at hz
  change ev y z = 0 at hz
  simpa [z,ev,sub_eq_zero] using (sub_eq_zero.mp (show y a - x a = 0 by simpa [z,ev] using hz)).symm

variable [IsAlgClosed K]

lemma fieldPoint {S : Type u} [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    (I : Ideal S) [I.IsMaximal] : ∃ f : S →ₐ[K] K, RingHom.ker f.toRingHom = I := by
  letI := Ideal.Quotient.field I
  haveI := finite_of_finite_type_of_isJacobsonRing K (S ⧸ I)
  let g : (S ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨g.comp (Ideal.Quotient.mkₐ K I), ?_⟩
  ext a
  change g (Ideal.Quotient.mk I a) = 0 ↔ _
  rw [map_eq_zero_iff g g.injective, Ideal.Quotient.eq_zero_iff_mem]

lemma pt_surj [Algebra.FiniteType k D] (z : PrimeSpectrum (K ⊗[k] D))
    (hz : IsClosed {z}) : ∃ x : D →ₐ[k] K, pt x = z := by
  haveI := (isClosed_singleton_iff_isMaximal z).mp hz
  obtain ⟨f,hf⟩ := fieldPoint (K := K) z.asIdeal
  rw [ev_ext f] at hf
  exact ⟨_,PrimeSpectrum.ext hf⟩

omit [IsAlgClosed K] in
lemma pt_closed (x : D →ₐ[k] K) : IsClosed {pt x} := by
  apply (isClosed_singleton_iff_isMaximal _).mpr
  exact RingHom.ker_isMaximal_of_surjective _ fun c =>
    ⟨algebraMap K (K ⊗[k] D) c, (ev x).commutes c⟩

def tr (g : GP H K) : K ⊗[k] A →ₐ[K] K ⊗[k] A :=
  Algebra.TensorProduct.lift (Algebra.ofId K _)
    ((GIT.pair (H := H) includeRight
      ((includeLeft : K →ₐ[k] K ⊗[k] A).comp g.ofConv)).comp ρ.coaction)
    (fun _ _ => Commute.all _ _)

omit [IsAlgClosed K] in
lemma trPt (x : A →ₐ[k] K) (g : GP H K) :
    comap (tr ρ g).toRingHom (pt x) = pt (act ρ x g) := by
  have eq : (ev x).comp (tr ρ g) = ev (act ρ x g) := by
    have aux (z : A ⊗[k] H) :
        ev x (GIT.pair (H := H) includeRight
          ((includeLeft : K →ₐ[k] K ⊗[k] A).comp g.ofConv) z) =
        GIT.pair (H := H) x g.ofConv z := by
      induction z using TensorProduct.inductionOn with
      | add _ _ e f => simp [e,f]
      | tmul a b =>
        change ev x ((1 ⊗ₜ[k] a) * (g.ofConv b ⊗ₜ[k] 1)) = x a * g.ofConv b
        simp [ev,mul_comm]
    ext a
    change ev x (tr ρ g (1 ⊗ₜ[k] a)) = ev (act ρ x g) (1 ⊗ₜ[k] a)
    simp only [tr, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rw [AlgHom.comp_apply,aux]
    simp [act,ev]
  apply PrimeSpectrum.ext
  change RingHom.ker ((ev x).comp (tr ρ g)).toRingHom = _
  rw [eq]
  rfl

omit [IsAlgClosed K] in
lemma orbPt (x : A →ₐ[k] K) (g : GP H K) :
    comap (orbitHom ρ x).toRingHom (pt g.ofConv) = pt (act ρ x g) := by
  have eq : (ev g.ofConv).comp (orbitHom ρ x) = ev (act ρ x g) := by
    have aux (z : A ⊗[k] H) :
        ev g.ofConv (Algebra.TensorProduct.map x (AlgHom.id k H) z) =
        GIT.pair (H := H) x g.ofConv z := by
      induction z using TensorProduct.inductionOn with
      | add _ _ e f => simp [e,f]
      | tmul a b => rfl
    ext a
    change ev g.ofConv (orbitHom ρ x (1 ⊗ₜ[k] a)) = ev (act ρ x g) (1 ⊗ₜ[k] a)
    simp only [orbitHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply]
    rw [aux]
    simp [act,ev]
  apply PrimeSpectrum.ext
  change RingHom.ker ((ev g.ofConv).comp (orbitHom ρ x)).toRingHom = _
  rw [eq]
  rfl

def rationalOrbit (x : A →ₐ[k] K) := Set.range fun g : GP H K => pt (act ρ x g)

omit [IsAlgClosed K] in
lemma self_mem (x : A →ₐ[k] K) : pt x ∈ rationalOrbit ρ x :=
  ⟨1, by simp only [actOne]⟩

omit [IsAlgClosed K] in
lemma ratSub (x : A →ₐ[k] K) : rationalOrbit ρ x ⊆ orbit ρ x := by
  rintro _ ⟨g,rfl⟩
  exact ⟨_,orbPt ρ x g⟩

omit [IsAlgClosed K] in
lemma jac [Algebra.FiniteType k D] : JacobsonSpace (PrimeSpectrum (K ⊗[k] D)) :=
  by
    haveI := finiteSpec (k := K) (K ⊗[k] D)
    exact LocallyOfFiniteType.jacobsonSpace (sp (algebraMap K (K ⊗[k] D)))

variable [Algebra.Smooth k H] [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
lemma orbitHits (x : A →ₐ[k] K) {s : Set (PrimeSpectrum (K ⊗[k] A))}
    (hs : IsLocallyClosed s) (hn : (s ∩ orbit ρ x).Nonempty) :
    (s ∩ rationalOrbit ρ x).Nonempty := by
  haveI := jac (k := k) (D := H) (K := K)
  obtain ⟨_,hz,w,rfl⟩ := hn
  obtain ⟨v,hv,hvc⟩ := nonempty_inter_closedPoints
    (show (comap (orbitHom ρ x).toRingHom ⁻¹' s).Nonempty from ⟨w,hz⟩)
    (hs.preimage (continuous_comap _))
  obtain ⟨g,rfl⟩ := pt_surj v hvc
  exact ⟨_,hv,toConv g,(orbPt ρ x (toConv g)).symm⟩

omit [Algebra.FiniteType k A] in
lemma ratClosure (x : A →ₐ[k] K) :
    closure (rationalOrbit ρ x) = closure (orbit ρ x) := by
  apply le_antisymm (closure_mono (ratSub ρ x))
  apply closure_minimal _ isClosed_closure
  intro z hz
  exact mem_closure_iff.mpr fun s hs h => orbitHits ρ x hs.isLocallyClosed ⟨z,h,hz⟩

omit [Algebra.FiniteType k A] in
lemma smaller (x z : A →ₐ[k] K) (hz : pt z ∈ closure (orbit ρ x)) :
    closure (orbit ρ z) ⊆ closure (orbit ρ x) := by
  rw [← ratClosure] at hz
  rw [← ratClosure, ← ratClosure]
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨g,rfl⟩
  dsimp only
  rw [← trPt]
  apply closure_minimal (s := rationalOrbit ρ x) _ (isClosed_closure.preimage (continuous_comap (tr ρ g).toRingHom)) hz
  rintro _ ⟨h,rfl⟩
  change comap (tr ρ g).toRingHom (pt (act ρ x h)) ∈ closure (rationalOrbit ρ x)
  rw [trPt,actMul]
  exact subset_closure ⟨_,rfl⟩

omit [IsAlgClosed K] in
lemma construct (x : A →ₐ[k] K) : IsConstructible (orbit ρ x) := by
  haveI := Algebra.FiniteType.isNoetherianRing K (K ⊗[k] A)
  apply isConstructible_range_comap
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (K ⊗[k] A))
  rw [show (orbitHom ρ x).toRingHom.comp (algebraMap K (K ⊗[k] A)) = algebraMap K _ from RingHom.ext (orbitHom ρ x).commutes]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

open private goodPoint from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitOrbits

lemma hasClosed {X : Type u} [TopologicalSpace X] [JacobsonSpace X] {s : Set X}
    (hs : IsConstructible s) (hn : s.Nonempty) : (s ∩ closedPoints X).Nonempty := by
  obtain ⟨x,hx,h⟩ := goodPoint hs hn
  obtain ⟨y,⟨hy,hc⟩,hyc⟩ := nonempty_inter_closedPoints
    (show (interior (coborder s) ∩ closure s).Nonempty from ⟨x,h,subset_closure hx⟩)
    (isOpen_interior.isLocallyClosed.inter isClosed_closure.isLocallyClosed)
  exact ⟨y,mem_coborder_iff_imp.mp (interior_subset hy) hc,hyc⟩

omit [IsAlgClosed K] [Algebra.Smooth k H] [Algebra.FiniteType k A] in
lemma sameOrbit {x z : A →ₐ[k] K} (h : (rationalOrbit ρ x ∩ rationalOrbit ρ z).Nonempty) :
    rationalOrbit ρ x = rationalOrbit ρ z := by
  letI : Group (GP H K) := convolutionGroup H (CommAlgCat.of k K)
  obtain ⟨_,⟨g,rfl⟩,l,hl⟩ := h
  have e : act ρ z l = act ρ x g := pt_inj hl
  have aux (a : A →ₐ[k] K) (b : GP H K) : rationalOrbit ρ (act ρ a b) = rationalOrbit ρ a := by
    ext w
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨b*c,congrArg pt (actMul ρ a b c).symm⟩
    · rintro ⟨c,rfl⟩
      exact ⟨b⁻¹*c,by simp only [actMul,mul_inv_cancel_left]⟩
  rw [← aux x g, ← e, aux]

lemma minimalClosed (x : A →ₐ[k] K)
    (hm : ∀ z : A →ₐ[k] K, pt z ∈ closure (orbit ρ x) →
      closure (orbit ρ x) ⊆ closure (orbit ρ z)) : IsClosed (orbit ρ x) := by
  haveI := Algebra.FiniteType.isNoetherianRing K (K ⊗[k] A)
  haveI := jac (k := k) (K := K) (D := A)
  apply isClosed_of_closure_subset
  intro w hw
  by_contra hn
  have hc : IsConstructible (closure (orbit ρ x)) := by
    simpa using ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
      (isClosed_closure (s := orbit ρ x)).isOpen_compl).compl
  obtain ⟨v,⟨hv,hv'⟩,hvc⟩ := hasClosed (hc.sdiff (construct ρ x)) ⟨w,hw,hn⟩
  obtain ⟨z,rfl⟩ := pt_surj v hvc
  obtain ⟨d,hd,hi⟩ := goodPoint (construct ρ x) ⟨_,ratSub ρ x (self_mem ρ x)⟩
  obtain ⟨e,he,he'⟩ := mem_closure_iff.mp (hm z hv (subset_closure hd)) _
    isOpen_interior hi
  obtain ⟨t,ht,ht'⟩ := orbitHits ρ z isOpen_interior.isLocallyClosed ⟨e,he,he'⟩
  have htX : t ∈ orbit ρ x := mem_coborder_iff_imp.mp (interior_subset ht)
    (smaller ρ x z hv (subset_closure (ratSub ρ z ht')))
  obtain ⟨g,rfl⟩ := ht'
  obtain ⟨_,rfl,hg⟩ := orbitHits ρ x (pt_closed (act ρ z g)).isLocallyClosed ⟨_,rfl,htX⟩
  apply hv'
  apply ratSub
  rw [sameOrbit ρ (z := z) ⟨_,hg,g,rfl⟩]
  exact self_mem ρ z

omit [IsAlgClosed K] [Algebra.Smooth k H] [Algebra.FiniteType k A] in
lemma sameFiber (x z : A →ₐ[k] K) (hz : pt z ∈ closure (orbit ρ x)) :
    z.comp (B ρ).val = x.comp (B ρ).val := by
  ext b
  let t := (1 : K) ⊗ₜ[k] (b : A) - x b ⊗ₜ[k] (1 : A)
  rw [orbit,closure_range_comap] at hz
  have ht : t ∈ RingHom.ker (orbitHom ρ x).toRingHom := by
    change orbitHom ρ x t = 0
    rw [show t = _ from rfl, map_sub, sub_eq_zero]
    simp [orbitHom,show ρ.coaction (b : A) = (b : A) ⊗ₜ[k] (1 : H) from sub_eq_zero.mp b.property,
      Algebra.TensorProduct.one_def]
  have e : ev z t = 0 := hz ht
  simpa [t,ev,sub_eq_zero] using e

omit [Algebra.Smooth k H] in
lemma liftFiber (red : rationalLinearlyReductive H) (y : B ρ →ₐ[k] K) :
    ∃ x : A →ₐ[k] K, x.comp (B ρ).val = y := by
  letI := y.toRingHom.toAlgebra
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType k (B ρ) A
  haveI : Nontrivial (K ⊗[B ρ] A) :=
    Function.Injective.nontrivial (GitClosed.universalEqualizer ρ red K).1
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (K ⊗[B ρ] A)
  obtain ⟨f,_⟩ := fieldPoint (K := K) I
  let g := (f.restrictScalars (B ρ)).comp (includeRight : A →ₐ[B ρ] K ⊗[B ρ] A)
  exact ⟨{ __ := g.toRingHom
           commutes' := fun a => (g.commutes (algebraMap k (B ρ) a)).trans (y.commutes a) },
    AlgHom.ext g.commutes⟩

lemma existsClosed (red : rationalLinearlyReductive H) (y : B ρ →ₐ[k] K) :
    ∃ x : A →ₐ[k] K, x.comp (B ρ).val = y ∧ IsClosed (orbit ρ x) := by
  haveI := Algebra.FiniteType.isNoetherianRing K (K ⊗[k] A)
  let c (x : A →ₐ[k] K) : TopologicalSpace.Closeds (PrimeSpectrum (K ⊗[k] A)) :=
    ⟨closure (orbit ρ x),isClosed_closure⟩
  obtain ⟨w,hw⟩ := liftFiber ρ red y
  obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := wellFounded_lt.has_min
    (c '' {x | x.comp (B ρ).val = y}) ⟨_,w,hw,rfl⟩
  refine ⟨x,hx,minimalClosed ρ x ?_⟩
  intro z hz
  by_contra hn
  exact hm _ ⟨z,(sameFiber ρ x z hz).trans hx,rfl⟩
    (lt_of_le_not_ge (show c z ≤ c x from smaller ρ x z hz) hn)

omit [IsAlgClosed K] [Algebra.Smooth k H] [Algebra.FiniteType k A] in
lemma closuresMeet (red : rationalLinearlyReductive H) (x z : A →ₐ[k] K)
    (he : x.comp (B ρ).val = z.comp (B ρ).val) :
    (closure (orbit ρ x) ∩ closure (orbit ρ z)).Nonempty := by
  obtain ⟨h,ha,_⟩ := GitAverage.reductive red
  obtain ⟨P,_,hp⟩ := ha.reynolds ρ
  let L := (TensorProduct.rid k K).toLinearMap.comp (h.lTensor K)
  have aux (v : A →ₐ[k] K) (c : K) (t : A ⊗[k] H) :
      L ((c ⊗ₜ[k] (1 : H)) * Algebra.TensorProduct.map v (AlgHom.id k H) t) =
      c * v (TensorProduct.rid k A (h.lTensor A t)) := by
    induction t using TensorProduct.inductionOn with
    | add _ _ a b => simp only [map_add, mul_add, a, b]
    | tmul a b =>
      simp [L, Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def, mul_left_comm]
  have formula (v : A →ₐ[k] K) (c : K) (a : A) :
      L (orbitHom ρ v (c ⊗ₜ[k] a)) = c * v (P a) := by
    rw [hp]
    exact aux v c (ρ.coaction a)
  have eq (t : K ⊗[k] A) : L (orbitHom ρ x t) = L (orbitHom ρ z t) := by
    induction t using TensorProduct.inductionOn with
    | add _ _ a b => simp only [map_add,a,b]
    | tmul c a => rw [formula,formula,show x (P a) = z (P a) from DFunLike.congr_fun he (P a)]
  rw [orbit, orbit, closure_range_comap, closure_range_comap, ← zeroLocus_sup,
    Set.nonempty_iff_ne_empty, ne_eq, zeroLocus_empty_iff_eq_top]
  intro e
  obtain ⟨a,ha',b,hb,hab⟩ := Submodule.mem_sup.mp
    (show (1 : K ⊗[k] A) ∈ RingHom.ker (orbitHom ρ x).toRingHom ⊔
      RingHom.ker (orbitHom ρ z).toRingHom by rw [e]; trivial)
  change orbitHom ρ x a = 0 at ha'
  change orbitHom ρ z b = 0 at hb
  have h1 : L (1 : K ⊗[k] H) = 1 := by
    change TensorProduct.rid k K (h.lTensor K ((1 : K) ⊗ₜ[k] (1 : H))) = 1
    rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,ha.normalized,one_smul]
  have m := congrArg (fun t => L (orbitHom ρ x t)) hab
  simp only [map_add,ha',eq b,hb,map_zero,map_one,h1,zero_add] at m
  exact zero_ne_one m

lemma orbitInClosure (red : rationalLinearlyReductive H) (x z : A →ₐ[k] K)
    (he : x.comp (B ρ).val = z.comp (B ρ).val) (hx : IsClosed (orbit ρ x)) :
    orbit ρ x ⊆ closure (orbit ρ z) := by
  haveI := jac (k := k) (K := K) (D := A)
  have hn := closuresMeet ρ red x z he
  rw [hx.closure_eq] at hn
  obtain ⟨t,⟨ht,hz⟩,hc⟩ := nonempty_inter_closedPoints hn (hx.inter isClosed_closure).isLocallyClosed
  obtain ⟨w,rfl⟩ := pt_surj t hc
  obtain ⟨_,rfl,hw⟩ := orbitHits ρ x (pt_closed w).isLocallyClosed ⟨_,rfl,ht⟩
  have e := sameOrbit ρ (x := x) (z := w) ⟨_,hw,self_mem ρ w⟩
  apply subset_closure.trans
  rw [← ratClosure,e,ratClosure]
  exact smaller ρ z w hz

theorem geometricFiber (red : rationalLinearlyReductive H) (y : B ρ →ₐ[k] K) :
    closedOrbit ρ y := by
  obtain ⟨x,hx,hc⟩ := existsClosed ρ red y
  refine ⟨orbit ρ x,⟨hc,x,hx,rfl⟩,?_⟩
  rintro _ ⟨hd,z,hz,rfl⟩
  have e := hx.trans hz.symm
  exact Set.Subset.antisymm (hc.closure_eq ▸ orbitInClosure ρ red z x e.symm hd)
    (hd.closure_eq ▸ orbitInClosure ρ red x z e hc)

theorem affineGoodQuotient : Specs.GeoVolumeTwo.GIT02.affineGoodQuotient.{u} := by
  intro k _ _ H _ A _ _ _ ρ red
  refine ⟨(GitClosed.images ρ red).1, GitClosed.sheaf ρ red,
    fun Z hz hs => (GitClosed.closedSets ρ red Z hz hs).2, ?_, categoricalProof ρ red⟩
  intro K _ _ _ y
  exact geometricFiber ρ red y

end GeoVolumeTwo.GIT02
