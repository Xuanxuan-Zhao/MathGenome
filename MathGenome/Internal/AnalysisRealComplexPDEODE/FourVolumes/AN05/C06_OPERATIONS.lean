import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_OPERATIONS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Sheaves
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05
namespace Operations
variable {X : TopCat.{u}} {R Q : Rings X} {F G H : Modules R}
  {U V W T : Opens X} {n m p : ℕ}
set_option maxHeartbeats 1000000

/-- Compute pushouts by sheafifying presheaf pushouts. This lets us forget the module action before taking local lifts. -/
private theorem preserve (R : Rings X) :
    PreservesColimitsOfShape WalkingSpan (SheafOfModules.toSheaf.{u} R) where
  preservesColimit {D} := by
    let L := PresheafOfModules.sheafification.{u} (R := R) (𝟙 R.obj)
    let B := SheafOfModules.toSheaf.{u} R
    let K := D ⋙ SheafOfModules.forget R
    let e : K ⋙ L ≅ D := Functor.isoWhiskerLeft D
      (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit)
    have : PreservesColimit K (L ⋙ B) :=
      inferInstanceAs (PreservesColimit K (PresheafOfModules.toPresheaf R.obj ⋙
        presheafToSheaf _ AddCommGrpCat))
    have : PreservesColimit (K ⋙ L) B :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit K))
        (isColimitOfPreserves (L ⋙ B) (colimit.isColimit K))
    exact preservesColimit_of_iso_diagram B e

abbrev act (f : F ⟶ G) (U : Opens X) :
    Sections F U →ₗ[Scalars R U] Sections G U := (f.val.app (op U)).hom

lemma lift (f : F ⟶ G) [Epi f] (t : Sections G U) (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ ∃ s, act f V s = restrict G h t := by
  have := preserve R
  have e := (TopCat.Sheaf.isLocallySurjective_iff_epi
    ((SheafOfModules.toSheaf R).map f)).mpr (preserves_epi_of_preservesColimit (SheafOfModules.toSheaf R) f)
  obtain ⟨V,h,a,b⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp e U t x hx
  exact ⟨V,h,b,a⟩

lemma inj (f : F ⟶ G) [Mono f] (U : Opens X) : Function.Injective (act f U) :=
  (ModuleCat.mono_iff_injective ((SheafOfModules.evaluation R (op U)).map f)).mp
    (Functor.map_mono _ _)

lemma pre (S : ShortComplex (Modules R)) (hs : S.Exact) [Mono S.f]
    (t : Sections S.X₂ U) (ht : act S.g U t = 0) : ∃ a, act S.f U a = t := by
  have : (SheafOfModules.evaluation.{u} R (op U)).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  exact
    (ShortComplex.moduleCat_exact_iff _).mp
      (hs.map_of_mono_of_preservesKernel (SheafOfModules.evaluation R (op U))
      inferInstance inferInstance) t ht

lemma vanish (S : ShortComplex (Modules R)) (a : Sections S.X₁ U) :
    act S.g U (act S.f U a) = 0 := by
  exact congrArg (fun f : S.X₁ ⟶ S.X₃ => act f U a) S.zero

lemma rid (s : Sections F U) : restrict F le_rfl s = s := by
  exact congrArg (fun f : (underlying F).obj.obj (op U) ⟶ (underlying F).obj.obj (op U) => f s) ((underlying F).obj.map_id (op U))

lemma rr (h : V ≤ U) (k : W ≤ V) (s : Sections F U) :
    restrict F k (restrict F h s) = restrict F (k.trans h) s :=
  (F.val.map_comp_apply (homOfLE h).op (homOfLE k).op s).symm

lemma nat (f : F ⟶ G) (h : V ≤ U) (s : Sections F U) :
    act f V (restrict F h s) = restrict G h (act f U s) :=
  PresheafOfModules.naturality_apply f.val (homOfLE h).op s

lemma amap (f : F ⟶ G) (s : Fin n → Sections F U) (h : V ≤ U) (a : Fin n → Scalars R V) :
    act f V (familyMap F s h a) = familyMap G (fun i => act f U (s i)) h a := by
  change act f V (∑ i, a i • restrict F h (s i)) = ∑ i, a i • restrict G h (act f U (s i))
  simp only [map_sum, map_smul, nat]

lemma rz (F : Modules R) (h : V ≤ U) : restrict F h 0 = 0 :=
  map_zero (F.val.restrictₛₗ (homOfLE h).op)

lemma shrink (s : Fin n → Sections F U) (h : V ≤ U) (k : W ≤ V)
    (a : Fin n → Scalars R W) :
    familyMap F (fun i => restrict F h (s i)) k a = familyMap F s (k.trans h) a := by
  change (∑ i, a i • restrict F k (restrict F h (s i))) = ∑ i, a i • restrict F _ (s i)
  simp only [rr]

lemma smaller {s : Fin n → Sections F U} (g : generates F s) (h : V ≤ U) :
    generates F (fun i => restrict F h (s i)) := by
  intro W k a x hx
  obtain ⟨T,l,ht,b,e⟩ := g W (k.trans h) a x hx
  exact ⟨T,l,ht,b,(shrink s h _ b).trans e⟩

/-- Shrink finitely many local witnesses to a common neighborhood. -/
lemma common {x : X} (hx : x ∈ U)
    (A : Opens X → Type u) (P : Fin n → ∀ V : Opens X, V ≤ U → A V → Prop)
    (down : ∀ i V h a, P i V h a → ∀ W (k : W ≤ V), ∃ b, P i W (k.trans h) b)
    (each : ∀ i, ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ ∃ a, P i V h a) :
    ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ ∃ a : Fin n → A V, ∀ i, P i V h (a i) := by
  choose V h hv a ha using each
  let W := U ⊓ ⨅ i, V i
  have k (i) : W ≤ V i := inf_le_right.trans (iInf_le _ i)
  choose b hb using fun i => down i _ _ _ (ha i) W (k i)
  refine ⟨W,inf_le_left,⟨hx,?_⟩,b,hb⟩
  rw [Opens.coe_iInf,Set.mem_iInter]
  exact hv

lemma lifts (f : F ⟶ G) [Epi f] (s : Fin n → Sections G U) {x : X} (hx : x ∈ U) :
    ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ ∃ t : Fin n → Sections F V,
      ∀ i, act f V (t i) = restrict G h (s i) := by
  apply common hx (fun V => Sections F V) (fun i V h a => act f V a = restrict G h (s i))
    _ (fun i => lift f (s i) x hx)
  intro i V h a e W k
  exact ⟨restrict F k a, by rw [nat,e,rr]⟩

lemma pieces (s : Fin n → Sections F U) (t : Fin m → Sections F U)
    (h : V ≤ U) (a : Fin (n+m) → Scalars R V) :
    familyMap F (Fin.append s t) h a =
    familyMap F s h (fun i => a (Fin.castAdd m i)) +
    familyMap F t h (fun i => a (Fin.natAdd n i)) := by
  change (∑ i, a i • restrict F h (Fin.append s t i)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

lemma joinMap (s : Fin n → Sections F U) (t : Fin m → Sections F U)
    (h : V ≤ U) (a : Fin n → Scalars R V) (b : Fin m → Scalars R V) :
    familyMap F (Fin.append s t) h (Fin.append a b) =
    familyMap F s h a + familyMap F t h b := by
  rw [pieces]
  simp only [Fin.append_left, Fin.append_right]

lemma comb (s : Fin n → Sections F U) (h : V ≤ U) (k : W ≤ V)
    (r : Fin m → Fin n → Scalars R V) (a : Fin m → Scalars R W) :
    familyMap F (fun i => familyMap F s h (r i)) k a =
    familyMap F s (k.trans h) (∑ i, a i • restrictTuple R k (r i)) := by
  change (∑ i, a i • restrict F k (familyMap F s h (r i))) = _
  simp only [familyMap_restrict,map_sum,map_smul]

abbrev reg (R : Rings X) : Modules R := SheafOfModules.unit R
abbrev Vec (R : Rings X) (U : Opens X) (n : ℕ) := Fin n → Scalars R U

/-- Combine columns with coefficients on the left, after restricting to the smaller open. -/
def mix (b : Fin m → Vec R U n) (h : V ≤ U) :
    Vec R V m →ₗ[Scalars R V] Vec R V n :=
  Fintype.linearCombination _ (fun i => restrictTuple R h (b i))

lemma coord (b : Fin m → Vec R U n) (h : V ≤ U) (a : Vec R V m) (i : Fin n) :
    mix b h a i = familyMap (reg R) (fun j => b j i) h a := by
  change (∑ j, a j • restrictTuple R h (b j)) i = _
  rw [Finset.sum_apply]
  rfl

lemma mixRes (b : Fin m → Vec R U n) (h : V ≤ U) (k : W ≤ V) (a : Vec R V m) :
    restrictTuple R k (mix b h a) = mix b (k.trans h) (restrictTuple R k a) := by
  funext i
  rw [coord]
  unfold restrictTuple at *
  rw [coord]
  exact familyMap_restrict (reg R) (fun j => b j i) h k a

lemma mixMix (b : Fin m → Vec R U n) (h : V ≤ U) (k : W ≤ V)
    (r : Fin p → Vec R V m) (a : Vec R W p) :
    mix (fun i => mix b h (r i)) k a = mix b (k.trans h) (mix r k a) := by
  funext i
  simp only [coord]
  exact comb (F := reg R) (fun j => b j i) h k r a

lemma rt (a : Vec R U n) (h : V ≤ U) (k : W ≤ V) :
    restrictTuple R k (restrictTuple R h a) = restrictTuple R (k.trans h) a :=
  funext fun i => rr (F := reg R) h k (a i)

/-- Project generators of an enlarged relation system when each relation locally extends to a solution. -/
lemma project (s : Fin n → Sections F U) (h : V ≤ U)
    (t : Fin (n+m) → Sections G V) (k : W ≤ V) (g : finiteRelationsOn G t k)
    (sound : ∀ a, familyMap G t k a = 0 →
      familyMap F s (k.trans h) (fun i => a (Fin.castAdd m i)) = 0)
    (complete : ∀ (T : Opens X) (l : T ≤ W) a, familyMap F s (l.trans (k.trans h)) a = 0 →
      ∀ y ∈ T, ∃ D : Opens X, ∃ d : D ≤ T, y ∈ D ∧ ∃ b,
        familyMap G t (d.trans (l.trans k)) (Fin.append (restrictTuple R d a) b) = 0) :
    finiteRelationsOn F s (k.trans h) := by
  obtain ⟨p,r,hr⟩ := g
  refine ⟨p,fun i => ⟨_,sound _ (r i).property⟩,?_⟩
  intro T l a y hy
  obtain ⟨D,d,hd,b,hb⟩ := complete T l a.val a.property y hy
  obtain ⟨E,e,he,c,hc⟩ := hr D (d.trans l) ⟨_,hb⟩ y hd
  refine ⟨E,e.trans d,he,c,?_⟩
  funext i
  have z := congrFun hc (Fin.castAdd m i)
  simp only [Finset.sum_apply,Pi.smul_apply,restrictTuple,Fin.append_left] at z ⊢
  refine z.trans ?_
  exact (congrArg (fun f : Scalars R T ⟶ Scalars R E => f (a.val i))
    (R.obj.map_comp (homOfLE d).op (homOfLE e).op)).symm

lemma genImage (f : F ⟶ G) [Epi f] (g : locallyFG F) : locallyFG G := by
  intro x
  obtain ⟨U,hx,n,s,hs⟩ := g x
  refine ⟨U,hx,n,fun i => act f U (s i),?_⟩
  intro V h t y hy
  obtain ⟨W,k,hw,b,hb⟩ := lift f t y hy
  obtain ⟨T,l,ht,a,ha⟩ := hs W (k.trans h) b y hw
  refine ⟨T,l.trans k,ht,a,?_⟩
  rw [← amap,ha,nat,hb,rr]

lemma kernelCoherent (S : ShortComplex (Modules R)) (hs : S.Exact) [Mono S.f]
    (g : coherent S.X₂) (j : coherent S.X₃) : coherent S.X₁ := by
  constructor
  · intro x
    obtain ⟨U,hx,n,s,hg⟩ := g.1 x
    obtain ⟨V,h,hv,m,r,hr⟩ := j.2 U n (fun i => act S.g U (s i)) x hx
    choose t ht using fun i => pre S hs (familyMap S.X₂ s h (r i).val)
      ((amap S.g s h _).trans (r i).property)
    refine ⟨V,hv,m,t,?_⟩
    intro W k a y hy
    obtain ⟨D,d,hd,b,hb⟩ := hg W (k.trans h) (act S.f W a) y hy
    have z : familyMap S.X₃ (fun i => act S.g U (s i)) (d.trans (k.trans h)) b = 0 := by
      rw [← amap,hb,nat,vanish,rz]
    obtain ⟨E,e,he,c,hc⟩ := hr D (d.trans k) ⟨b,z⟩ y hd
    refine ⟨E,e.trans d,he,c,inj S.f E ?_⟩
    rw [amap,funext ht,comb s h _ (fun i => (r i).val),hc,← familyMap_restrict _ s (d.trans (k.trans h)) e b,hb,rr,nat]
  · intro U n s x hx
    obtain ⟨V,h,hv,m,r,hr⟩ := g.2 U n (fun i => act S.f U (s i)) x hx
    have eq (W : Opens X) (k : W ≤ U) a :
        familyMap S.X₂ (fun i => act S.f U (s i)) k a = 0 ↔ familyMap S.X₁ s k a = 0 := by
      rw [← amap,← map_zero (act S.f W), (inj S.f W).eq_iff]
    exact ⟨V,h,hv,m,fun i => ⟨(r i).val,(eq _ _ _).mp (r i).property⟩,
      fun W k a => hr W k ⟨a.val,(eq _ _ _).mpr a.property⟩⟩

lemma mapped (f : F ⟶ G) (s : Fin n → Sections F V) (t : Fin n → Sections G U)
    (h : V ≤ U) (e : ∀ i, act f V (s i) = restrict G h (t i))
    (k : W ≤ V) (a : Fin n → Scalars R W) :
    act f W (familyMap F s k a) = familyMap G t (k.trans h) a := by
  rw [amap,funext e,shrink]

lemma quotient (S : ShortComplex (Modules R)) (hs : S.ShortExact)
    (g : locallyFG S.X₁) (j : coherent S.X₂) : coherent S.X₃ := by
  have := hs.mono_f
  have := hs.epi_g
  refine ⟨genImage S.g j.1,?_⟩
  intro U n s x hx
  obtain ⟨A,a,ha,t,ht⟩ := lifts S.g s hx
  obtain ⟨B,hb,m,r,hr⟩ := g x
  let V := A ⊓ B
  have d : V ≤ A := inf_le_left
  have e : V ≤ B := inf_le_right
  let u := fun i => restrict S.X₂ d (t i)
  let v := fun i => restrict S.X₁ e (r i)
  let w := fun i => act S.f V (v i)
  have hu (i) : act S.g V (u i) = restrict S.X₃ (d.trans a) (s i) := by
    unfold u
    rw [nat,ht,rr]
  obtain ⟨W,k,hw,gw⟩ := j.2 V _ (Fin.append u w) x ⟨ha,hb⟩
  refine ⟨W,k.trans (d.trans a),hw,project s (d.trans a) _ k gw ?_ ?_⟩
  · intro b z
    rw [pieces,← amap S.f v] at z
    apply_fun act S.g W at z
    rw [map_add,vanish,add_zero,map_zero,mapped _ _ _ _ hu] at z
    exact z
  · intro T l b z y hy
    obtain ⟨c,hc⟩ := pre S hs.exact (familyMap S.X₂ u (l.trans k) b)
      ((mapped _ _ _ _ hu _ _).trans z)
    obtain ⟨D,i,hi,f,hf⟩ := smaller hr e T (l.trans k) c y hy
    refine ⟨D,i,hi,-f,?_⟩
    rw [joinMap,← amap S.f v,map_neg,hf,map_neg,nat,hc,
      familyMap_restrict,add_neg_cancel]

lemma extension (S : ShortComplex (Modules R)) (hs : S.ShortExact)
    (g : coherent S.X₁) (j : coherent S.X₃) : coherent S.X₂ := by
  have := hs.mono_f
  have := hs.epi_g
  constructor
  · intro x
    obtain ⟨U,hx,n,s,hg⟩ := j.1 x
    obtain ⟨A,a,ha,t,ht⟩ := lifts S.g s hx
    obtain ⟨B,hb,m,r,hr⟩ := g.1 x
    let V := A ⊓ B
    have d : V ≤ A := inf_le_left
    have e : V ≤ B := inf_le_right
    let u := fun i => restrict S.X₂ d (t i)
    let v := fun i => restrict S.X₁ e (r i)
    have hu (i) : act S.g V (u i) = restrict S.X₃ (d.trans a) (s i) := by
      unfold u
      rw [nat,ht,rr]
    refine ⟨V,⟨ha,hb⟩,n+m,Fin.append u (fun i => act S.f V (v i)),?_⟩
    intro W k b y hy
    obtain ⟨D,l,hl,c,hc⟩ := hg W (k.trans (d.trans a)) (act S.g W b) y hy
    obtain ⟨z,hz⟩ := pre S hs.exact
      (restrict S.X₂ l b - familyMap S.X₂ u (l.trans k) c)
      (by rw [map_sub,nat,mapped _ _ _ _ hu,hc,sub_self])
    obtain ⟨E,i,hi,f,hf⟩ := smaller hr e D (l.trans k) z y hl
    refine ⟨E,i.trans l,hi,Fin.append (restrictTuple R i c) f,?_⟩
    rw [joinMap,← amap S.f v,hf,nat,hz,
      show restrict S.X₂ i (restrict S.X₂ l b - familyMap S.X₂ u (l.trans k) c) =
        restrict S.X₂ i (restrict S.X₂ l b) - restrict S.X₂ i (familyMap S.X₂ u (l.trans k) c)
        from map_sub (S.X₂.val.restrictₛₗ (homOfLE i).op) _ _,
      rr,familyMap_restrict,add_sub_cancel]
  · intro U n s x hx
    obtain ⟨V,h,hv,m,r,hr⟩ := j.2 U n (fun i => act S.g U (s i)) x hx
    let b := fun i => (r i).val
    choose t ht using fun i => pre S hs.exact (familyMap S.X₂ s h (b i))
      ((amap S.g s h _).trans (r i).property)
    obtain ⟨W,k,hw,p,q,hq⟩ := g.2 V m t x hv
    have eq (D : Opens X) (l : D ≤ V) (a : Fin m → Scalars R D) :
        familyMap S.X₁ t l a = 0 ↔
        familyMap S.X₂ s (l.trans h) (∑ i, a i • restrictTuple R l (b i)) = 0 := by
      rw [← comb s h l b,← funext ht,← amap,← map_zero (act S.f D),(inj S.f D).eq_iff]
    refine ⟨W,k.trans h,hw,p,fun i => ⟨_,(eq W k _).mp (q i).property⟩,?_⟩
    intro T l a y hy
    have z : familyMap S.X₃ (fun i => act S.g U (s i)) (l.trans (k.trans h)) a.val = 0 := by
      rw [← amap,show familyMap S.X₂ s (l.trans (k.trans h)) a.val = 0 from a.property,map_zero]
    obtain ⟨D,d,hd,c,hc⟩ := hr T (l.trans k) ⟨a.val,z⟩ y hy
    have z' : familyMap S.X₁ t (d.trans (l.trans k)) c = 0 := by
      apply (eq _ _ _).mpr
      unfold b
      rw [hc]
      exact relations_restrict _ s (l.trans (k.trans h)) d a.val a.property
    obtain ⟨E,e,he,f,hf⟩ := hq D (d.trans l) ⟨c,z'⟩ y hd
    refine ⟨E,e.trans d,he,f,?_⟩
    let v := fun j => (q j).val
    change mix v (e.trans (d.trans l)) f = restrictTuple R e c at hf
    change mix b (d.trans (l.trans k)) c = restrictTuple R d a.val at hc
    change mix (fun j => mix b k (v j)) (e.trans (d.trans l)) f = _
    rw [mixMix b k _ v,hf,← mixRes b (d.trans (l.trans k)) e c,hc,rt]

end Operations
open Operations

theorem coherentExact : coherentExactType.{u} := by
  intro X R S hs
  have := hs.mono_f
  exact ⟨fun a => quotient S hs a.1,kernelCoherent S hs.exact,extension S hs⟩

theorem coherentMorphism : coherentMorphismType.{u} := by
  intro X R F G f a b
  have hk : coherent (kernel f) :=
    kernelCoherent (R := R) (ShortComplex.kernelSequence f) (ShortComplex.kernelSequence_exact f) a b
  have z : kernel.ι f ≫ factorThruImage f = 0 := by
    rw [← cancel_mono (image.ι f),Category.assoc,image.fac,kernel.condition,zero_comp]
  have w : image.ι f ≫ cokernel.π f = 0 := by
    rw [← cancel_epi (factorThruImage f),← Category.assoc,image.fac,cokernel.condition,comp_zero]
  let A := ShortComplex.mk _ _ z
  let B := ShortComplex.mk _ _ w
  have ha : A.ShortExact := by
    refine ShortComplex.ShortExact.mk' (A.exact_of_f_is_kernel ?_) inferInstance inferInstance
    apply KernelFork.IsLimit.ofι'
    intro D t ht
    change t ≫ factorThruImage f = 0 at ht
    exact ⟨kernel.lift f t (by rw [← image.fac f,← Category.assoc,ht,zero_comp]),
      kernel.lift_ι _ _ _⟩
  have hb : B.ShortExact := by
    refine ShortComplex.ShortExact.mk' (B.exact_of_g_is_cokernel ?_) inferInstance inferInstance
    apply CokernelCofork.IsColimit.ofπ'
    intro D t ht
    change image.ι f ≫ t = 0 at ht
    exact ⟨cokernel.desc f t (by rw [← image.fac f,Category.assoc,ht,comp_zero]),
      cokernel.π_desc _ _ _⟩
  have hi := quotient A ha hk.1 a
  exact ⟨hk,hi,quotient B hb hi.1 b⟩

namespace Operations
variable {X : TopCat.{u}} {R Q : Rings X} {F G : Modules R}
  {U V W T : Opens X} {n m p : ℕ}

lemma basis (h : V ≤ U) (a : Vec R V n) :
    mix (fun i j : Fin n => if i = j then (1 : Scalars R U) else 0) h a = a := by
  funext i
  change (∑ j, a j • restrictTuple R h (fun l => if j = l then 1 else 0)) i = _
  simp [Finset.sum_apply,restrictTuple,apply_ite]

/-- Solve a finite system of scalar equations by imposing one new equation on the previous solution generators. -/
lemma simultaneous (g : coherent (reg R)) (s : Fin n → Vec R U m)
    (I : Finset (Fin m)) (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ ∃ p, ∃ b : Fin p → Vec R V n,
      (∀ j, ∀ i ∈ I, mix s h (b j) i = 0) ∧
      ∀ (W : Opens X) (k : W ≤ V) (a : Vec R W n),
        (∀ i ∈ I, mix s (k.trans h) a i = 0) →
        ∀ y ∈ W, ∃ T : Opens X, ∃ l : T ≤ W, y ∈ T ∧ ∃ c,
          mix b (l.trans k) c = restrictTuple R l a := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨U,le_rfl,hx,n,fun i j => if i = j then 1 else 0,by simp,?_⟩
    intro W k a _ y hy
    exact ⟨W,le_rfl,hy,_,basis _ (restrictTuple R le_rfl a)⟩
  | @insert i I _ ih =>
    obtain ⟨V,h,hv,p,b,hb,gen⟩ := ih
    let t := fun j => mix s h (b j) i
    obtain ⟨W,k,hw,q,r,hr⟩ := g.2 V p t x hv
    let d := fun j => (r j).val
    have eq (T : Opens X) (l : T ≤ V) (a : Vec R T p) (z : Fin m) :
        mix s (l.trans h) (mix b l a) z =
          familyMap (reg R) (fun j => mix s h (b j) z) l a := by
      rw [← mixMix s h l b a,coord]
    refine ⟨W,k.trans h,hw,q,fun j => mix b k (d j),?_,?_⟩
    · intro j z hz
      rw [eq]
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact (r j).property
      · simp only [fun j => hb j z hz]
        change (∑ l, d j l • restrict (reg R) k 0) = 0
        simp [rz]
    · intro T l a ha y hy
      obtain ⟨D,e,hd,c,hc⟩ := gen T (l.trans k) a
        (fun z hz => ha z (Finset.mem_insert_of_mem hz)) y hy
      have z : familyMap (reg R) t (e.trans (l.trans k)) c = 0 := by
        unfold t
        rw [← eq,hc,← mixRes s (l.trans (k.trans h)) e a]
        unfold restrictTuple
        rw [ha i (Finset.mem_insert_self _ _),map_zero]
        rfl
      obtain ⟨E,f,he,u,hu⟩ := hr D (e.trans l) ⟨c,z⟩ y hd
      refine ⟨E,f.trans e,he,u,?_⟩
      change mix d (f.trans (e.trans l)) u = restrictTuple R f c at hu
      rw [mixMix b k _ d,hu,← mixRes b (e.trans (l.trans k)) f c,hc,rt]

lemma express {s : Fin m → Sections F U} (g : generates F s)
    (t : Fin n → Sections F V) (h : V ≤ U) (x : X) (hx : x ∈ V) :
    ∃ W : Opens X, ∃ k : W ≤ V, x ∈ W ∧ ∃ b : Fin n → Vec R W m,
      ∀ i, familyMap F s (k.trans h) (b i) = restrict F k (t i) := by
  apply common hx (fun W => Vec R W m)
    (fun i W k b => familyMap F s (k.trans h) b = restrict F k (t i))
    _ (fun i => g V h (t i) x hx)
  intro i W k a ha T l
  exact ⟨restrictTuple R l a,by rw [← familyMap_restrict _ s (k.trans h) l,ha,rr]⟩

lemma splitMix (s : Fin n → Vec R U p) (t : Fin m → Vec R U p)
    (h : V ≤ U) (a : Vec R V (n+m)) :
    mix (Fin.append s t) h a =
    mix s h (fun i => a (Fin.castAdd m i)) +
    mix t h (fun i => a (Fin.natAdd n i)) := by
  change (∑ i, a i • restrictTuple R h (Fin.append s t i)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

lemma mixShrink (s : Fin n → Vec R U m) (h : V ≤ U) (k : W ≤ V) (a : Vec R W n) :
    mix (fun i => restrictTuple R h (s i)) k a = mix s (k.trans h) a := by
  funext i
  rw [coord,coord]
  exact shrink (F := reg R) (fun j => s j i) h k a

lemma first (s : Fin p → Vec R U (n+m)) (h : V ≤ U) (a : Vec R V p) :
    mix (fun j i => s j (Fin.castAdd m i)) h a =
      fun i : Fin n => mix s h a (Fin.castAdd m i) := by
  funext i
  rw [coord,coord]

end Operations

/-- Write the given sections in local generators, then append the columns of the presentation and project the solutions. -/
theorem coherentPresentation : coherentPresentationType.{u} := by
  intro X R F g fp
  refine ⟨?_,?_⟩
  · intro x
    obtain ⟨U,hx,n,s,hs,_⟩ := fp x
    exact ⟨U,hx,n,s,hs⟩
  intro U n t x hx
  obtain ⟨A,ha,m,s,hs,p,r,hr⟩ := fp x
  let V := U ⊓ A
  have h : V ≤ U := inf_le_left
  have k : V ≤ A := inf_le_right
  obtain ⟨W,l,hw,b,hb⟩ := express hs (fun i => restrict F h (t i)) k x ⟨hx,ha⟩
  let d := fun i => (r i).val
  let e := fun i => restrictTuple R (l.trans k) (d i)
  let z := Fin.append b e
  obtain ⟨D,f,hd,q,w,hw',gen⟩ := simultaneous g z Finset.univ x hw
  have eq (T : Opens X) (j : T ≤ W) (a : Vec R T n) :
      familyMap F s (j.trans (l.trans k)) (mix b j a) =
      familyMap F t (j.trans (l.trans h)) a := by
    change familyMap F s _ (∑ i, a i • restrictTuple R j (b i)) = _
    rw [← comb s (l.trans k) j b,funext hb,shrink,shrink]
  have sound (i : Fin q) :
      familyMap F t (f.trans (l.trans h)) (fun j => w i (Fin.castAdd p j)) = 0 := by
    have zero : mix z f (w i) = 0 := funext fun j => hw' i j (Finset.mem_univ _)
    unfold z e at zero
    rw [splitMix,mixShrink] at zero
    rw [← eq D f,eq_neg_of_add_eq_zero_left zero,map_neg]
    have rel (i : Fin p) : familyMap F s le_rfl (d i) = 0 := (r i).property
    let a := fun j => w i (Fin.natAdd n j)
    change -(familyMap F s _ (∑ j, a j • restrictTuple R (f.trans (l.trans k)) (d j))) = 0
    rw [← comb s le_rfl (f.trans (l.trans k)) d a]
    change -(∑ j, a j • restrict F (f.trans (l.trans k)) (familyMap F s le_rfl (d j))) = 0
    simp only [rel,rz,smul_zero,Finset.sum_const_zero,neg_zero]
  refine ⟨D,f.trans (l.trans h),hd,q,fun i => ⟨_,sound i⟩,?_⟩
  intro T j a y hy
  have rel : familyMap F s ((j.trans f).trans (l.trans k)) (mix b (j.trans f) a.val) = 0 :=
    (eq T (j.trans f) a.val).trans a.property
  obtain ⟨E,o,he,c,hc⟩ := hr T ((j.trans f).trans (l.trans k)) ⟨_,rel⟩ y hy
  change mix d (o.trans ((j.trans f).trans (l.trans k))) c =
    restrictTuple R o (mix b (j.trans f) a.val) at hc
  let v := Fin.append (restrictTuple R o a.val) (-c)
  have zero : mix z ((o.trans j).trans f) v = 0 := by
    unfold z e v
    rw [splitMix,mixShrink]
    simp only [Fin.append_left,Fin.append_right,map_neg,hc,mixRes,add_neg_cancel]
  obtain ⟨L,i,hi,u,hu⟩ := gen E (o.trans j) v (fun j _ => congrFun zero j) y he
  refine ⟨L,i.trans o,hi,u,?_⟩
  change mix (fun j z => w j (Fin.castAdd p z)) (i.trans (o.trans j)) u = _
  rw [first w,hu,← rt a.val o i]
  funext j
  simp only [v,restrictTuple,Fin.append_left]

namespace Operations
variable {X : TopCat.{u}} {R Q : Rings X} {J : Modules R}
  {U V W T : Opens X} {n m p : ℕ}

abbrev reduce (q : R ⟶ Q) (U : Opens X) : Scalars R U →+* Scalars Q U :=
  (q.hom.app (op U)).hom

abbrev rs (R : Rings X) (h : V ≤ U) (a : Scalars R U) : Scalars R V :=
  R.obj.map (homOfLE h).op a

lemma reduceRes (q : R ⟶ Q) (h : V ≤ U) (a : Scalars R U) :
    reduce q V (rs R h a) = rs Q h (reduce q U a) :=
  congrArg (fun f : Scalars R U ⟶ Scalars Q V => f a) (q.hom.naturality (homOfLE h).op)

lemma reduceMap (q : R ⟶ Q) (t : Vec R U n) (h : V ≤ U) (a : Vec R V n) :
    reduce q V (familyMap (reg R) t h a) =
      familyMap (reg Q) (fun i => reduce q U (t i)) h (fun i => reduce q V (a i)) := by
  change reduce q V (∑ i, a i * (rs R h (t i) : Scalars R V)) =
    ∑ i, reduce q V (a i) * (rs Q h (reduce q U (t i)) : Scalars Q V)
  simp only [map_sum,map_mul,reduceRes]

lemma reduceMix (q : R ⟶ Q) (t : Fin p → Vec R U n) (h : V ≤ U) (a : Vec R V p) :
    mix (fun i j => reduce q U (t i j)) h (fun i => reduce q V (a i)) =
      fun j => reduce q V (mix t h a j) := by
  funext j
  rw [coord,coord,reduceMap]

lemma reduceLifts (q : R ⟶ Q) (g : TopCat.Presheaf.IsLocallySurjective q.hom)
    (s : Vec Q U n) (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧ ∃ t : Vec R V n,
      ∀ i, reduce q V (t i) = rs Q h (s i) := by
  apply common hx (fun V => Scalars R V)
    (fun i V h a => reduce q V a = rs Q h (s i))
  · intro i V h a ha W k
    exact ⟨rs R k a,by rw [reduceRes,ha]; exact rr (F := reg Q) h k (s i)⟩
  · intro i
    obtain ⟨V,h,a,b⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp g U (s i) x hx
    exact ⟨V,h,b,a⟩

lemma unitGen (R : Rings X) : locallyFG (reg R) := by
  intro x
  refine ⟨⊤,trivial,1,fun _ => (1 : Scalars R ⊤),?_⟩
  intro V h t y hy
  refine ⟨V,le_rfl,hy,fun _ => t,?_⟩
  rw [rid]
  let a : Scalars R V := t
  change (∑ _ : Fin 1, a * R.obj.map (homOfLE h).op 1) = a
  simp

end Operations

/-- Append ideal generators to local representatives. Project and reduce relations, lifting coefficients locally for generation. -/
theorem coherentQuotient : coherentQuotientType.{u} := by
  intro X R Q J i q g fg hq
  refine ⟨unitGen Q,?_⟩
  intro U n s x hx
  obtain ⟨A,h,ha,t,ht⟩ := reduceLifts q hq.2.1 s x hx
  obtain ⟨B,hb,m,r,hr⟩ := fg x
  let V := A ⊓ B
  have d : V ≤ A := inf_le_left
  have e : V ≤ B := inf_le_right
  let v := fun j => restrict J e (r j)
  let w : Fin m → Sections (reg R) V := fun j => act i V (v j)
  let b : Fin n → Sections (reg R) V := restrictTuple R d t
  have eq (T : Opens X) (k : T ≤ V) (a : Vec R T n) :
      reduce q T (familyMap (reg R) b k a) =
      familyMap (reg Q) s (k.trans (d.trans h)) (fun j => reduce q T (a j)) := by
    have hb' (j) : reduce q V (b j) = rs Q (d.trans h) (s j) := by
      change reduce q V (rs R d (t j)) = _
      rw [reduceRes,ht]
      exact rr (F := reg Q) h d (s j)
    rw [reduceMap q b,funext hb']
    exact shrink (F := reg Q) s (d.trans h) k _
  obtain ⟨W,k,hw,p,z,hz⟩ := g.2 V _ (Fin.append b w) x ⟨ha,hb⟩
  let u := fun j => (z j).val
  let a : Fin p → Vec R W n := fun j l => u j (Fin.castAdd m l)
  have sound (j) : familyMap (reg Q) s (k.trans (d.trans h))
      (fun l => reduce q W (a j l)) = 0 := by
    have hj : familyMap (reg R) (Fin.append b w) k (u j) = 0 := (z j).property
    rw [pieces] at hj
    rw [← eq W k (a j)]
    apply (hq.2.2 W _).mpr
    refine ⟨-familyMap J v k (fun l => u j (Fin.natAdd n l)),?_⟩
    change act i W (-familyMap J v k _) = _
    rw [map_neg,amap]
    exact (eq_neg_of_add_eq_zero_left hj).symm
  refine ⟨W,k.trans (d.trans h),hw,p,fun j => ⟨_,sound j⟩,?_⟩
  intro T l c y hy
  obtain ⟨D,o,hd,f,hf⟩ := reduceLifts q hq.2.1 c.val y hy
  have zero : reduce q D (familyMap (reg R) b (o.trans (l.trans k)) f) = 0 := by
    rw [eq,funext hf]
    exact relations_restrict (reg Q) s (l.trans (k.trans (d.trans h))) o c.val c.property
  obtain ⟨t',ht'⟩ := (hq.2.2 D _).mp zero
  change act i D t' = familyMap (reg R) b (o.trans (l.trans k)) f at ht'
  obtain ⟨E,j,he,f',hf'⟩ := smaller hr e D (o.trans (l.trans k)) t' y hd
  let C := Fin.append (restrictTuple R j f) (-f')
  have zc : familyMap (reg R) (Fin.append b w) (j.trans (o.trans (l.trans k))) C = 0 := by
    unfold C w
    rw [joinMap,← amap i v,map_neg,hf',map_neg,nat,ht',familyMap_restrict,add_neg_cancel]
  obtain ⟨L,m',hl,γ,hγ⟩ := hz E (j.trans (o.trans l)) ⟨C,zc⟩ y he
  have pr : mix a (m'.trans (j.trans (o.trans l))) γ =
      restrictTuple R (m'.trans j) f := by
    change mix u (m'.trans (j.trans (o.trans l))) γ = restrictTuple R m' C at hγ
    unfold a
    rw [first u,hγ,← rt f j m']
    funext z
    simp only [C,restrictTuple,Fin.append_left]
  refine ⟨L,m'.trans (j.trans o),hl,fun z => reduce q L (γ z),?_⟩
  change mix (fun z l => reduce q W (a z l)) (m'.trans (j.trans (o.trans l)))
    (fun z => reduce q L (γ z)) = _
  rw [reduceMix,pr,← rt c.val o (m'.trans j)]
  funext z
  change reduce q L (rs R (m'.trans j) (f z)) =
    rs Q (m'.trans j) (rs Q o (c.val z))
  rw [reduceRes,hf]

end FourVolumes.AN05
