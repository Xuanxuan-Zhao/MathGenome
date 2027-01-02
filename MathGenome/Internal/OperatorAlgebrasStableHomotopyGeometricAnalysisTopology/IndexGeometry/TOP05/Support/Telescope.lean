import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Telescope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Compactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open HomotopicalAlgebra MonoidalCategory
universe u
namespace IndexGeometry.TOP05.Telescope
open TriangleSpec CompactSpec TelescopeSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable [p : Preadditive H.{u}] {D : J.{u} ⥤ H.{u}}

lemma natural {C : Type*} [Category* C] {F G : J.{u} ⥤ C}
    (a : ∀ i, F.obj i ⟶ G.obj i)
    (h : ∀ i, F.map (step i) ≫ a (next i) = a i ≫ G.map (step i))
    {i k : J.{u}} (f : i ⟶ k) : F.map f ≫ a k = a i ≫ G.map f := by
  have l : i.down ≤ k.down := (show i ≤ k from leOfHom f)
  obtain ⟨i⟩ := i
  obtain ⟨k⟩ := k
  change i ≤ k at l
  induction k, l using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim f (𝟙 _),F.map_id,G.map_id,Category.id_comp,Category.comp_id]
  | succ k hk ih =>
    let g : (⟨i⟩ : J.{u}) ⟶ ⟨k⟩ := homOfLE hk
    erw [Subsingleton.elim f (g ≫ step ⟨k⟩), F.map_comp,G.map_comp,Category.assoc,h,
      ← Category.assoc,ih g,Category.assoc]

def moveWedge {X Y : H.{u}} {a : ∀ i, D.obj i ⟶ X}
    (ha : IsColimit (Cofan.mk _ a)) (e : X ≅ Y) :
    IsColimit (Cofan.mk _ (fun i => a i ≫ e.hom)) :=
  IsColimit.ofIsoColimit ha (Cofan.ext e (fun _ => rfl))

theorem existence : TelescopeSpec.existence.{u} := by
  intro D
  choose E he using fun i => (Localization.Construction.objEquiv
    convenientStableEquivalence).surjective (D.obj i)
  obtain ⟨C,_,_,_,a,_,⟨ha⟩⟩ := Compactness.derivedWedge E
  let W := L.obj (convenientWedge C)
  have hw : ∃ b : ∀ i, D.obj i ⟶ W, Nonempty (IsColimit (Cofan.mk _ b)) := by
    rw [← show (fun i => L.obj (E i)) = D.obj from funext he]
    exact ⟨a,⟨ha⟩⟩
  obtain ⟨b,⟨hb⟩⟩ := hw
  let d := fun i => b i - D.map (step i) ≫ b (next i)
  obtain ⟨X,Y,f,s,t,hf⟩ := Triangles.strictRepresentative (Cofan.IsColimit.desc hb d)
  let g := L.map (convenientCofiberInclusion f)
  have z : L.map f ≫ g = 0 := ((Triangles.exactness p f).1 _).1 g |>.mpr ⟨𝟙 _,Category.comp_id _⟩
  let u := fun i => b i ≫ s.inv
  let v := fun i => b i ≫ t.hom
  have r (i) : u i ≫ L.map f = v i - D.map (step i) ≫ v (next i) := by
    unfold u v
    rw [hf,Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc]
    have e : b i ≫ Cofan.IsColimit.desc hb d = d i := Cofan.IsColimit.fac hb d i
    rw [e]
    simp [d,Preadditive.sub_comp]
  let w := fun i => v i ≫ g
  have l (i) : D.map (step i) ≫ w (next i) = w i := by
    have h := congrArg (· ≫ g) (r i)
    rw [Category.assoc,z,comp_zero,Preadditive.sub_comp,Category.assoc (D.map _)] at h
    exact (sub_eq_zero.mp h.symm).symm
  let c : Cocone D := ⟨_,⟨w,fun _ _ j => natural (G := (Functor.const _).obj _) w
    (fun i => (l i).trans (Category.comp_id _).symm) j⟩⟩
  exact ⟨c,X,Y,f,u,v,Iso.refl _,⟨moveWedge (D := D) hb s.symm⟩,
    ⟨moveWedge (D := D) hb t⟩,r,fun i => by simp [c,w,g]⟩

section
variable {X Y A : H.{u}} {a : ∀ i, D.obj i ⟶ X} {b : ∀ i, D.obj i ⟶ Y}

def solve (a : ∀ i, D.obj i ⟶ X) (n : ℕ) (i : J.{u}) : D.obj i ⟶ X :=
  if h : i.down < n then a i + D.map (step i) ≫ solve a n (next i) else 0
termination_by n - i.down
decreasing_by simp [next]; omega

lemma finiteSolve (a : ∀ i, D.obj i ⟶ X) (n : ℕ) :
    ∃ g : ∀ i, D.obj i ⟶ X, ∀ i : J, i.down < n →
      g i - D.map (step i) ≫ g (next i) = a i := by
  exact ⟨solve (D := D) a n, fun i h => by rw [solve,dite_eq_left h,add_sub_cancel_right]⟩

lemma compactMono (ha : IsColimit (Cofan.mk _ a)) (hb : IsColimit (Cofan.mk _ b))
    (f : X ⟶ Y) (hf : ∀ i, a i ≫ f = b i - D.map (step i) ≫ b (next i))
    (hA : Compact A) (x : A ⟶ X) (hx : x ≫ f = 0) : x = 0 := by
  obtain ⟨s,hs⟩ := hA _ ha x
  obtain ⟨g,hg⟩ := finiteSolve (D := D) a (s.sup ULift.down + 1)
  let r := Cofan.IsColimit.desc hb g
  have hr (i) : b i ≫ r = g i := Cofan.IsColimit.fac hb g i
  have e := hs (𝟙 X) (f ≫ r) (by
    intro i hi
    change a i ≫ _ = a i ≫ _
    rw [Category.comp_id,← Category.assoc,hf,Preadditive.sub_comp,hr,Category.assoc,hr,
      hg i (Nat.lt_succ_of_le (Finset.le_sup hi))])
  erw [Category.comp_id,← Category.assoc,hx,zero_comp] at e; exact e

def truncate (D : J.{u} ⥤ H.{u}) (k : J.{u}) (i : J.{u}) : D.obj i ⟶ D.obj k :=
  if h : i ≤ k then D.map (homOfLE h) else 0

lemma truncateStep {i k : J.{u}} (h : i.down < k.down) :
    truncate D k i = D.map (step i) ≫ truncate D k (next i) := by
  rw [truncate,truncate,dite_eq_left (show i ≤ k from h.le),
    dite_eq_left (show next i ≤ k from h),← D.map_comp]
  rfl
end

lemma additiveEquiv (S : H.{u} ≌ H.{u}) : S.functor.Additive := by
  let : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  have : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  exact Functor.additive_of_preserves_binary_products _

theorem compactMaps : TelescopeSpec.compactMaps.{u} := by
  intro D c h A hA
  obtain ⟨X,Y,f,a,b,t,⟨ha⟩,⟨hb⟩,hf,ht⟩ := h
  let g := L.map (convenientCofiberInclusion f)
  obtain ⟨e₁,e₂,e₃⟩ := Triangles.exactness p f
  constructor
  · intro x
    let d := L.map (convenientBoundary f)
    let y := x ≫ t.inv
    have hz : (y ≫ d) ≫ L.map (convenientSuspendedMap f) = 0 :=
      ((e₃ A).2 _).mpr ⟨y,rfl⟩
    obtain ⟨S,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{u}
    have := additiveEquiv S
    have ha' := isColimitCofanMkObjOfIsColimit S.functor D.obj a ha
    have hb' := isColimitCofanMkObjOfIsColimit S.functor D.obj b hb
    have hz' : ((y ≫ d) ≫ α.hom.app X) ≫ S.functor.map (L.map f) = 0 := by
      rw [Category.assoc,show α.hom.app X ≫ S.functor.map (L.map f) =
        L.map (convenientSuspendedMap f) ≫ α.hom.app Y from (α.hom.naturality f).symm,
        ← Category.assoc,hz,zero_comp]
    have z := compactMono (D := D ⋙ S.functor) ha' hb' (S.functor.map (L.map f))
      (fun i => by simp only [Functor.comp_map,← Functor.map_comp,hf,Functor.map_sub]) hA _ hz'
    have zy : y ≫ d = 0 := (cancel_mono (α.hom.app X)).mp (by rw [z,zero_comp])
    obtain ⟨v,hv⟩ := ((e₂ A).2 y).mp zy
    change v ≫ g = y at hv
    obtain ⟨s,hs⟩ := hA _ hb v
    let k : J.{u} := ⟨s.sup ULift.down⟩
    let r := Cofan.IsColimit.desc hb (truncate D k)
    refine ⟨k,v ≫ r,?_⟩
    have e := hs (r ≫ c.ι.app k) (g ≫ t.hom) (by
      intro i hi
      have h : i ≤ k := Finset.le_sup (f := ULift.down) hi
      have hr : b i ≫ r = truncate D k i := Cofan.IsColimit.fac hb _ i
      change b i ≫ _ = b i ≫ _
      rw [← Category.assoc,hr,truncate,dite_eq_left h,c.w,ht])
    rw [Category.assoc,e,← Category.assoc,hv]
    simp [y]
  · intro i x hx
    have z : (x ≫ b i) ≫ g = 0 := by
      apply (cancel_mono t.hom).mp
      rw [Category.assoc,Category.assoc,ht,hx,zero_comp]
    obtain ⟨v,hv⟩ := ((e₁ A).2 _).mp z
    change v ≫ L.map f = x ≫ b i at hv
    obtain ⟨s,hs⟩ := hA _ ha v
    let k : J.{u} := ⟨max i.down (s.sup ULift.down + 1)⟩
    have hi : i ≤ k := le_max_left _ _
    let r := Cofan.IsColimit.desc hb (truncate D k)
    have hr (j) : b j ≫ r = truncate D k j := Cofan.IsColimit.fac hb _ j
    have e := hs (L.map f ≫ r) 0 (by
      intro j hj
      have l : j.down < k.down := le_trans (Nat.succ_le_succ (Finset.le_sup hj)) (le_max_right _ _)
      change a j ≫ _ = a j ≫ _
      rw [← Category.assoc,hf,Preadditive.sub_comp,hr,Category.assoc,hr,
        truncateStep l,sub_self,comp_zero])
    rw [← Category.assoc,hv,Category.assoc,hr,truncate,dite_eq_left hi,comp_zero] at e
    exact ⟨k,hi,e⟩

open Triangles (P πfac)

lemma piColimit {c : Cocone D} (hc : Tel D c) (j : ℤ) :
    Nonempty (IsColimit ((P j).mapCocone c)) := by
  let A := L.obj (convenientShift j Triangles.sphereSeq.{u})
  have hA : Compact A := Compactness.sphereCompact ⟨_,j,rfl,⟨Iso.refl _⟩⟩
  obtain ⟨sur,kill⟩ := compactMaps D c hc A hA
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} j
  let B := D ⋙ P j
  let s := (P j).mapCocone c
  let r := colimit.desc B s
  have fac (i) (z : B.obj i) : r (colimit.ι B i z) = (P j).map (c.ι.app i) z :=
    ConcreteCategory.congr_hom (colimit.ι_desc s i) z
  have : IsIso r := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro z w he
      obtain ⟨i,v,ev⟩ := Concrete.colimit_exists_rep B (z-w)
      obtain ⟨a,ea⟩ := (hx (D.obj i)).2 v
      obtain ⟨b,eb⟩ := (hx (D.obj i)).2 0
      change (P j).map a x = v at ea
      change (P j).map b x = 0 at eb
      have e : a ≫ c.ι.app i = b ≫ c.ι.app i := by
        apply (hx c.pt).1
        simp only [CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply,ea,eb,map_zero]
        erw [← fac i v,ev,map_sub,he,sub_self]
      obtain ⟨k,h,hk⟩ := kill i (a-b) (by rw [Preadditive.sub_comp,e,sub_self])
      rw [Preadditive.sub_comp,sub_eq_zero] at hk
      have q := congrArg (fun f => (P j).map f x) hk
      simp only [CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply,ea,eb,map_zero] at q
      change B.map (homOfLE h) v = 0 at q
      rw [← sub_eq_zero,← ev,← colimit.w B (homOfLE h),ConcreteCategory.comp_apply,q,map_zero]
    · intro z
      obtain ⟨a,rfl⟩ := (hx c.pt).2 z
      obtain ⟨i,b,rfl⟩ := sur a
      refine ⟨colimit.ι B i ((P j).map b x),?_⟩
      dsimp only
      rw [fac,CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
      rfl
  have hi : IsIso ((colimit.isColimit B).desc s) := this
  exact ⟨IsColimit.ofPointIso (t := s) (colimit.isColimit B)⟩

theorem homotopy : TelescopeSpec.homotopy.{u} :=
  fun j => ⟨P j,⟨πfac j⟩,fun _ _ h => piColimit h j⟩

lemma factor {c : Cocone D} (hc : Tel D c) {Z : H.{u}}
    (x : ∀ i, D.obj i ⟶ Z) (h : ∀ i, x i = D.map (step i) ≫ x (next i)) :
    ∃ y : c.pt ⟶ Z, ∀ i, c.ι.app i ≫ y = x i := by
  obtain ⟨X,Y,f,a,b,t,⟨ha⟩,⟨hb⟩,hf,ht⟩ := hc
  let r := Cofan.IsColimit.desc hb x
  have hr (i) : b i ≫ r = x i := Cofan.IsColimit.fac hb x i
  have hz : L.map f ≫ r = 0 := by
    apply Cofan.IsColimit.hom_ext ha
    intro i
    change a i ≫ _ = a i ≫ _
    rw [← Category.assoc,hf,Preadditive.sub_comp,hr,Category.assoc,hr,← h,sub_self,comp_zero]
  obtain ⟨y,hy⟩ := (((Triangles.exactness p f).1 Z).1 r).mp hz
  change L.map (convenientCofiberInclusion f) ≫ y = r at hy
  refine ⟨t.inv ≫ y,fun i => ?_⟩
  rw [← ht,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,hy,hr]

lemma quotientExact {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ U) (g : U →+ V) (h : V →+ W) (a : Function.Exact f g) (b : Function.Exact g h) :
    ∃ l : U ⧸ f.range →+ V, Function.Injective l ∧ Function.Exact l h := by
  have e : f.range = g.ker := by ext x; exact (a x).symm
  rw [e]
  refine ⟨QuotientAddGroup.kerLift g,QuotientAddGroup.kerLift_injective g,fun x => ?_⟩
  rw [b x]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨QuotientAddGroup.mk y,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨z,rfl⟩

lemma deltaSurj (E : H.{u})
    (h : ∀ i, Function.Surjective (fun x : D.obj (next i) ⟶ E => D.map (step i) ≫ x)) :
    Function.Surjective (delta D E) := by
  intro x
  choose r hr using h
  let a : ∀ n : ℕ, D.obj ⟨n⟩ ⟶ E := Nat.rec 0 (fun n y => r ⟨n⟩ (y - x ⟨n⟩))
  refine ⟨fun i => a i.down,?_⟩
  funext i
  change a i.down - D.map (step i) ≫ r i (a i.down - x i) = x i
  dsimp only at hr
  rw [hr,sub_sub_cancel]

def outEquiv (S : H.{u} ≌ H.{u}) (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)
    {X : ConvenientSpectrum.{u}} {a : ∀ i, D.obj i ⟶ L.obj X}
    (ha : IsColimit (Cofan.mk _ a)) (E : H.{u}) :
    (∀ i, D.obj i ⟶ E) ≃+ (L.obj (convenientSuspension X) ⟶ S.functor.obj E) := by
  have := additiveEquiv S
  let g : (∀ i, D.obj i ⟶ E) →+ (L.obj X ⟶ E) := {
    toFun := Cofan.IsColimit.desc ha
    map_zero' := by apply Cofan.IsColimit.hom_ext ha; intro i; rw [Cofan.IsColimit.fac,comp_zero]; rfl
    map_add' := by
      intro x y
      apply Cofan.IsColimit.hom_ext ha
      intro i
      rw [Preadditive.comp_add,Cofan.IsColimit.fac,Cofan.IsColimit.fac,Cofan.IsColimit.fac]; rfl }
  have hg (x) (i) : a i ≫ g x = x i := Cofan.IsColimit.fac ha _ i
  let u : (L.obj X ⟶ E) →+ (L.obj (convenientSuspension X) ⟶ S.functor.obj E) :=
    AddMonoidHom.mk' (fun y => α.hom.app X ≫ S.functor.map y)
      (fun y z => by rw [S.functor.map_add,Preadditive.comp_add])
  refine AddEquiv.ofBijective (u.comp g) ?_
  change Function.Bijective (⇑u ∘ ⇑g)
  apply Function.Bijective.comp
  · constructor
    · intro x y h
      exact S.functor.map_injective ((cancel_epi (α.hom.app X)).mp h)
    · intro z
      obtain ⟨y,hy⟩ := S.functor.map_surjective (α.inv.app X ≫ z)
      exact ⟨y,by change α.hom.app X ≫ S.functor.map y = z; rw [hy]; simp⟩
  · exact ⟨fun x y h => funext fun i => by rw [← hg x,← hg y,h],
      fun z => ⟨fun i => a i ≫ z,by apply Cofan.IsColimit.hom_ext ha; intro i; exact hg _ i⟩⟩

theorem milnor : TelescopeSpec.milnor.{u} := by
  intro S h D c hc E
  obtain ⟨α⟩ := h
  have sur : Function.Surjective (TelescopeSpec.restrict D c (S.functor.obj E)) := by
    intro x
    obtain ⟨y,hy⟩ := factor hc x.val (fun i => sub_eq_zero.mp
      (congrFun (AddMonoidHom.mem_ker.mp x.property) i))
    exact ⟨y,Subtype.ext (funext hy)⟩
  obtain ⟨X,Y,f,a,b,t,⟨ha⟩,⟨hb⟩,hf,ht⟩ := hc
  let U := outEquiv (D := D) S α ha E
  let V := outEquiv (D := D) S α hb E
  let g := L.map (convenientCofiberInclusion f)
  let d := L.map (convenientBoundary f)
  let l := (Preadditive.leftComp (S.functor.obj E) (t.inv ≫ d)).comp U.toAddMonoidHom
  obtain ⟨_,e₂,e₃⟩ := Triangles.exactness p f
  have comm (x) : U (delta D E x) = L.map (convenientSuspendedMap f) ≫ V x := by
    change α.hom.app X ≫ S.functor.map (Cofan.IsColimit.desc ha (delta D E x)) =
      (suspensionFunctor ⋙ L).map f ≫ α.hom.app Y ≫ S.functor.map (Cofan.IsColimit.desc hb x)
    rw [← Category.assoc,α.hom.naturality,Category.assoc]
    change _ = _ ≫ S.functor.map (L.map f) ≫ _
    rw [← S.functor.map_comp]
    congr 2
    apply Cofan.IsColimit.hom_ext ha
    intro i
    rw [Cofan.IsColimit.fac]
    have h (k) : b k ≫ Cofan.IsColimit.desc hb x = x k := Cofan.IsColimit.fac hb x k
    change _ = a i ≫ _
    rw [← Category.assoc,hf,Preadditive.sub_comp,h,Category.assoc,h]
    rfl
  have first : Function.Exact (delta D E) l := by
    intro x
    change (t.inv ≫ d) ≫ U x = 0 ↔ _
    rw [Category.assoc,← cancel_epi t.hom,Iso.hom_inv_id_assoc,comp_zero]
    rw [show d ≫ U x = 0 ↔ _ from (e₃ (S.functor.obj E)).1 (U x)]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := V.surjective y
      exact ⟨z,U.injective ((comm z).trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨V y,(comm y).symm⟩
  have second : Function.Exact l (TelescopeSpec.restrict D c (S.functor.obj E)) := by
    intro x
    have eq : TelescopeSpec.restrict D c (S.functor.obj E) x = 0 ↔ g ≫ t.hom ≫ x = 0 := by
      constructor
      · intro h
        apply Cofan.IsColimit.hom_ext hb
        intro i
        change b i ≫ _ = b i ≫ _
        rw [← Category.assoc g,← Category.assoc,ht,comp_zero]
        exact congrFun (congrArg Subtype.val h) i
      · intro h
        apply Subtype.ext
        funext i
        change c.ι.app i ≫ x = 0
        rw [← ht,Category.assoc,Category.assoc,h,comp_zero]
    rw [eq,show g ≫ t.hom ≫ x = 0 ↔ _ from (e₂ (S.functor.obj E)).1 (t.hom ≫ x)]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := U.surjective y
      change d ≫ U z = _ at hy
      exact ⟨z,by change (t.inv ≫ d) ≫ U z = x; rw [Category.assoc,hy,Iso.inv_hom_id_assoc]⟩
    · rintro ⟨y,rfl⟩
      exact ⟨U y,by change d ≫ U y = t.hom ≫ (t.inv ≫ d) ≫ U y; simp⟩
  obtain ⟨m,hm,em⟩ := quotientExact _ _ _ first second
  exact ⟨m,hm,em,sur,deltaSurj E⟩

lemma detect {X Y : H.{u}} (f : X ⟶ Y) (h : ∀ j, IsIso ((P j).map f)) : IsIso f := by
  obtain ⟨A,B,g,s,t,hg⟩ := Triangles.strictRepresentative f
  have w : convenientStableEquivalence g := by
    intro j
    have e : stablePiMap g.hom j =
        (πfac j).inv.app A ≫ (P j).map (L.map g) ≫ (πfac j).hom.app B := by
      change (Sequential.stableGroupFunctor j).map g =
        (πfac j).inv.app A ≫ (L ⋙ P j).map g ≫ _
      rw [NatTrans.naturality,Iso.inv_hom_id_app_assoc]
    rw [e,hg,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
    infer_instance
  have : IsIso (L.map g) := convenientStableEquivalence.Q_inverts _ w
  rw [show f = s.inv ≫ L.map g ≫ t.inv by simp [hg]]
  infer_instance

lemma compare {c d : Cocone D} (hc : Tel D c)
    (hd : ∀ j, Nonempty (IsColimit ((P j).mapCocone d))) :
    ∃ t : c.pt ≅ d.pt, ∀ i, c.ι.app i ≫ t.hom = d.ι.app i := by
  obtain ⟨f,hf⟩ := factor hc d.ι.app (fun i => (d.w (step i)).symm)
  have : IsIso f := by
    apply detect
    intro j
    obtain ⟨a⟩ := piColimit hc j
    obtain ⟨b⟩ := hd j
    have e : (P j).map f = (a.coconePointUniqueUpToIso b).hom := by
      apply a.hom_ext
      intro i
      rw [a.comp_coconePointUniqueUpToIso_hom b]
      change (P j).map (c.ι.app i) ≫ (P j).map f = (P j).map (d.ι.app i)
      rw [← CategoryTheory.Functor.map_comp,hf]
    rw [e]
    infer_instance
  exact ⟨asIso f,hf⟩

lemma ofPi {c : Cocone D} (hc : ∀ j, Nonempty (IsColimit ((P j).mapCocone c))) : Tel D c := by
  obtain ⟨d,hd⟩ := existence D
  obtain ⟨v,hv⟩ := compare hd hc
  obtain ⟨X,Y,f,a,b,t,ha,hb,hf,ht⟩ := hd
  exact ⟨X,Y,f,a,b,t ≪≫ v,ha,hb,hf,fun i => by simp only [Iso.trans_hom,← Category.assoc,
    ← hv,← ht]⟩

theorem unions : TelescopeSpec.unions.{u} := by
  intro F c h
  apply ofPi
  intro j
  have hi := StableCones.unionComparison F c h j
  let s := (Sequential.stableGroupFunctor j).mapCocone c
  have : IsIso ((colimit.isColimit _).desc s) := hi
  exact ⟨IsColimit.mapCoconeEquiv (πfac j).symm (c := c)
    (IsColimit.ofPointIso (t := s) (colimit.isColimit _))⟩

open OrthogonalComparison ConvolutionSpec LevelSpec LevelModel
open OrthogonalSpec (restriction)
section
variable {F : J.{u} ⥤ Sp.{u}}

local instance : NoMaxOrder J.{u} := ⟨fun i => ⟨next i,Nat.lt_succ_self _⟩⟩

local instance : SuccOrder J.{u} where
  succ := next
  le_succ i := Nat.le_succ _
  max_of_succ_le {i} h := (Nat.not_succ_le_self i.down h).elim
  succ_le_of_lt h := h

lemma inclusions {c : Cocone F} (hc : IsColimit c)
    (h : ∀ i, cof orth (F.map (step i))) (i : J.{u}) : cof orth (c.ι.app i) := by
  have : F.IsWellOrderContinuous :=
    by
      constructor
      rintro ⟨_ | k⟩ hj
      · exact (hj.ne_bot rfl).elim
      · exact (hj.succ_ne ⟨k⟩ rfl).elim
  let t : (fib orth ⊓ weak orth).llp.TransfiniteCompositionOfShape J (c.ι.app ⊥) :=
    { F := F
      isoBot := Iso.refl _
      incl := c.ι
      isColimit := hc
      fac := Category.id_comp _
      map_mem := fun j _ => h j }
  exact t.mem_incl_app i

lemma orthUnion (h : ∀ i, cof orth (F.map (step i))) (n : ℕ) :
    Nonempty (StableConesSpec.CellUnion (restriction.mapCocone (orthFinal F).s) n) := by
  classical
  let Q := orthFinal F
  let X := orth.obj Q.s.pt n
  let m := fun i => (orth.map (Q.s.ι.app i) n).hom
  have cover (x : X) : ∃ k : ℕ, x ∈ Set.range (m ⟨k⟩) := by
    rcases Q.cover n x with rfl|⟨i,y,e⟩
    · exact ⟨0,_,(orth.map (Q.s.ι.app ⟨0⟩) n).point_eq⟩
    · exact ⟨i.down,y,e⟩
  let label : X → J.{u} := fun x => ⟨Nat.find (cover x)⟩
  refine ⟨⟨fun i => cofEmbedding orthConcrete orthPowers orthTargets _
    (inclusions Q.hc h i) n,J.{u},label,?_,?_⟩⟩
  · intro i
    refine ⟨i,?_⟩
    intro x hx
    change label x = i at hx
    subst i
    exact Nat.find_spec (cover x)
  · intro s hs
    apply Q.closed n
    intro i
    let a : Set J.{u} := ULift.up '' (Set.Iic i.down)
    have ha : a.Finite := (Set.finite_Iic _).image _
    have mem (x) : m i x ∈ label ⁻¹' a :=
      ⟨_,Nat.find_min' (cover (m i x)) (show m i x ∈ Set.range (m ⟨i.down⟩) from ⟨x,rfl⟩),rfl⟩
    exact (hs a ha).preimage ((m i).continuous.subtype_mk mem)

lemma orthTel (e : orthWeak.{u}.Localization ≌ H.{u})
    (α : orthQ ⋙ e.functor ≅ restriction ⋙ L)
    (h : ∀ i, cof orth (F.map (step i))) {c : Cocone F} (hc : IsColimit c) :
    Tel _ ((orthQ ⋙ e.functor).mapCocone c) := by
  apply ofPi
  intro j
  have t := unions _ (restriction.mapCocone (orthFinal F).s) (orthUnion h)
  obtain ⟨v⟩ := piColimit t j
  let R := (restriction ⋙ L) ⋙ P j
  have w : IsColimit (R.mapCocone c) :=
    IsColimit.ofIsoColimit (show IsColimit (R.mapCocone (orthFinal F).s) from v)
      ((Cocone.functoriality F R).mapIso ((orthFinal F).hc.uniqueUpToIso hc))
  exact ⟨IsColimit.mapCoconeEquiv (CategoryTheory.Functor.isoWhiskerRight α.symm (P j)) w⟩
end

lemma transfer {B : J.{u} ⥤ H.{u}} {c : Cocone D} (h : Tel D c)
    {d : Cocone B} (e : B ≅ D) (t : c.pt ≅ d.pt)
    (w : ∀ i, e.hom.app i ≫ c.ι.app i ≫ t.hom = d.ι.app i) : Tel B d := by
  apply ofPi
  intro j
  obtain ⟨v⟩ := piColimit h j
  let a := CategoryTheory.Functor.isoWhiskerRight e (P j)
  let b := (Cocone.precompose a.hom).obj ((P j).mapCocone c)
  have hb : IsColimit b := (IsColimit.precomposeHomEquiv a _).symm v
  refine ⟨IsColimit.ofIsoColimit hb (Cocone.ext ((P j).mapIso t) ?_)⟩
  intro i
  change ((P j).map (e.hom.app i) ≫ (P j).map (c.ι.app i)) ≫ (P j).map t.hom =
    (P j).map (d.ι.app i)
  rw [Category.assoc,← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,w]

section
variable [ModelCategory Sp.{u}] [orthQ.{u}.IsLocalization (weakEquivalences _)]
abbrev CO := CofibrantObject Sp.{u}
abbrev Q := CofibrantObject.ι ⋙ orthQ.{u}

lemma cofRep (Z : orthWeak.{u}.Localization) : ∃ X : CO, Nonempty (Q.obj X ≅ Z) := by
  let := Localization.essSurj Q.{u} (weakEquivalences (CO.{u}))
  exact ⟨Q.objPreimage Z,⟨Q.objObjPreimageIso Z⟩⟩

variable (e : orthWeak.{u}.Localization ≌ H.{u})
abbrev R := Q.{u} ⋙ e.functor

lemma extend (X : CO.{u}) {Z : H.{u}} (f : (R e).obj X ⟶ Z) :
    ∃ (Y : CO) (a : X ⟶ Y) (b : (R e).obj Y ≅ Z),
      Cofibration a.hom ∧ (R e).map a ≫ b.hom = f := by
  obtain ⟨W,⟨s⟩⟩ := cofRep (e.inverse.obj Z)
  obtain ⟨B,i,_,hi⟩ := CofibrantObject.exists_bifibrant W
  have hi' := Localization.inverts orthQ (weakEquivalences Sp) _ ((weakEquivalence_iff _).mp hi)
  let t : e.functor.obj (orthQ.obj B.obj) ≅ Z :=
    e.functor.mapIso ((asIso (orthQ.map (CofibrantObject.ι.map i))).symm ≪≫ s) ≪≫ e.counitIso.app Z
  obtain ⟨g,hg⟩ := e.functor.map_surjective (f ≫ t.inv)
  obtain ⟨r,rfl⟩ := map_surjective_of_isLocalization orthQ X.obj B.obj g
  let v := MorphismProperty.factorizationData (cofibrations Sp) (trivialFibrations Sp) r
  have := isCofibrant_of_cofibration v.i
  have := Localization.inverts orthQ (weakEquivalences Sp) v.p ((weakEquivalence_iff _).mp inferInstance)
  refine ⟨CofibrantObject.mk v.Z,CofibrantObject.homMk v.i,
    e.functor.mapIso (asIso (orthQ.map v.p)) ≪≫ t,inferInstanceAs (Cofibration v.i),?_⟩
  change e.functor.map (orthQ.map v.i) ≫ e.functor.map (orthQ.map v.p) ≫ t.hom = _
  rw [← Category.assoc,← e.functor.map_comp,← orthQ.map_comp,v.fac,hg,Category.assoc,t.inv_hom_id,Category.comp_id]

lemma strictify (D : J.{u} ⥤ H.{u}) :
    ∃ F : J.{u} ⥤ CO.{u}, (∀ i, Cofibration (F.map (step i)).hom) ∧
      Nonempty (F ⋙ R e ≅ D) := by
  let Stage (i : J.{u}) := Σ X : CO.{u}, (R e).obj X ≅ D.obj i
  obtain ⟨X,⟨s⟩⟩ := cofRep (e.inverse.obj (D.obj ⟨0⟩))
  let z : Stage ⟨0⟩ := ⟨X,e.functor.mapIso s ≪≫ e.counitIso.app _⟩
  have ex (i : J.{u}) (a : Stage i) :
      ∃ b : Stage (next i), ∃ g : a.1 ⟶ b.1, Cofibration g.hom ∧
        (R e).map g ≫ b.2.hom = a.2.hom ≫ D.map (step i) := by
    obtain ⟨Y,g,b,h,k⟩ := extend e a.1 (a.2.hom ≫ D.map (step i))
    exact ⟨⟨Y,b⟩,g,h,k⟩
  choose b g h k using ex
  let A : ∀ n : ℕ, Stage ⟨n⟩ := Nat.rec z (fun n a => b ⟨n⟩ a)
  let m : ∀ n, (A n).1 ⟶ (A (n+1)).1 := fun n => g ⟨n⟩ (A n)
  let down : J.{u} ⥤ ℕ := (show Monotone (ULift.down : J.{u} → ℕ) from fun _ _ h => h).functor
  let F := down ⋙ CategoryTheory.Functor.ofSequence m
  have hm (i : J.{u}) : F.map (step i) = m i.down :=
    CategoryTheory.Functor.ofSequence_map_homOfLE_succ m i.down
  refine ⟨F,fun i => by rw [hm]; exact h i (A i.down),
    ⟨NatIso.ofComponents (fun i => (A i.down).2) ?_⟩⟩
  apply natural
  intro i
  change (R e).map (F.map (step i)) ≫ _ = _
  rw [hm]
  exact k i (A i.down)
end

section
variable [ModelCategory Sp.{u}]
lemma model (hc : cofibrations Sp.{u} = cof orth)
    (F : J.{u} ⥤ CO.{u}) (h : ∀ i, Cofibration (F.map (step i)).hom) :
    ∃ c : Cocone F, Nonempty (IsColimit (CofibrantObject.ι.mapCocone c)) := by
  let G := F ⋙ CofibrantObject.ι
  let U := orthFinal G
  have k (i) : cof orth (G.map (step i)) := by
    rw [← hc]
    exact (cofibration_iff _).mp (h i)
  have t : Cofibration (U.s.ι.app ⟨0⟩) := by
    rw [cofibration_iff,hc]
    exact inclusions U.hc k _
  have : IsCofibrant (G.obj ⟨0⟩) := (F.obj ⟨0⟩).property
  have hu : IsCofibrant U.s.pt := isCofibrant_of_cofibration (U.s.ι.app ⟨0⟩)
  let c : Cocone F := {
    pt := ⟨U.s.pt,hu⟩
    ι := { app := fun i => CofibrantObject.homMk (U.s.ι.app i)
           naturality := by
             intro i j f
             apply ObjectProperty.hom_ext
             exact U.s.ι.naturality f } }
  exact ⟨c,⟨U.hc⟩⟩
end

lemma preserve {C : Type*} [Category* C] {F : J.{u} ⥤ C}
    (U V : C ⥤ H.{u}) (α : U ≅ V) (c : Cocone F)
    (h : Tel _ (V.mapCocone c)) : Tel _ (U.mapCocone c) := by
  apply ofPi
  intro j
  obtain ⟨v⟩ := piColimit h j
  exact ⟨IsColimit.mapCoconeEquiv (CategoryTheory.Functor.isoWhiskerRight α.symm (P j))
    (c := c) v⟩

lemma carry {B : J.{u} ⥤ H.{u}} {c : Cocone D} (h : Tel D c)
    {d : Cocone B} (k : Tel B d) (a : D ≅ B) (T : H.{u} ⥤ H.{u})
    (m : Tel _ (T.mapCocone d)) : Tel _ (T.mapCocone c) := by
  let b := (Cocone.precompose a.hom).obj d
  have hb : Tel D b := transfer k a (Iso.refl _) (fun i => by simp [b])
  obtain ⟨v,hv⟩ := compare hb (piColimit h)
  refine transfer m (CategoryTheory.Functor.isoWhiskerRight a T) (T.mapIso v) ?_
  intro i
  change T.map (a.hom.app i) ≫ T.map (d.ι.app i) ≫ T.map v.hom = T.map (c.ι.app i)
  rw [← T.map_comp,← T.map_comp,← Category.assoc]
  exact congrArg T.map (hv i)

set_option maxHeartbeats 2000000 in
theorem smash : TelescopeSpec.smash.{u} := by
  intro M N S C I d m hw hc B K e α Z D c h
  obtain ⟨α⟩ := α
  have loc : orthQ.{u}.IsLocalization (weakEquivalences Sp) := by rw [hw]; infer_instance
  obtain ⟨F,hF,⟨a⟩⟩ := strictify e D
  obtain ⟨s,⟨hs⟩⟩ := model hc F hF
  let T := e.inverse ⋙ tensorLeft Z ⋙ e.functor
  have tel : Tel _ ((R e).mapCocone s) := by
    apply orthTel e α (F := F ⋙ CofibrantObject.ι) (c := CofibrantObject.ι.mapCocone s) _ hs
    intro i
    rw [← hc]
    exact (cofibration_iff _).mp (hF i)
  apply carry h tel a.symm T
  obtain ⟨X,⟨x⟩⟩ := cofRep Z
  let U := tensorLeft X.obj
  let V := CofibrantObject.ι ⋙ U ⋙ orthQ ⋙ e.functor
  have v : Tel _ (V.mapCocone s) := by
    let G := F ⋙ CofibrantObject.ι ⋙ U
    have col := isColimitOfPreserves U hs
    apply orthTel e α (F := G) (c := U.mapCocone (CofibrantObject.ι.mapCocone s)) _ col
    intro i
    rw [← hc]
    have box : DerivedSmash.BoxLaw Sp.{u} := DerivedSmash.boxOfDay hw hc d m
    exact (cofibration_iff _).mp ((DerivedSmash.leftTensor box X.obj X.property _ (hF i)).1)
  apply preserve (R e ⋙ T) V _ s v
  let β : Q ⋙ e.functor ⋙ e.inverse ≅ Q :=
    CategoryTheory.Functor.isoWhiskerLeft Q e.unitIso.symm ≪≫ Q.rightUnitor
  let γ : tensorLeft Z ≅ tensorLeft (Q.obj X) := (tensoringLeft _).mapIso x.symm
  let δ : (Q ⋙ e.functor ⋙ e.inverse) ⋙ tensorLeft Z ≅ tensorLeft X ⋙ Q :=
    CategoryTheory.Functor.isoWhiskerRight β (tensorLeft Z) ≪≫
      CategoryTheory.Functor.isoWhiskerLeft Q γ ≪≫
      CategoryTheory.Functor.Monoidal.commTensorLeft Q X
  exact CategoryTheory.Functor.isoWhiskerRight δ e.functor


open Topology Set
open scoped unitInterval
open private eq_collapse isClosed_point from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private lemma collapseClosed {A : Type u} [TopologicalSpace A] (s : A → Prop)
    (h : IsClosed {x | s x}) : IsClosedMap (Quot.mk (collapseRel s)) := by
  intro t ht
  let q := Quot.mk (collapseRel s)
  apply isQuotientMap_quot_mk.isCoinducing.isClosed_preimage.mp
  by_cases e : ∃ x ∈ t, s x
  · obtain ⟨x,hx,hxs⟩ := e
    have eq : q ⁻¹' (q '' t) = t ∪ {z | s z} := by
      ext z
      constructor
      · rintro ⟨y,hy,hz⟩
        rcases (eq_collapse _ _ _).mp hz with rfl|a
        · exact Or.inl hy
        · exact Or.inr a.2
      · rintro (hz|hz)
        · exact ⟨z,hz,rfl⟩
        · exact ⟨x,hx,Quot.sound ⟨hxs,hz⟩⟩
    exact eq.symm ▸ ht.union h
  · have eq : q ⁻¹' (q '' t) = t := by
      ext z
      constructor
      · rintro ⟨y,hy,hz⟩
        rcases (eq_collapse _ _ _).mp hz with rfl|a
        · exact hy
        · exact (e ⟨y,hy,a.1⟩).elim
      · exact fun hz => ⟨z,hz,rfl⟩
    rw [show Quot.mk (collapseRel s) = q from rfl,eq]
    exact ht

lemma suspendedClosed {X Y : BasedSpace.{u}} (hy : IsCGWH Y)
    {f : BasedMap X Y} (hf : IsClosedEmbedding f.hom) :
    IsClosedEmbedding (suspMap f).hom := by
  letI := hy.1
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (suspMap f).hom.continuous
  · intro x y
    induction x using Cofiber.susInd X with | h t a =>
      induction y using Cofiber.susInd X with | h r b =>
        intro h
        change suspMk Y t (f a) = suspMk Y r (f b) at h
        rcases (eq_collapse _ _ _).mp h with h|⟨h,k⟩
        · have e := (IsClosedEmbedding.id (X := I) |>.prodMap hf).injective
          exact congrArg (fun z : I × X => suspMk X z.1 z.2) (show (t,a) = (r,b) from e h)
        · have e (z : X) (hz : f z = Y.point) : z = X.point :=
            hf.injective (hz.trans f.point_eq.symm)
          exact (suspMk_eq_point (h.imp_right (Or.imp_right (e a)))).trans
            (suspMk_eq_point (k.imp_right (Or.imp_right (e b)))).symm
  · intro s hs
    let q (A : BasedSpace.{u}) := fun z : I × A => suspMk A z.1 z.2
    have hq : IsClosedMap (q Y) :=
      collapseClosed (fun p : I × Y => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = Y.point)
        ((isClosed_eq continuous_fst continuous_const).union
          ((isClosed_eq continuous_fst continuous_const).union
          ((isClosed_point hy.2 Y.point).preimage continuous_snd)))
    have h := hq _ (((IsClosedEmbedding.id (X := I)).prodMap hf).isClosedMap _
      (hs.preimage (continuous_suspMk X)))
    have eq : q Y '' (Prod.map id f.hom '' (q X ⁻¹' s)) = (suspMap f).hom '' s := by
      ext z
      constructor
      · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
        exact ⟨q X w,hw,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        induction y using Cofiber.susInd X with | h t x =>
          exact ⟨_,⟨(t,x),hy,rfl⟩,rfl⟩
    exact eq ▸ (show IsClosed (q Y '' (Prod.map id f.hom '' (q X ⁻¹' s))) from h)

def UnionFamily {X : J.{u} → BasedSpace.{u}} {Y : BasedSpace.{u}}
    (f : ∀ i, BasedMap (X i) Y) : Prop :=
  (∀ i, IsClosedEmbedding (f i).hom) ∧
  (∀ y, ∃ i, y ∈ Set.range (f i).hom) ∧
  ∀ s : Set Y, (∀ i, IsClosed ((f i).hom ⁻¹' s)) → IsClosed s

lemma suspendFamily {X : J.{u} → BasedSpace.{u}} {Y : BasedSpace.{u}}
    {f : ∀ i, BasedMap (X i) Y} (hy : IsCGWH Y) (hf : UnionFamily f) :
    UnionFamily (fun i => suspMap (f i)) := by
  refine ⟨fun i => suspendedClosed hy (hf.1 i),?_,?_⟩
  · intro z
    induction z using Cofiber.susInd Y with | h t y =>
      obtain ⟨i,x,rfl⟩ := hf.2.1 y
      exact ⟨i,suspMk _ t x,rfl⟩
  · intro s hs
    let q : (Σ i, ↥(X i)) → Y := fun a => f a.1 a.2
    have hq : IsQuotientMap q := by
      rw [isQuotientMap_iff_isClosed]
      constructor
      · intro y
        obtain ⟨i,x,rfl⟩ := hf.2.1 y
        exact ⟨⟨i,x⟩,rfl⟩
      · intro t
        rw [isClosed_sigma_iff]
        exact ⟨fun ht i => ht.preimage (f i).hom.continuous,hf.2.2 t⟩
    apply isQuotientMap_quot_mk.isCoinducing.isClosed_preimage.mp
    let p : I × Y → Prop := fun z => suspMk Y z.1 z.2 ∉ s
    suffices Continuous p from isOpen_compl_iff.mp (continuous_Prop.mp this)
    suffices Continuous (fun z : Y × I => p (z.2,z.1)) from this.comp continuous_swap
    apply hq.continuous_lift_prod_left
    let e : ((Σ i, ↥(X i)) × I) ≃ₜ (Σ i, ↥(X i) × I) := Homeomorph.sigmaProdDistrib
    let g : (Σ i, ↥(X i) × I) → Prop := fun z => p (z.2.2,f z.1 z.2.1)
    have hg : Continuous g := by
      apply continuous_sigma
      intro i
      apply continuous_Prop.mpr
      exact ((hs i).preimage ((continuous_suspMk (X i)).comp continuous_swap)).isOpen_compl
    exact hg.comp e.continuous

lemma levels {A : J.{u} → ConvenientSpectrum.{u}} {B : ConvenientSpectrum.{u}}
    (g : ∀ i, A i ⟶ B)
    (ha : ∀ i, ∃ X : Spaces.Objects.{u}, A i = Sequential.suspensionSpectrumOf X)
    (hb : ∃ Y : Spaces.Objects.{u}, B = Sequential.suspensionSpectrumOf Y)
    (h : UnionFamily (fun i => (g i).hom.level 0)) (n : ℕ) :
    UnionFamily (fun i => (g i).hom.level n) := by
  choose X hx using ha
  have e : A = fun i => Sequential.suspensionSpectrumOf (X i) := funext hx
  subst A
  obtain ⟨Y,rfl⟩ := hb
  induction n with
  | zero => exact h
  | succ n ih =>
    have e (i) : (g i).hom.level (n+1) = suspMap ((g i).hom.level n) := by
      apply BasedMap.ext
      intro z
      induction z using Cofiber.susInd ((suspensionSpectrum (X i).val).stage n) with
      | h t x => exact (g i).hom.commute n t x
    rw [funext e]
    exact suspendFamily ((Sequential.suspensionSpectrumOf Y).property n) ih

theorem cwUnions : TelescopeSpec.cwUnions.{u} := by
  classical
  intro F c hF hc h₁ h₂ h₃
  apply unions
  intro n
  obtain ⟨emb,cover,closed⟩ := levels (A := F.obj) c.ι.app hF hc ⟨h₁,h₂,h₃⟩ n
  let m := fun i => ((c.ι.app i).hom.level n).hom
  have cov (x : c.pt.obj.stage n) : ∃ k : ℕ, x ∈ Set.range (m ⟨k⟩) := by
    obtain ⟨i,y,e⟩ := cover x
    exact ⟨i.down,y,e⟩
  let label : c.pt.obj.stage n → J.{u} := fun x => ⟨Nat.find (cov x)⟩
  refine ⟨⟨fun i => (emb i).isEmbedding,J.{u},label,?_,?_⟩⟩
  · intro i
    refine ⟨i,?_⟩
    intro x hx
    change label x = i at hx
    subst i
    exact Nat.find_spec (cov x)
  · intro s hs
    apply closed
    intro i
    let a : Set J.{u} := ULift.up '' (Set.Iic i.down)
    have ha : a.Finite := (Set.finite_Iic _).image _
    have mem (x) : m i x ∈ label ⁻¹' a :=
      ⟨_,Nat.find_min' (cov (m i x)) (show m i x ∈ Set.range (m ⟨i.down⟩) from ⟨x,rfl⟩),rfl⟩
    exact (hs a ha).preimage ((m i).continuous.subtype_mk mem)

end IndexGeometry.TOP05.Telescope
