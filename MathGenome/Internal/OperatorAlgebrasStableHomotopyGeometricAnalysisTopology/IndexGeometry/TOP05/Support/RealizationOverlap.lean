import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealizationOverlap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableModel
import Mathlib.AlgebraicTopology.ModelCategory.Cylinder

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.RealizationOverlap
open TheoriesSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
universe u
set_option maxHeartbeats 1000000

section
variable {K : Type*} [Category* K] [ModelCategory K] [HasZeroMorphisms K]
  {A B C U V D : K} {i : A ⟶ B} {q : B ⟶ C} {l : U ⟶ V} {r : V ⟶ D}

private lemma kill (h : SmashSpec.cofiber i q) : i ≫ q = 0 := by
  obtain ⟨_,_,_,z,_,g,s⟩ := h
  rw [s.w, z.hom_ext g 0, comp_zero]

omit [HasZeroMorphisms K] in
private lemma epiQ (h : SmashSpec.cofiber i q) : Epi q := by
  obtain ⟨_,_,_,z,_,_,s⟩ := h
  exact ⟨fun _ _ e => s.hom_ext e (z.hom_ext _ _)⟩

private lemma factorQ (h : SmashSpec.cofiber i q) (b : B ⟶ V) (w : i ≫ b = 0) :
    ∃ d, q ≫ d = b := by
  obtain ⟨_,_,O,_,f,_,s⟩ := h
  have e : i ≫ b = f ≫ (0 : O ⟶ V) := by rw [w, comp_zero]
  exact ⟨s.desc _ _ e,s.inl_desc ..⟩

private lemma squareQ (h : SmashSpec.cofiber i q) :
    IsPushout i (0 : A ⟶ ⊥_ K) q 0 := by
  have := epiQ h
  refine IsPushout.mk ⟨by rw [kill h, comp_zero]⟩ ?_
  have aux (s : PushoutCocone i (0 : A ⟶ ⊥_ K)) :=
    factorQ h s.inl (s.condition.trans zero_comp)
  exact ⟨PushoutCocone.IsColimit.mk _ (fun s => (aux s).choose)
    (fun s => (aux s).choose_spec) (fun _ => initial.hom_ext _ _)
    (fun s _ e _ => (cancel_epi q).mp (e.trans (aux s).choose_spec.symm))⟩

private lemma quotientExists (i : A ⟶ B) [IsCofibrant A] [Cofibration i] :
    ∃ (X : K) (p : B ⟶ X), SmashSpec.cofiber i p :=
  ⟨_,pushout.inl i (0 : A ⟶ ⊥_ K),inferInstance,inferInstance,_,initialIsInitial,
    _,_,IsPushout.of_hasPushout _ _⟩

private lemma trivialQuotient {j : A ⟶ V} (hi : SmashSpec.cofiber i q)
    (hj : SmashSpec.cofiber j r) (f : B ⟶ V) [Cofibration f] [WeakEquivalence f]
    (e : i ≫ f = j) (d : C ⟶ D) (hd : q ≫ d = f ≫ r) : WeakEquivalence d := by
  have s : IsPushout f q r d := by
    refine IsPushout.of_left ?_ hd.symm (squareQ hi)
    rw [e,zero_comp]
    exact squareQ hj
  exact (weakEquivalence_iff _).mpr
    ((trivialCofibrations K).of_isPushout s.flip (mem_trivialCofibrations f)).2

/-- Brown factorization under A. Both inclusions become trivial cofibrations
after factoring the map from the amalgamated sum. -/
private lemma commonSource {j : A ⟶ V} (hi : SmashSpec.cofiber i q)
    (hj : SmashSpec.cofiber j r) (f : B ⟶ V) [WeakEquivalence f]
    (e : i ≫ f = j) (d : C ⟶ D) (hd : q ≫ d = f ≫ r) : WeakEquivalence d := by
  have := hi.1
  have := hi.2.1
  have := hj.2.1
  let g := pushout.desc f (𝟙 V) (e.trans (Category.comp_id j).symm)
  let t := MorphismProperty.factorizationData (cofibrations K) (trivialFibrations K) g
  let x := pushout.inl i j ≫ t.i
  let y := pushout.inr i j ≫ t.i
  have hx : x ≫ t.p = f := by simp [x,t.fac,g]
  have hy : y ≫ t.p = 𝟙 V := by simp [y,t.fac,g]
  have : WeakEquivalence x := weakEquivalence_of_postcomp_of_fac hx
  have : WeakEquivalence y := weakEquivalence_of_postcomp_of_fac hy
  have c : i ≫ x = j ≫ y := by simp only [x,y,pushout.condition_assoc]
  obtain ⟨Z,p,hp⟩ := quotientExists (j ≫ y)
  obtain ⟨s,hs⟩ := factorQ hj (y ≫ p) (by rw [← Category.assoc,kill hp])
  have := trivialQuotient hj hp y rfl s hs
  obtain ⟨z,hz⟩ := factorQ hi (x ≫ p) (by rw [← Category.assoc,c,kill hp])
  have := trivialQuotient hi hp x c z hz
  obtain ⟨m,hm⟩ := factorQ hp (t.p ≫ r) (by rw [Category.assoc,← Category.assoc y,hy,
    Category.id_comp,kill hj])
  have := epiQ hj
  have sm : s ≫ m = 𝟙 D := by
    apply (cancel_epi r).mp
    rw [← Category.assoc,hs,Category.assoc,hm,← Category.assoc,hy,Category.id_comp,Category.comp_id]
  have := weakEquivalence_of_precomp_of_fac sm
  have := epiQ hi
  have zm : z ≫ m = d := by
    apply (cancel_epi q).mp
    rw [← Category.assoc,hz,Category.assoc,hm,← Category.assoc,hx,hd]
  rw [← zm]
  infer_instance

private lemma baseChange (hi : SmashSpec.cofiber i q) (a : A ⟶ U) [IsCofibrant U] :
    ∃ p : pushout i a ⟶ C, SmashSpec.cofiber (pushout.inr i a) p ∧
      pushout.inl i a ≫ p = q := by
  have := hi.2.1
  let s := IsPushout.of_hasPushout i a
  have e : i ≫ q = a ≫ (0 : U ⟶ C) := by rw [kill hi,comp_zero]
  let p := s.desc _ _ e
  have h : pushout.inl i a ≫ p = q := s.inl_desc ..
  refine ⟨p,⟨inferInstance,inferInstance,⊥_ K,initialIsInitial,0,0,?_⟩,h⟩
  refine IsPushout.of_top ?_ ?_ s
  · rw [comp_zero,h]
    exact squareQ hi
  · rw [comp_zero]
    exact s.inr_desc ..

end

local instance : HasZeroMorphisms Sp.{u} where
  zero X Y := ⟨(show Map X Y from ⟨fun n => ⟨⟨fun _ => (Y.val.level n).point,
    continuous_const⟩,rfl⟩, fun j _ => (Y.property.based j).symm⟩)⟩
  comp_zero := by intros; rfl
  zero_comp := by
    intro X Y Z f
    apply Map.ext
    funext n
    ext x
    exact (show Map Y Z from f).level n |>.point_eq

theorem descend (P : Presentation.{u}) {A B C U V D : Sp.{u}}
    {i : A ⟶ B} {q : B ⟶ C} {l : U ⟶ V} {r : V ⟶ D}
    (hi : letI := P.model; SmashSpec.cofiber i q)
    (hl : letI := P.model; SmashSpec.cofiber l r)
    (a : A ⟶ U) (b : B ⟶ V) (w : i ≫ b = a ≫ l) :
    ∃ d : C ⟶ D, q ≫ d = b ≫ r := by
  let := P.model
  exact factorQ hi (b ≫ r) (by rw [← Category.assoc,w,Category.assoc,kill hl,comp_zero])

theorem weak (P : Presentation.{u}) {A B C U V D : Sp.{u}}
    {i : A ⟶ B} {q : B ⟶ C} {l : U ⟶ V} {r : V ⟶ D}
    (hi : letI := P.model; SmashSpec.cofiber i q)
    (hl : letI := P.model; SmashSpec.cofiber l r)
    (a : A ⟶ U) (b : B ⟶ V) (w : i ≫ b = a ≫ l)
    (d : C ⟶ D) (hd : q ≫ d = b ≫ r) (ha : orthWeak a) (hb : orthWeak b) :
    orthWeak d := by
  let := P.model
  have := hl.1
  obtain ⟨p,hp,h⟩ := baseChange hi a
  have hw : orthWeak (pushout.inl i a) := StableModel.orthProper (IsPushout.of_hasPushout i a)
    (by rw [← P.cof_eq,← cofibration_iff]; exact hi.2.1) ha
  let f := pushout.desc b l w
  have hf : pushout.inl i a ≫ f = b := pushout.inl_desc ..
  rw [← P.weak_eq,← weakEquivalence_iff] at hw hb ⊢
  have := weakEquivalence_of_precomp_of_fac hf
  apply commonSource hp hl f (pushout.inr_desc ..) d
  apply pushout.hom_ext
  · rw [← Category.assoc,h,hd,← Category.assoc,hf]
  · rw [← Category.assoc,kill hp,zero_comp,← Category.assoc,
      show pushout.inr i a ≫ f = l from pushout.inr_desc ..,kill hl]

theorem lift (P : Presentation.{u}) {A B C U V D : Sp.{u}}
    {i : A ⟶ B} {q : B ⟶ C} {l : U ⟶ V} {r : V ⟶ D}
    (hi : letI := P.model; SmashSpec.cofiber i q)
    (hl : letI := P.model; SmashSpec.cofiber l r)
    {T S : Sp.{u}} (j : T ⟶ S) (u : U ⟶ T) (v : V ⟶ S)
    (hu : letI := P.model; trivialFibrations Sp u)
    (hv : letI := P.model; trivialFibrations Sp v)
    (e : l ≫ v = u ≫ j)
    (h : A ⟶ T) (k : B ⟶ S) (w : i ≫ k = h ≫ j) :
    ∃ (a : A ⟶ U) (b : B ⟶ V), i ≫ b = a ≫ l ∧ a ≫ u = h ∧ b ≫ v = k := by
  let := P.model
  have := hi.1
  have := hi.2.1
  have := (fibration_iff _).mpr hu.1
  have := (weakEquivalence_iff _).mpr hu.2
  have := (fibration_iff _).mpr hv.1
  have := (weakEquivalence_iff _).mpr hv.2
  let s : CommSq (initial.to U) (initial.to A) u h := ⟨initial.hom_ext _ _⟩
  let t : CommSq (s.lift ≫ l) i v k :=
    ⟨by rw [Category.assoc,e,← Category.assoc,s.fac_right,w]⟩
  exact ⟨s.lift,t.lift,t.fac_left,s.fac_right,t.fac_right⟩

/-- Extend the prescribed endpoints first across a cylinder on A, then
across the pushout of that cylinder along the two copies of i. -/
private lemma arrowCylinder {K : Type*} [Category* K] [ModelCategory K]
    {A B U V T S : K} (i : A ⟶ B) [IsCofibrant A] [Cofibration i]
    (l : U ⟶ V) (j : T ⟶ S) (u : U ⟶ T) (v : V ⟶ S)
    [Fibration u] [WeakEquivalence u] [Fibration v] [WeakEquivalence v]
    (e : l ≫ v = u ≫ j)
    (a : A ⟶ U) (b : B ⟶ V) (w : i ≫ b = a ≫ l)
    (a' : A ⟶ U) (b' : B ⟶ V) (w' : i ≫ b' = a' ≫ l)
    (ea : a ≫ u = a' ≫ u) (eb : b ≫ v = b' ≫ v) :
    ∃ (X Y : K) (k : X ⟶ Y) (p : X ⟶ A) (s : Y ⟶ B)
      (x : X ⟶ U) (y : Y ⟶ V) (m n : A ⟶ X) (g h : B ⟶ Y),
      IsCofibrant X ∧ Cofibration k ∧ WeakEquivalence p ∧ WeakEquivalence s ∧
      k ≫ s = p ≫ i ∧ k ≫ y = x ≫ l ∧ i ≫ g = m ≫ k ∧ i ≫ h = n ≫ k ∧
      g ≫ s = 𝟙 B ∧ h ≫ s = 𝟙 B ∧ g ≫ y = b ∧ h ≫ y = b' := by
  obtain ⟨R,hR⟩ := Cylinder.exists_very_good A
  let L : CommSq (coprod.desc a a') R.i u (R.π ≫ a ≫ u) :=
    ⟨by apply coprod.hom_ext <;> simp [ea]⟩
  let f := coprod.map i i
  let c := coprod.desc (𝟙 B) (𝟙 B)
  have ec : f ≫ c = R.i ≫ R.π ≫ i := by apply coprod.hom_ext <;> simp [f,c]
  let d := MorphismProperty.factorizationData (cofibrations K) (trivialFibrations K)
    (pushout.desc c (R.π ≫ i) ec)
  have ey : f ≫ coprod.desc b b' = R.i ≫ L.lift ≫ l := by
    rw [← Category.assoc,L.fac_left]
    apply coprod.hom_ext <;> simp [f,w,w']
  let z := pushout.desc (coprod.desc b b') (L.lift ≫ l) ey
  let H : CommSq z d.i v (d.p ≫ b ≫ v) := by
    constructor
    rw [← Category.assoc,d.fac]
    apply pushout.hom_ext
    · simp only [z,pushout.inl_desc_assoc]
      apply coprod.hom_ext <;> simp [c,eb]
    · simp only [z,pushout.inr_desc_assoc,Category.assoc,e,L.fac_right_assoc,
        ← Category.assoc i b,w]
  let k := pushout.inr f R.i ≫ d.i
  let t := pushout.inl f R.i ≫ d.i
  have ht : f ≫ t = R.i ≫ k := pushout.condition_assoc d.i
  have ts : t ≫ d.p = c := by unfold t; rw [Category.assoc,d.fac,pushout.inl_desc]
  have ty : t ≫ H.lift = coprod.desc b b' := by
    unfold t
    rw [Category.assoc,H.fac_left]
    exact pushout.inl_desc ..
  have : Cofibration f := by unfold f; infer_instance
  refine ⟨_,_,k,R.π,d.p,L.lift,H.lift,R.i₀,R.i₁,coprod.inl ≫ t,coprod.inr ≫ t,
    inferInstance,?_,inferInstance,inferInstance,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold k
    infer_instance
  · unfold k
    rw [Category.assoc,d.fac,pushout.inr_desc]
  · unfold k
    rw [Category.assoc,H.fac_left]
    exact pushout.inr_desc ..
  · simpa [f] using congrArg (coprod.inl ≫ ·) ht
  · simpa [f] using congrArg (coprod.inr ≫ ·) ht
  · simp [ts,c]
  · simp [ts,c]
  · simp [ty]
  · simp [ty]

theorem agree (P : Presentation.{u}) {A B C U V D : Sp.{u}}
    {i : A ⟶ B} {q : B ⟶ C} {l : U ⟶ V} {r : V ⟶ D}
    (hi : letI := P.model; SmashSpec.cofiber i q)
    (hl : letI := P.model; SmashSpec.cofiber l r)
    {T S : Sp.{u}} (j : T ⟶ S) (u : U ⟶ T) (v : V ⟶ S)
    (hu : letI := P.model; trivialFibrations Sp u)
    (hv : letI := P.model; trivialFibrations Sp v)
    (e : l ≫ v = u ≫ j)
    (a : A ⟶ U) (b : B ⟶ V) (w : i ≫ b = a ≫ l)
    (a' : A ⟶ U) (b' : B ⟶ V) (w' : i ≫ b' = a' ≫ l)
    (ea : a ≫ u = a' ≫ u) (eb : b ≫ v = b' ≫ v)
    (d d' : C ⟶ D) (hd : q ≫ d = b ≫ r) (hd' : q ≫ d' = b' ≫ r) :
    orthQ.map d = orthQ.map d' := by
  let := P.model
  have := hi.1
  have := hi.2.1
  have := (fibration_iff _).mpr hu.1
  have := (weakEquivalence_iff _).mpr hu.2
  have := (fibration_iff _).mpr hv.1
  have := (weakEquivalence_iff _).mpr hv.2
  obtain ⟨X,Y,k,p,s,x,y,m,n,g,h,hX,hk,wp,ws,ks,ky,ig,ih,gs,hs,gy,hy⟩ :=
    arrowCylinder i l j u v e a b w a' b' w' ea eb
  obtain ⟨Z,t,ht⟩ := quotientExists k
  obtain ⟨π,hπ⟩ := descend P ht hi p s ks
  obtain ⟨z,hz⟩ := descend P ht hl x y ky
  obtain ⟨G,hG⟩ := descend P hi ht m g ig
  obtain ⟨H,hH⟩ := descend P hi ht n h ih
  rw [weakEquivalence_iff,P.weak_eq] at wp ws
  have invπ : IsIso (orthQ.map π) :=
    Localization.inverts orthQ orthWeak π (weak P ht hi p s ks π hπ wp ws)
  have := epiQ hi
  have same : orthQ.map G = orthQ.map H := by
    apply (cancel_mono (orthQ.map π)).mp
    rw [← Functor.map_comp,← Functor.map_comp]
    apply congrArg (fun f : C ⟶ C => orthQ.map f)
    apply (cancel_epi q).mp
    rw [← Category.assoc,hG,Category.assoc,hπ,← Category.assoc,gs,
      ← Category.assoc q H,hH,Category.assoc,hπ,← Category.assoc h,hs]
  have gd : G ≫ z = d := by
    apply (cancel_epi q).mp
    rw [← Category.assoc,hG,Category.assoc,hz,← Category.assoc,gy,hd]
  have hd₂ : H ≫ z = d' := by
    apply (cancel_epi q).mp
    rw [← Category.assoc,hH,Category.assoc,hz,← Category.assoc,hy,hd']
  rw [← gd,← hd₂,Functor.map_comp,Functor.map_comp,same]

end IndexGeometry.TOP05.RealizationOverlap
