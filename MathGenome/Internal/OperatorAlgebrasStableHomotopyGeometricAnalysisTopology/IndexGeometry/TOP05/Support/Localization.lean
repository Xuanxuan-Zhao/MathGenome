import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Localization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open HomotopicalAlgebra MonoidalCategory
open scoped nonZeroDivisors TensorProduct
universe u
namespace IndexGeometry.TOP05.DegreeLocalization
open TriangleSpec TelescopeSpec LocalizationSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {S : Submonoid ℤ}

lemma allowed (S : Submonoid ℤ) (n : ℕ) : (degree S n : ℤ) ∈ S := by
  unfold degree
  split
  · assumption
  · simp

lemma later {n : ℕ} (hn : (n : ℤ) ∈ S) (h : 1 < n) (i : ℕ) :
    ∃ k, i ≤ k ∧ n ∣ degree S k := by
  have aux (m : ℕ) : ∃ t : ℕ, m ≤ t ∧ (t : ℤ) ∈ S ∧ n ∣ t := by
    induction m with
    | zero => exact ⟨n,Nat.zero_le _,hn,dvd_refl _⟩
    | succ m ih =>
      obtain ⟨t,ht,hs,hd⟩ := ih
      by_cases e : t = 0
      · subst t
        exact ⟨n,by omega,hn,dvd_refl _⟩
      exact ⟨t*n,by nlinarith [Nat.pos_of_ne_zero e],by rw [Nat.cast_mul]; exact S.mul_mem hs hn,dvd_mul_left _ _⟩
  obtain ⟨t,ht,hs,hd⟩ := aux (i+2)
  exact ⟨t-2,by omega,by rw [degree,Nat.sub_add_cancel (by omega),ite_eq_left hs]; exact hd⟩

variable [Preadditive H.{u}] {X A Y : H.{u}}
lemma transition (S : Submonoid ℤ) (X : H.{u}) (i : J.{u}) :
    (diagram S X).map (step i) = degree S i.down • 𝟙 X :=
  Functor.ofSequence_map_homOfLE_succ (X := fun _ => X) (fun n => degree S n • 𝟙 X) _

lemma multiple (S : Submonoid ℤ) (X : H.{u}) (k : J.{u}) (h : (⟨0⟩ : J) ≤ k) :
    ∃ n : ℕ, (n : ℤ) ∈ S ∧ (diagram S X).map (homOfLE h) = n • 𝟙 X := by
  obtain ⟨k⟩ := k
  induction k with
  | zero =>
    exact ⟨1,by simp,by rw [Subsingleton.elim (homOfLE h) (𝟙 _),CategoryTheory.Functor.map_id,one_smul]; rfl⟩
  | succ k ih =>
    have l : (⟨0⟩ : J.{u}) ≤ ⟨k⟩ := Nat.zero_le _
    obtain ⟨n,hn,e⟩ := ih l
    refine ⟨n * degree S k,by rw [Nat.cast_mul]; exact S.mul_mem hn (allowed S k),?_⟩
    erw [Subsingleton.elim (homOfLE h) (homOfLE l ≫ step ⟨k⟩),Functor.map_comp,e,transition,
      Preadditive.nsmul_comp,Category.id_comp,mul_smul]

lemma pre {Y : H.{u}} (h : Local S Y) (i : J.{u}) :
    Function.Bijective (fun x : X ⟶ Y => (diagram S X).map (step i) ≫ x) := by
  have hi := h _ (allowed S i.down)
  have e : (fun x : X ⟶ Y => (diagram S X).map (step i) ≫ x) =
      (fun x : X ⟶ Y => x ≫ (degree S i.down • 𝟙 Y)) := by
    funext x
    erw [transition,Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]
  rw [e]
  exact ⟨fun _ _ h => (cancel_mono _).mp h, fun x => ⟨x ≫ inv (degree S i.down • 𝟙 Y),by dsimp only; erw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩⟩

open CompactSpec
variable {B : H.{u}} {c : Cocone (diagram S X)}

lemma divide (hc : Tel _ c) (hb : Compact B) (hz : (0 : ℤ) ∉ S)
    (n : ℕ) (hn : (n : ℤ) ∈ S) :
    Function.Bijective (fun x : B ⟶ c.pt => n • x) := by
  by_cases h : n = 1
  · subst n; simp only [one_smul]; exact Function.bijective_id
  have hn' : 1 < n := by
    have : n ≠ 0 := fun e => hz (by simpa [e] using hn)
    omega
  obtain ⟨rep,kill⟩ := Telescope.compactMaps _ _ hc B hb
  constructor
  · intro x y e
    obtain ⟨i,a,ha⟩ := rep (x-y)
    obtain ⟨j,l,hj⟩ := kill i (n • a) (by
      rw [Preadditive.nsmul_comp,ha,smul_sub,sub_eq_zero]; exact e)
    obtain ⟨k,hk,m,hm⟩ := later hn hn' j.down
    let g : j ⟶ (⟨k⟩ : J.{u}) := homOfLE hk
    rw [Preadditive.nsmul_comp] at hj
    rw [← sub_eq_zero,← ha,← c.w (homOfLE l),← c.w g,← c.w (step ⟨k⟩),
      ← Category.assoc,← Category.assoc,← Category.assoc,transition]
    erw [Preadditive.comp_nsmul,Category.comp_id,hm,mul_comm,mul_smul,
      ← Preadditive.nsmul_comp,hj,zero_comp,smul_zero,zero_comp]
  · intro x
    obtain ⟨i,a,ha⟩ := rep x
    obtain ⟨k,hk,m,hm⟩ := later hn hn' i.down
    let g : i ⟶ (⟨k⟩ : J.{u}) := homOfLE hk
    refine ⟨m • (a ≫ (diagram S X).map g ≫ c.ι.app (next ⟨k⟩)),?_⟩
    dsimp only
    rw [← ha,← c.w g,← c.w (step ⟨k⟩),transition]
    erw [Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,
      Preadditive.comp_nsmul,hm,mul_smul]

lemma localized (hc : Tel _ c) (hb : Compact B) (hz : (0 : ℤ) ∉ S)
    (hs : (-1 : ℤ) ∈ S) :
    IsLocalizedModule S (Preadditive.rightComp B (c.ι.app ⟨0⟩)).toIntLinearMap where
  map_units z := by
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun x : B ⟶ c.pt => z.val • x)
    rcases Int.natAbs_eq z.val with e | e
    · have h : (z.val.natAbs : ℤ) ∈ S := by rw [← e]; exact z.property
      rw [e]
      simp only [natCast_zsmul]
      exact divide hc hb hz _ h
    · have h : (z.val.natAbs : ℤ) ∈ S := by
        have a := S.mul_mem hs z.property
        rw [neg_one_mul,e,neg_neg] at a
        exact a
      rw [e]
      simp only [neg_smul,natCast_zsmul]
      exact neg_bijective.comp (divide hc hb hz _ h)
  surj y := by
    obtain ⟨i,a,rfl⟩ := (Telescope.compactMaps _ _ hc B hb).1 y
    have l : (⟨0⟩ : J) ≤ i := Nat.zero_le _
    obtain ⟨n,hn,e⟩ := multiple S X i l
    refine ⟨(a,⟨n,hn⟩),?_⟩
    change (n : ℤ) • (a ≫ c.ι.app i) = a ≫ c.ι.app ⟨0⟩
    rw [natCast_zsmul,← c.w (homOfLE l),e]
    erw [Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul]
  exists_of_eq := by
    intro a b e
    change a ≫ c.ι.app ⟨0⟩ = b ≫ c.ι.app ⟨0⟩ at e
    obtain ⟨i,l,h⟩ := (Telescope.compactMaps _ _ hc B hb).2 ⟨0⟩ (a-b)
      (by rw [Preadditive.sub_comp,e,sub_self])
    obtain ⟨n,hn,f⟩ := multiple S X i l
    rw [f] at h
    erw [Preadditive.comp_nsmul,Category.comp_id,smul_sub,sub_eq_zero] at h
    refine ⟨⟨n,hn⟩,?_⟩
    change (n : ℤ) • a = (n : ℤ) • b
    simpa only [natCast_zsmul] using h

lemma move {U V : Type*} [AddCommGroup U] [AddCommGroup V] (e : U ≃+ V) (n : ℕ)
    (h : Function.Bijective (fun x : U => n • x)) :
    Function.Bijective (fun x : V => n • x) := by
  have he : (fun x : V => n • x) = e ∘ (fun x : U => n • x) ∘ e.symm := by
    ext x
    simp
  rw [he]
  exact e.bijective.comp (h.comp e.symm.bijective)

open Triangles (P πfac)
open JointGeometry.StableExact.Specs
abbrev sphere (j : ℤ) := L.obj (convenientShift j Triangles.sphereSeq.{u})

lemma represent (j : ℤ) : ∃ e : ∀ Y : H.{u}, (sphere j ⟶ Y) ≃+ (P j).obj Y,
    ∀ {Y Z : H} (f : Y ⟶ Z) a, e Z (a ≫ f) = (P j).map f (e Y a) := by
  let : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  have : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} j
  refine ⟨fun Y => { toEquiv := Equiv.ofBijective _ (hx Y)
                     map_add' := Triangles.addEval (P j) _ x hx Y },?_⟩
  intro Y Z f a
  change (P j).map (a ≫ f) x = (P j).map f ((P j).map a x)
  rw [CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]

lemma onPi (Y : H.{u}) (n : ℕ) (j : ℤ) (x : (P j).obj Y) :
    (P j).map (n • 𝟙 Y) x = n • x := by
  obtain ⟨e,h⟩ := represent.{u} j
  obtain ⟨a,rfl⟩ := (e Y).surjective x
  rw [← h,Preadditive.comp_nsmul,Category.comp_id,map_nsmul]

lemma detectLocal (S : Submonoid ℤ) : detection.{u} S := by
  intro Q h Y b n hn
  apply Telescope.detect
  intro j
  let : L.{u}.IsLocalization convenientStableEquivalence :=
    inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)
  let a : Q j ≅ P j := Localization.liftNatIso L convenientStableEquivalence
    (L ⋙ Q j) (L ⋙ P j) _ _ ((h j).some ≪≫ (πfac j).symm)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have w := move (a.app Y).addCommGroupIsoToAddEquiv n (b j n hn)
  change Function.Bijective (fun x => (P j).map (n • 𝟙 Y) x)
  simp only [onPi]
  exact w

lemma sourceLocal (hc : Tel _ c) (hz : (0 : ℤ) ∉ S) (e : c.pt ≅ A) : Local S A := by
  apply detectLocal S P (fun j => ⟨πfac j⟩)
  intro j n hn
  obtain ⟨a,_⟩ := represent.{u} j
  have hb : Compact (sphere.{u} j) := Compactness.sphereCompact ⟨_,j,rfl,⟨Iso.refl _⟩⟩
  exact move ((a c.pt).trans ((P j).mapIso e).addCommGroupIsoToAddEquiv) n (divide hc hb hz n hn)

lemma formula (hz : (0 : ℤ) ∉ S) (hs : (-1 : ℤ) ∈ S)
    (R : Type) [CommRing R] [IsLocalization S R] : groups.{u} S R := by
  intro j
  obtain ⟨a,ha⟩ := represent.{u} j
  refine ⟨P j,⟨πfac j⟩,?_,?_⟩
  · rintro X A i ⟨c,hc,e,rfl⟩
    have hb : Compact (sphere.{u} j) := Compactness.sphereCompact ⟨_,j,rfl,⟨Iso.refl _⟩⟩
    let f := (Preadditive.rightComp (sphere j) (c.ι.app ⟨0⟩)).toIntLinearMap
    let : IsLocalizedModule S f := localized hc hb hz hs
    let g := TensorProduct.mk ℤ R (sphere.{u} j ⟶ X) 1
    let : IsLocalizedModule S g := IsLocalization.tensorProduct_isLocalizedModule S R
    let b := (TensorProduct.comm ℤ ((P j).obj X) R).trans
      (TensorProduct.congr (LinearEquiv.refl ℤ R) (a X).symm.toIntLinearEquiv)
    let d := (IsLocalizedModule.linearEquiv S g f).toAddEquiv
    refine ⟨b.toAddEquiv.trans (d.trans ((a c.pt).trans
      ((P j).mapIso e).addCommGroupIsoToAddEquiv)),?_⟩
    intro x
    obtain ⟨z,rfl⟩ := (a X).surjective x
    have eq : b (a X z ⊗ₜ[ℤ] 1) = g z := by simp [b,g]
    change (P j).map e.hom (a c.pt (d (b (a X z ⊗ₜ[ℤ] 1)))) = _
    rw [eq]
    change (P j).map e.hom (a c.pt (IsLocalizedModule.linearEquiv S g f (g z))) = _
    rw [IsLocalizedModule.linearEquiv_apply]
    change (P j).map e.hom (a c.pt (z ≫ c.ι.app ⟨0⟩)) = _
    erw [ha,CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
    rfl
  · intro Y hy n hn
    have := hy n hn
    have b := (ConcreteCategory.isIso_iff_bijective _).mp ((P j).map_isIso (n • 𝟙 Y))
    change Function.Bijective (fun x => (P j).map (n • 𝟙 Y) x) at b
    simpa only [onPi] using b

lemma localImage (T : H.{u} ⥤ H.{u}) [T.Additive] (h : Local S Y) :
    Local S (T.obj Y) := by
  intro n hn
  have := h n hn
  simpa only [T.map_nsmul,T.map_id] using T.map_isIso (n • 𝟙 Y)

lemma unique (hc : Tel _ c) (hy : Local S Y) {f g : c.pt ⟶ Y}
    (h : c.ι.app ⟨0⟩ ≫ f = c.ι.app ⟨0⟩ ≫ g) : f = g := by
  have allStages (i : J.{u}) : c.ι.app i ≫ f = c.ι.app i ≫ g := by
    obtain ⟨i⟩ := i
    induction i with
    | zero => exact h
    | succ i ih =>
      apply (pre (X := X) hy ⟨i⟩).1
      exact (c.w_assoc (step ⟨i⟩) f).trans (ih.trans (c.w_assoc (step ⟨i⟩) g).symm)
  obtain ⟨U,hu,_⟩ := Triangles.suspensionEquivalence.{u}
  let E := U.inverse.obj Y
  have := Telescope.additiveEquiv U.symm
  have he : Local S E := localImage U.symm.functor hy
  let t : U.functor.obj E ≅ Y := U.counitIso.app Y
  obtain ⟨l,_,ex,_,sur⟩ := Telescope.milnor U hu _ c hc E
  have ds := sur (fun i => (pre (X := X) he i).2)
  have z : TelescopeSpec.restrict _ c _ ((f-g) ≫ t.inv) = 0 := by
    apply Subtype.ext
    funext i
    change c.ι.app i ≫ (f-g) ≫ t.inv = 0
    rw [← Category.assoc,Preadditive.comp_sub,allStages,sub_self,zero_comp]
  obtain ⟨v,hv⟩ := (ex _).mp z
  have v0 : v = 0 := by
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective v
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr (ds w))
  rw [v0,map_zero] at hv
  apply sub_eq_zero.mp
  exact (cancel_mono t.inv).mp (by rw [zero_comp]; exact hv.symm)

lemma universal (hz : (0 : ℤ) ∉ S) {i : X ⟶ A} (hi : Inverts S i) : Universal S i := by
  obtain ⟨c,hc,e,rfl⟩ := hi
  refine ⟨sourceLocal hc hz e,?_⟩
  intro Y hy
  constructor
  · intro f g h
    apply (cancel_epi e.hom).mp
    apply unique hc hy
    exact (Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _))
  · intro x
    choose r hr using fun j => (pre (X := X) hy j).2
    let a : ℕ → (X ⟶ Y) := Nat.rec x (fun n y => r ⟨n⟩ y)
    obtain ⟨y,h⟩ := Telescope.factor hc (fun j => a j.down)
      (fun j => (hr j (a j.down)).symm)
    refine ⟨e.inv ≫ y,?_⟩
    dsimp only
    rw [Category.assoc,Iso.hom_inv_id_assoc,h]
    rfl

lemma basicResult (hz : (0 : ℤ) ∉ S) : basic.{u} S := by
  refine ⟨fun X => ?_,fun _ h => universal hz h⟩
  obtain ⟨c,hc⟩ := Telescope.existence (diagram S X)
  exact ⟨c.pt,c.ι.app ⟨0⟩,c,hc,Iso.refl _,Category.comp_id _⟩

lemma preserves (T : H.{u} ⥤ H.{u}) [T.IsLeftAdjoint]
    (h : ∀ (D : J.{u} ⥤ H.{u}) (c : Cocone D), Tel D c → Tel _ (T.mapCocone c))
    {i : X ⟶ A} (hi : Inverts S i) : Inverts S (T.map i) := by
  let : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  have : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  have := Functor.additive_of_preservesBinaryBiproducts T
  obtain ⟨c,hc,e,rfl⟩ := hi
  let a : diagram S (T.obj X) ≅ diagram S X ⋙ T := NatIso.ofComponents
    (fun _ => Iso.refl (T.obj X)) (by
      intro j k f
      apply Telescope.natural (F := diagram S (T.obj X)) (G := diagram S X ⋙ T)
        (fun _ => 𝟙 (T.obj X)) _ f
      intro l
      change (diagram S (T.obj X)).map (step l) ≫ 𝟙 (T.obj X) =
        𝟙 (T.obj X) ≫ T.map ((diagram S X).map (step l))
      erw [Category.comp_id,Category.id_comp,transition,transition,T.map_nsmul,T.map_id])
  let d := (Cocone.precompose a.hom).obj (T.mapCocone c)
  refine ⟨d,Telescope.transfer (h _ _ hc) a (Iso.refl _) ?_,T.mapIso e,?_⟩
  · intro j
    erw [Iso.refl_hom,Category.comp_id]
    rfl
  · change (𝟙 (T.obj X) ≫ T.map (c.ι.app ⟨0⟩)) ≫ T.map e.hom = _
    erw [Category.id_comp,T.map_comp]

lemma product {Z W : H.{u}} {i : X ⟶ A} {k : Z ⟶ W}
    (a : Universal S i) (b : A ≅ Z) (d : Universal S k) :
    Universal S (i ≫ b.hom ≫ k) := by
  refine ⟨d.1,fun Y hy => ?_⟩
  have h : Function.Bijective (fun f : Z ⟶ Y => b.hom ≫ f) :=
    ⟨fun _ _ h => (cancel_epi b.hom).mp h,fun f => ⟨b.inv ≫ f,b.hom_inv_id_assoc f⟩⟩
  simpa only [Function.comp_def,Category.assoc] using (a.2 Y hy).comp (h.comp (d.2 Y hy))

lemma smashingResult (hz : (0 : ℤ) ∉ S) : smashing.{u} S := by
  intro M N C K I d m hw hc B R L' e α adj
  have h (Z : O.{u}) {X A : H.{u}} {i : X ⟶ A} (hi : Inverts S i) :
      Inverts S ((smashBy e Z).map i) := by
    have := adj Z
    exact preserves (smashBy e Z) (Telescope.smash d m hw hc e α Z) hi
  intro X A i hi
  refine ⟨fun Z => ⟨h Z hi,universal hz (h Z hi)⟩,?_⟩
  intro Y B k hk
  exact product (universal hz (h (e.inverse.obj Y) hi))
    (e.functor.mapIso (β_ (e.inverse.obj Y) (e.inverse.obj A)))
    (universal hz (h (e.inverse.obj A) hk))

/-- The adjunctions on cofibrant representatives and essential surjectivity
in SmashSpec.descent give the adjoint hypothesis of smashingResult. -/
lemma allAdjoints [MonoidalCategory O.{u}] {I : Type*} (Q : I → O.{u})
    (R : I → O.{u} ⥤ O.{u}) (a : ∀ i, tensorLeft (Q i) ⊣ R i)
    (cover : ∀ Z, ∃ i, Nonempty (Q i ≅ Z)) (Z : O.{u}) :
    (tensorLeft Z).IsLeftAdjoint := by
  obtain ⟨i,⟨e⟩⟩ := cover Z
  have := (a i).isLeftAdjoint
  exact Functor.isLeftAdjoint_of_iso ((tensoringLeft O).mapIso e)

/-- The source of the smashed first-stage map for the sphere is Z. -/
def smashUnit [MonoidalCategory O.{u}] (e : O.{u} ≌ H.{u}) (Z : O.{u}) :
    (smashBy e Z).obj (e.functor.obj (𝟙_ O)) ≅ e.functor.obj Z :=
  e.functor.mapIso ((tensorLeft Z).mapIso (e.unitIso.app (𝟙_ O)).symm ≪≫ ρ_ Z)

lemma unitRestriction [MonoidalCategory O.{u}] (e : O.{u} ≌ H.{u}) (Z : O.{u})
    {i : e.functor.obj (𝟙_ O) ⟶ A} (h : Universal S ((smashBy e Z).map i)) :
    Universal S ((smashUnit e Z).inv ≫ (smashBy e Z).map i) := by
  refine ⟨h.1,fun Y hy => ?_⟩
  let t := smashUnit e Z
  have b : Function.Bijective (fun f : (smashBy e Z).obj (e.functor.obj (𝟙_ O)) ⟶ Y => t.inv ≫ f) :=
    ⟨fun _ _ h => (cancel_epi t.inv).mp h,fun f => ⟨t.hom ≫ f,t.inv_hom_id_assoc f⟩⟩
  simpa only [Function.comp_def,Category.assoc,t] using b.comp (h.2 Y hy)

/-- For any representatives of the two function spectra, their induced
restriction morphism is invertible by testing on every smash factor. -/
lemma functionSpectrum [MonoidalCategory O.{u}] (e : O.{u} ≌ H.{u})
    {i : X ⟶ A} (h : ∀ Z, Universal S ((smashBy e Z).map i))
    (hy : Local S Y) {U V : O.{u}} (r : U ⟶ V)
    (a : ∀ Z, (Z ⟶ U) ≃ ((smashBy e Z).obj A ⟶ Y))
    (b : ∀ Z, (Z ⟶ V) ≃ ((smashBy e Z).obj X ⟶ Y))
    (hr : ∀ Z f, b Z (f ≫ r) = (smashBy e Z).map i ≫ a Z f) : IsIso r := by
  apply isIso_of_yoneda_map_bijective
  intro Z
  have eq : (fun f : Z ⟶ U => f ≫ r) =
      (b Z).symm ∘ (fun g => (smashBy e Z).map i ≫ g) ∘ (a Z) := by
    funext f
    exact ((b Z).symm_apply_eq.mpr (hr Z f).symm).symm
  rw [eq]
  exact (b Z).symm.bijective.comp (((h Z).2 Y hy).comp (a Z).bijective)

lemma intLoc {R : Type} [CommRing R] {a b : Algebra ℤ R}
    (h : @IsLocalization ℤ _ S R _ a) : @IsLocalization ℤ _ S R _ b := by
  rwa [Subsingleton.elim b a]

omit [Preadditive H.{u}] in
theorem result : LocalizationSpec.result.{u} := by
  intro p
  have hz : (0 : ℤ) ∉ ℤ⁰ := by simp
  have hs : (-1 : ℤ) ∈ ℤ⁰ := by simp
  refine ⟨fun n => ?_,⟨basicResult hz,formula hz hs ℚ,detectLocal _,smashingResult hz⟩,?_⟩
  · rw [degree,ite_eq_left]
    simp
    omega
  · intro q hq
    have z : (0 : ℤ) ∉ away q hq := fun h => h (dvd_zero _)
    have s : (-1 : ℤ) ∈ away q hq := fun h =>
      (Nat.prime_iff_prime_int.mp hq).not_dvd_one (by simpa using h)
    let : @IsLocalization ℤ _ (away q hq) (Localization (away q hq)) _ (Ring.toIntAlgebra _) :=
      intLoc Localization.isLocalization
    exact ⟨basicResult z,formula z s (Localization (away q hq)),detectLocal _,smashingResult z⟩

end IndexGeometry.TOP05.DegreeLocalization
