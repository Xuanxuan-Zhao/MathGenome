import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaArtinSchreierCompare
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaArtinSchreierExact
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaStructureDerivedPull
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaQCoh

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale GeoVolumeTwo.Etale.QC
open GeoVolumeTwo.Etale.AS GeoVolumeTwo.Etale.Slice DerivedCategory.Plus Pretriangulated
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

namespace GeoVolumeTwo.EtaArtinSchreierCompare
variable {X Y : Scheme.{u}} {l : ℕ}
abbrev H := Derived.H AddCommGrpCat.{u}

/-- Left exactness of sections gives injectivity at the start of the sequence. -/
lemma monoZero {A B : AbSheaf X} (i : A ⟶ B) [Mono i] :
    Mono ((H X 0).map i) := by
  let G := Derived.sections AddCommGrpCat.{u} X
  let I := InjectiveResolution.of A
  let J := InjectiveResolution.of B
  have hm : Mono ((G.rightDerived 0).map i) := by
    suffices Mono ((G.rightDerived 0).map i ≫ G.rightDerivedZeroIsoSelf.hom.app B) by
      exact mono_of_mono _ (G.rightDerivedZeroIsoSelf.hom.app B)
    rw [G.rightDerivedZeroIsoSelf.hom.naturality]
    infer_instance
  suffices Mono ((H X 0).map i ≫ (EtaStructureDerivedPull.identify J G 0).hom) by
    exact mono_of_mono _ (EtaStructureDerivedPull.identify J G 0).hom
  rw [EtaStructureDerivedPull.natural I G J 0 i]
  infer_instance

/-- In positive degree the preceding epimorphism kills the connecting map. -/
lemma kernelRange {A B : AbSheaf X} (i : A ⟶ B) (d : B ⟶ B)
    (w : i ≫ d = 0) (hs : (ShortComplex.mk i d w).ShortExact)
    (he : ∀ m : ℕ, Epi ((H X m).map d)) (n : ℕ) :
    Function.Injective ((H X n).map i) ∧
    ∀ y, (H X n).map d y = 0 ↔ ∃ x, (H X n).map i x = y := by
  let G := Derived.RGamma AddCommGrpCat.{u} X
  let T := G.mapTriangle.obj (Derived.triangle hs)
  have ht : T ∈ distTriang _ :=
    G.map_distinguished _ ((EtaDerived.exactness.{u,u} _).1 hs)
  let L := homologyFunctor AddCommGrpCat.{u} 0
  constructor
  · apply (AddCommGrpCat.mono_iff_injective _).mp
    cases n with
    | zero =>
      have : Mono i := hs.mono_f
      exact monoZero i
    | succ m =>
      apply (L.homologySequence_mono_shift_map_mor₁_iff T ht (m : ℤ) (m+1) rfl).mpr
      exact (L.homologySequence_epi_shift_map_mor₂_iff T ht (m : ℤ) (m+1) rfl).mp (he m)
  · exact (ShortComplex.ab_exact_iff_function_exact _).mp (L.homologySequence_exact₂ T ht n)

section
variable {h : ok X} (t : sheaf X h ⟶ sheaf X h)
  (e : ∀ n : ℕ, (H X n).obj (sheaf X h) ≅ (et X n).obj (sheaf X h))
  (nat : ∀ n : ℕ, ∀ b : sheaf X h ⟶ sheaf X h,
    (H X n).map b ≫ (e n).hom = (e n).hom ≫ (et X n).map b)

include nat in
lemma difference (n : ℕ) (x : (H X n).obj (sheaf X h)) :
    (e n).hom ((H X n).map (t - 𝟙 _) x) =
      (et X n).map t ((e n).hom x) - (e n).hom x := by
  rw [Functor.map_sub, (H X n).map_id]
  have z := ConcreteCategory.congr_hom (nat n t) x
  change (e n).hom.hom ((H X n).map t x - x) = _
  rw [map_sub]
  exact congrArg (fun y => y - (e n).hom x) z

include nat in
lemma fixedRange (i : coeff X l ⟶ sheaf X h)
    (hs : Epi (t - 𝟙 _) ∧ ∃ w : i ≫ (t - 𝟙 _) = 0,
      Nonempty (IsLimit (KernelFork.ofι i w)))
    (sur : ∀ m : ℕ, Function.Surjective (fun x => (et X m).map t x - x)) (n : ℕ) :
    let b := (H X n).map i ≫ (e n).hom
    Function.Injective b ∧ ∀ y, (et X n).map t y = y ↔ ∃ x, b x = y := by
  obtain ⟨hd,w,hw⟩ := hs
  obtain ⟨ex,mi⟩ := (ShortComplex.mk i _ w).exact_and_mono_f_iff_f_is_kernel.mpr hw
  have he (m : ℕ) : Epi ((H X m).map (t - 𝟙 _)) := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨z,hz⟩ := sur m ((e m).hom y)
    obtain ⟨x,rfl⟩ := (ConcreteCategory.bijective_of_isIso (e m).hom).2 z
    exact ⟨x,(ConcreteCategory.bijective_of_isIso (e m).hom).1
      ((difference t e nat m x).trans hz)⟩
  obtain ⟨inj,ran⟩ := kernelRange i _ w (.mk' ex mi hd) he n
  have eb := ConcreteCategory.bijective_of_isIso (e n).hom
  refine ⟨eb.1.comp inj, fun y => ?_⟩
  obtain ⟨z,rfl⟩ := eb.2 y
  rw [← sub_eq_zero, ← difference t e nat, ← map_zero (e n).hom.hom]
  change (e n).hom _ = (e n).hom 0 ↔ ∃ x, (e n).hom ((H X n).map i x) = (e n).hom z
  simp only [eb.1.eq_iff, ran]
end

section
variable {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
  (f : Y ⟶ X) (hf : IsIso (Derived.comparison (sectionsIso AddCommGrpCat.{u} c f)))
  {A B : AbSheaf X} {D : AbSheaf Y}

include hf in
lemma pullSquare (i : A ⟶ B)
    (b : (inverseImage AddCommGrpCat.{u} f).obj B ⟶ D) (n : ℕ) :
    (H X n).map i ≫ pullCohomology s f hf b n =
      pullCohomology s f hf (M := A) (𝟙 _) n ≫
        (H Y n).map ((inverseImage AddCommGrpCat.{u} f).map i ≫ b) := by
  have := s.add f
  let E := Derived.comparison (sectionsIso AddCommGrpCat.{u} c f)
  let a := (inverseImage AddCommGrpCat.{u} f).map i ≫ b
  have he := (asIso E).inv.naturality ((singleFunctor _ 0).map a)
  simp only [asIso_inv, NatIso.isIso_inv_app, CategoryTheory.Functor.comp_map] at he
  unfold pullCohomology
  simp only [H, Derived.H, Derived.higher, CategoryTheory.Functor.comp_map,
    ← CategoryTheory.Functor.map_comp, Category.assoc]
  congr 1
  erw [he.symm, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp_assoc]
  congr 2
  erw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  apply congrArg
  unfold Derived.Low.pullOne
  erw [← Category.assoc, EtaLowEdge.oneNat, Category.assoc,
    CategoryTheory.Functor.map_id, Category.comp_id, ← CategoryTheory.Functor.map_comp]
end

lemma isoOfFixed {A B C D : AddCommGrpCat.{u}}
    (p : A ⟶ B) (i : A ⟶ C) (j : B ⟶ D) (a : C ⟶ D)
    (t : C ⟶ C) (r : D ⟶ D)
    (hi : Function.Injective i ∧ ∀ y, t y = y ↔ ∃ x, i x = y)
    (hj : Function.Injective j ∧ ∀ y, r y = y ↔ ∃ x, j x = y)
    (ha : Set.BijOn a {x | t x = x} {y | r y = y})
    (w : p ≫ j = i ≫ a) : IsIso p := by
  have hw (x : A) : j (p x) = a (i x) := ConcreteCategory.congr_hom w x
  apply (ConcreteCategory.isIso_iff_bijective p).mpr
  constructor
  · intro x y e
    apply hi.1
    apply ha.2.1 ((hi.2 _).mpr ⟨x,rfl⟩) ((hi.2 _).mpr ⟨y,rfl⟩)
    rw [← hw, ← hw, e]
  · intro y
    obtain ⟨z,hz,h⟩ := ha.2.2 ((hj.2 _).mpr ⟨y,rfl⟩)
    obtain ⟨x,rfl⟩ := (hi.2 z).mp hz
    exact ⟨x,hj.1 ((hw x).trans h)⟩

/-- The models supplied in different degrees have the same sheaf Frobenius. -/
lemma uniquePower {h : ok X} {t r : sheaf X h ⟶ sheaf X h}
    (ht : AS.power l t) (hr : AS.power l r) : t = r := by
  apply (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}).map_injective
  ext U x
  exact (ht U.unop x).trans (hr U.unop x).symm

/-- Compare the actual restriction via the coefficient isomorphism and cancel it. -/
lemma compareFixed {h : ok X} {g : ok Y} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c) (f : Y ⟶ X)
    (hf : IsIso (Derived.comparison (sectionsIso AddCommGrpCat.{u} c f)))
    (hl : l.Prime) (i : coeff X l ⟶ sheaf X h) (j : coeff Y l ⟶ sheaf Y g)
    (hi : normalized i) (hj : normalized j)
    (t : sheaf X h ⟶ sheaf X h) (r : sheaf Y g ⟶ sheaf Y g)
    (ht : Epi (t - 𝟙 _) ∧ ∃ w : i ≫ (t - 𝟙 _) = 0,
      Nonempty (IsLimit (KernelFork.ofι i w)))
    (hr : Epi (r - 𝟙 _) ∧ ∃ w : j ≫ (r - 𝟙 _) = 0,
      Nonempty (IsLimit (KernelFork.ofι j w)))
    (st : ∀ m : ℕ, Function.Surjective (fun x => (et X m).map t x - x))
    (sr : ∀ m : ℕ, Function.Surjective (fun x => (et Y m).map r x - x))
    (n : ℕ) (a : (et X n).obj (sheaf X h) ⟶ (et Y n).obj (sheaf Y g))
    (ha : etPull f h g n a)
    (bij : Set.BijOn a {x | (et X n).map t x = x} {y | (et Y n).map r y = y}) :
    IsIso (pullCohomology s f hf (M := coeff X l) (𝟙 _) n) := by
  obtain ⟨e,nat,pull⟩ := EtaStructureDerivedPull.comparison.{u}
  let m : sheaf X h ⟶ (direct AddCommGrpCat.{u} c f).obj (sheaf Y g) :=
    EtaQCoh.pullFunctions f h g
  obtain ⟨d,_,comm⟩ := EtaArtinSchreierExact.compatibility s.adj f hl i j hi hj m (fun _ => rfl)
  have hp := pull f h g n a ha c s hf m (fun _ => rfl)
  let b := ((s.adj f).homEquiv _ _).symm m
  let p := pullCohomology s f hf (M := coeff X l) (𝟙 _) n
  have hcomp : IsIso (p ≫ (H Y n).map d.hom) := by
    refine isoOfFixed _ _ _ a _ _ (fixedRange t (e X h) (nat X h) i ht st n)
      (fixedRange r (e Y g) (nat Y g) j hr sr n) bij ?_
    have sq := pullSquare s f hf i b n
    rw [comm, CategoryTheory.Functor.map_comp] at sq
    simp only [Category.assoc]
    rw [← hp, ← Category.assoc ((H X n).map i), sq]
    simp only [p, Category.assoc]
  exact IsIso.of_isIso_comp_right p ((H Y n).map d.hom)

theorem comparison : Specs.GeoVolumeTwo.EtaArtinSchreierCompare.comparison.{u} := by
  intro k _ _ X π _ _ K _ _ _ l hl hc f q data n A c s hf
  have : CharP K l := charP_of_injective_algebraMap (algebraMap k K).injective l
  obtain ⟨M,N,a,t,r,ha,ht,hr,_,_,bij⟩ := data n
  obtain ⟨i,hi,si⟩ := EtaArtinSchreierExact.exactSequence hl π M.h
  obtain ⟨j,hj,sj⟩ := EtaArtinSchreierExact.exactSequence hl q N.h
  refine compareFixed s f hf hl i j hi hj t r (si t ht.1) (sj r hr.1) ?_ ?_ n a ha bij
  · intro m
    obtain ⟨M',N',a',t',r',_,ht',_,sur,_⟩ := data m
    have eq : t = t' := uniquePower (l := l) ht.1 ht'.1
    rw [eq]
    exact sur
  · intro m
    obtain ⟨M',N',a',t',r',_,_,hr',_,sur,_⟩ := data m
    have eq : r = r' := uniquePower (l := l) hr.1 hr'.1
    rw [eq]
    exact sur

end GeoVolumeTwo.EtaArtinSchreierCompare
