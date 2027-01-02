import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FiniteApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Localization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Quillen

/-!
# Finite approximation of local spectra

The proof first works integrally. A finite set of requests determines a
stage. The colimit over its proper subsets is the latching object. A new
attachment either represents a class in the target or kills a class from
one of the preceding stages. The requests use finite words in stable stems
so the indexing poset stays small. Removing maximal elements one at a time
proves finiteness of the latching objects and stages.

For a direct diagram with cofibrant latching maps, partial maps extend
against trivial fibrations. The cone separation argument shows that each
nonbasepoint of the colimit has a least supporting stage. This gives the
levelwise compactness test both before and after tensoring. The resulting
stable group computation identifies the colimit with the target.

Finally apply degree localization to this presentation. Clearing denominators
transports the element criterion through localization, also after smash.
The last lemma spells out the application to a given unit map.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
universe u
namespace IndexGeometry.TOP05.FiniteApproximation
open TriangleSpec CompactSpec TelescopeSpec LocalizationSpec FiniteApproximationSpec
open OrthogonalComparison ConvolutionSpec LevelSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable [Preadditive H.{u}] {S : Submonoid ℤ} {I : Type u} [PartialOrder I]
  {D E : I ⥤ H.{u}} {c : Cocone D} {s : Cocone E}

lemma detects (hc : Computes c) (T : H ⥤ H) (ht : Computes (T.mapCocone c)) :
    Detects c T := by
  refine ⟨ht, ?_⟩
  intro η A hA x hx
  obtain ⟨i,y,rfl⟩ := (hc A hA).1 x
  obtain ⟨k,h,hk⟩ := (ht A hA).2 i (y ≫ η.app (D.obj i)) (by
    change (y ≫ η.app _) ≫ T.map (c.ι.app i) = 0
    rw [Category.assoc, ← η.naturality, ← Category.assoc]
    exact hx)
  refine ⟨k,y ≫ D.map (homOfLE h),by rw [Category.assoc,c.w],?_⟩
  rw [Category.assoc,show D.map (homOfLE h) ≫ η.app _ =
    η.app _ ≫ T.map (D.map (homOfLE h)) from η.naturality _,← Category.assoc]
  exact hk

variable {X Y : H.{u}}

lemma clear {f : X ⟶ Y} (hf : Inverts S f)
    {A : H} (ha : Sphere A) (x : A ⟶ Y) :
    ∃ (n : ℕ), (n : ℤ) ∈ S ∧ ∃ y : A ⟶ X, y ≫ f = n • x := by
  obtain ⟨d,hd,e,rfl⟩ := hf
  obtain ⟨i,a,he⟩ := (Telescope.compactMaps _ _ hd A (Compactness.sphereCompact ha)).1 (x ≫ e.inv)
  have l : (⟨0⟩ : J) ≤ i := Nat.zero_le _
  obtain ⟨n,hn,h⟩ := DegreeLocalization.multiple S X i l
  refine ⟨n,hn,a,?_⟩
  rw [← d.w (homOfLE l),h]
  erw [Preadditive.nsmul_comp,Category.id_comp,Preadditive.nsmul_comp,
    Preadditive.comp_nsmul,← Category.assoc,he,Category.assoc,e.inv_hom_id,Category.comp_id]

lemma torsion {f : X ⟶ Y} (hf : Inverts S f) {A : H} (ha : Sphere A)
    (x : A ⟶ X) (hx : x ≫ f = 0) : ∃ n : ℕ, (n : ℤ) ∈ S ∧ n • x = 0 := by
  obtain ⟨d,hd,e,rfl⟩ := hf
  obtain ⟨k,l,hk⟩ := (Telescope.compactMaps _ _ hd A (Compactness.sphereCompact ha)).2
    ⟨0⟩ x (by apply (cancel_mono e.hom).mp; rw [Category.assoc,hx,zero_comp])
  obtain ⟨n,hn,h⟩ := DegreeLocalization.multiple S X k l
  rw [h] at hk
  erw [Preadditive.comp_nsmul,Category.comp_id] at hk
  exact ⟨n,hn,hk⟩

lemma cancelDegree (h : Local S Y) {n : ℕ} (hn : (n : ℤ) ∈ S)
    {a b : X ⟶ Y} (he : n • a = n • b) : a = b := by
  have := h n hn
  apply (cancel_mono (n • 𝟙 Y)).mp
  rw [Preadditive.comp_nsmul,Category.comp_id,Preadditive.comp_nsmul,Category.comp_id,he]

lemma localize (hz : (0 : ℤ) ∉ S) (hc : Computes c) (a : D ⟶ E) (b : c.pt ⟶ s.pt)
    (ha : ∀ i, Inverts S (a.app i)) (hb : Inverts S b)
    (h : ∀ i, a.app i ≫ s.ι.app i = c.ι.app i ≫ b) : Computes s := by
  have loc := (DegreeLocalization.universal hz hb).1
  have li (i) := (DegreeLocalization.universal hz (ha i)).1
  intro A hA
  constructor
  · intro x
    obtain ⟨n,hn,y,hy⟩ := clear hb hA x
    obtain ⟨i,z,rfl⟩ := (hc A hA).1 y
    have := li i n hn
    refine ⟨i,(z ≫ a.app i) ≫ inv (n • 𝟙 (E.obj i)),?_⟩
    apply cancelDegree loc hn
    rw [← Preadditive.nsmul_comp,← Category.comp_id ((z ≫ _) ≫ _),
      ← Preadditive.comp_nsmul,Category.assoc (z ≫ a.app i),IsIso.inv_hom_id,Category.comp_id,
      Category.assoc,h,← Category.assoc,hy]
  · intro i x hx
    obtain ⟨n,hn,y,hy⟩ := clear (ha i) hA x
    obtain ⟨m,hm,he⟩ := torsion hb hA (y ≫ c.ι.app i) (by
      rw [Category.assoc,← h,← Category.assoc,hy,Preadditive.nsmul_comp,hx,smul_zero])
    obtain ⟨k,l,hk⟩ := (hc A hA).2 i (m • y) (by rw [Preadditive.nsmul_comp,he])
    refine ⟨k,l,?_⟩
    apply cancelDegree (li k) hn
    apply cancelDegree (li k) hm
    rw [smul_zero,smul_zero,← Preadditive.nsmul_comp,← hy,Category.assoc,
      ← a.naturality,← Category.assoc,← Preadditive.nsmul_comp,← Preadditive.nsmul_comp,hk,zero_comp]

lemma reflection (hz : (0 : ℤ) ∉ S) :
    ∃ (R : H.{u} ⥤ H.{u}) (η : 𝟭 H ⟶ R), ∀ X, Inverts S (η.app X) := by
  choose B i hi using (DegreeLocalization.basicResult.{u} hz).1
  have hu (X Y : H.{u}) := (DegreeLocalization.universal hz (hi X)).2 (B Y)
    (DegreeLocalization.universal hz (hi Y)).1
  choose m hm using fun X Y (f : X ⟶ Y) => (hu X Y).2 (f ≫ i Y)
  have fac (X Y) (f : X ⟶ Y) : i X ≫ m X Y f = f ≫ i Y := hm X Y f
  let R : H.{u} ⥤ H.{u} := {
    obj := B
    map := fun {X Y} f => m X Y f
    map_id := by
      intro X
      apply (hu X X).1
      dsimp only
      rw [fac,Category.id_comp,Category.comp_id]
    map_comp := by
      intro X Y Z f g
      apply (hu X Z).1
      dsimp only
      rw [fac,← Category.assoc,fac,Category.assoc f (i Y),fac,Category.assoc] }
  exact ⟨R,⟨i,fun X Y f => (fac X Y f).symm⟩,hi⟩

lemma fixed (hz : (0 : ℤ) ∉ S) {f : X ⟶ Y} (hf : Inverts S f)
    (hx : Local S X) : IsIso f := by
  have hu := DegreeLocalization.universal hz hf
  obtain ⟨g,hg⟩ := (hu.2 X hx).2 (𝟙 X)
  change f ≫ g = 𝟙 X at hg
  refine ⟨g,hg,(hu.2 Y hu.1).1 ?_⟩
  dsimp only
  rw [← Category.assoc,hg,Category.id_comp,Category.comp_id]

lemma mapped (hz : (0 : ℤ) ∉ S) (R : H.{u} ⥤ H.{u}) (η : 𝟭 H ⟶ R)
    (hη : ∀ X, Inverts S (η.app X)) (hc : Computes c) : Computes (R.mapCocone c) := by
  exact localize hz hc (Functor.whiskerLeft D η) (η.app c.pt) (fun i => hη _) (hη _)
    (fun i => (η.naturality (c.ι.app i)).symm)

lemma mappedSmash (hz : (0 : ℤ) ∉ S) (R : H.{u} ⥤ H.{u}) (η : 𝟭 H ⟶ R)
    (hη : ∀ X, Inverts S (η.app X)) (hc : Computes c)
    (T : H.{u} ⥤ H.{u}) [T.IsLeftAdjoint]
    (ht : ∀ (D : J.{u} ⥤ H.{u}) (c : Cocone D), Tel D c → Tel _ (T.mapCocone c))
    (hs : Computes (T.mapCocone c)) : Detects (R.mapCocone c) T := by
  apply detects (mapped hz R η hη hc)
  exact localize hz hs (Functor.whiskerRight (Functor.whiskerLeft D η) T)
    (T.map (η.app c.pt)) (fun i => DegreeLocalization.preserves T ht (hη _))
    (DegreeLocalization.preserves T ht (hη _)) (fun i => by
      change T.map _ ≫ T.map _ = T.map _ ≫ T.map _
      rw [← T.map_comp,← T.map_comp]
      exact congrArg T.map (η.naturality (c.ι.app i)).symm)

open Triangles (P πfac)
open OrthogonalSpec (restriction)
open Telescope (CO Q)
variable [IsDirectedOrder I] [Nonempty I]

lemma fromPi (hc : ∀ j, Nonempty (IsColimit ((P j).mapCocone c))) : Computes c := by
  rintro A ⟨S,j,hS,⟨a⟩⟩
  have st : S = Triangles.sphereSeq := by
    generalize ht : Triangles.sphereSeq.{u} = T
    have eq : S.obj = T.obj := by rw [← ht]; exact hS
    cases S; cases T; congr
  subst S
  obtain ⟨h⟩ := hc j
  obtain ⟨e,he⟩ := DegreeLocalization.represent.{u} j
  constructor
  · intro x
    obtain ⟨i,y,hy⟩ := Concrete.isColimit_exists_rep _ h (e _ (a.inv ≫ x))
    obtain ⟨z,rfl⟩ := (e (D.obj i)).surjective y
    refine ⟨i,a.hom ≫ z,?_⟩
    have eq : z ≫ c.ι.app i = a.inv ≫ x := (e _).injective ((he _ _).trans hy)
    rw [Category.assoc,eq,a.hom_inv_id_assoc]
  · intro i y hy
    let z := e _ (a.inv ≫ y)
    have eq : ((P j).mapCocone c).ι.app i z =
        ((P j).mapCocone c).ι.app i 0 := by
      change (P j).map (c.ι.app i) (e _ _) = _
      rw [← he,Category.assoc,hy,comp_zero,map_zero,map_zero]
    obtain ⟨k,f,g,hk⟩ := Concrete.isColimit_exists_of_rep_eq _ h z 0 eq
    refine ⟨k,leOfHom f,?_⟩
    apply (cancel_epi a.inv).mp
    apply (e _).injective
    rw [← Category.assoc,he,comp_zero,map_zero]
    rw [map_zero] at hk
    exact hk

lemma orthPi {F : I ⥤ Sp.{u}} {s : Cocone F}
    (U : ∀ n, Nonempty (StableConesSpec.CellUnion (restriction.mapCocone s) n))
    (e : O.{u} ≌ H.{u}) (α : orthQ ⋙ e.functor ≅ restriction ⋙ L) (j : ℤ) :
    Nonempty (IsColimit (((orthQ ⋙ e.functor) ⋙ P j).mapCocone s)) := by
  let t := restriction.mapCocone s
  let u := (Sequential.stableGroupFunctor j).mapCocone t
  have : IsIso ((colimit.isColimit _).desc u) :=
    StableCones.unionComparison _ t U j
  have v := IsColimit.mapCoconeEquiv (πfac j).symm (c := t)
    (IsColimit.ofPointIso (t := u) (colimit.isColimit _))
  exact ⟨IsColimit.mapCoconeEquiv (Functor.isoWhiskerRight α.symm (P j)) (c := s) v⟩

section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
  [(cofibrantObjects Sp.{u}).IsMonoidal] [MonoidalCategory O.{u}]
  [(CofibrantObject.ι ⋙ orthQ.{u}).Monoidal]
  (e : O.{u} ≌ H.{u}) (α : orthQ ⋙ e.functor ≅ restriction ⋙ L)

include α in
lemma tensorComputes [orthQ.{u}.IsLocalization (weakEquivalences _)]
    {F : I ⥤ CO.{u}} {s : Cocone F}
    (U : ∀ (Y : CO.{u}) n, Nonempty (StableConesSpec.CellUnion
      ((CofibrantObject.ι ⋙ tensorLeft Y.obj ⋙ restriction).mapCocone s) n))
    (Z : O.{u}) :
    Computes ((smashBy e Z).mapCocone ((Telescope.R e).mapCocone s)) := by
  obtain ⟨Y,⟨y⟩⟩ := Telescope.cofRep Z
  let β : Q ⋙ e.functor ⋙ e.inverse ≅ Q :=
    Functor.isoWhiskerLeft Q e.unitIso.symm ≪≫ Q.rightUnitor
  let γ : tensorLeft Z ≅ tensorLeft (Q.obj Y) := (tensoringLeft _).mapIso y.symm
  let δ : (Q ⋙ e.functor ⋙ e.inverse) ⋙ tensorLeft Z ≅ tensorLeft Y ⋙ Q :=
    Functor.isoWhiskerRight β (tensorLeft Z) ≪≫ Functor.isoWhiskerLeft Q γ ≪≫
      Functor.Monoidal.commTensorLeft Q Y
  apply fromPi
  intro j
  obtain ⟨v⟩ := orthPi (s := (CofibrantObject.ι ⋙ tensorLeft Y.obj).mapCocone s)
    (U Y) e α j
  exact ⟨IsColimit.mapCoconeEquiv
    (Functor.isoWhiskerRight (Functor.isoWhiskerRight δ.symm e.functor) (P j)) (c := s) v⟩
end

/-- Integral cellular model needed before applying p-localization.
The two level conditions concern the underlying spaces of the strict unions. -/
def Models [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    (e : O.{u} ≌ H.{u}) (X : H.{u}) : Prop :=
  ∃ (I : Type u) (_ : PartialOrder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
    (F : I ⥤ CO.{u}) (s : Cocone F),
    FiniteApproximationSpec.Projective (F ⋙ CofibrantObject.ι) ∧
    Nonempty (IsColimit (CofibrantObject.ι.mapCocone s)) ∧
    (∀ i, Cell ((Telescope.R e).obj (F.obj i))) ∧
    Nonempty ((Telescope.R e).obj s.pt ≅ X) ∧
    (∀ n, Nonempty (StableConesSpec.CellUnion
      ((CofibrantObject.ι ⋙ restriction).mapCocone s) n)) ∧
    ∀ (Y : CO.{u}) n, Nonempty (StableConesSpec.CellUnion
      ((CofibrantObject.ι ⋙ tensorLeft Y.obj ⋙ restriction).mapCocone s) n)

theorem ofModels [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    [SymmetricCategory Sp.{u}] [MonoidalClosed Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]
    (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B))
    (m : ∀ {A B C D : Sp.{u}} (i : A ⟶ B) (j : C ⟶ D),
      PushoutProductSpec.induced (d A C) (d B D) i j (i ⊗ₘ j))
    (hw : weakEquivalences Sp.{u} = orthWeak) (hc : cofibrations Sp.{u} = cof orth)
    [MonoidalCategory O.{u}] [(CofibrantObject.ι ⋙ orthQ.{u}).Monoidal]
    (e : O.{u} ≌ H.{u}) (α : orthQ ⋙ e.functor ≅ restriction ⋙ L)
    (adj : ∀ Z : O.{u}, (tensorLeft Z).IsLeftAdjoint)
    (p : ℕ) (hp : p.Prime) (X : H) (hx : Local (away p hp) X) (model : Models e X) :
    ∃ (I : Type u) (_ : PartialOrder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (D : I ⥤ H) (c : Cocone D), Nonempty (c.pt ≅ X) ∧
      Presentation e (away p hp) c ∧ Computes c ∧ ∀ Z, Detects c (smashBy e Z) := by
  have loc : orthQ.{u}.IsLocalization (weakEquivalences Sp) := by rw [hw]; infer_instance
  obtain ⟨I,o,dir,ne,F,t,hF,col,cell,⟨a⟩,U,V⟩ := model
  let c := (Telescope.R e).mapCocone t
  have h : Computes c := fromPi fun j =>
    orthPi (s := CofibrantObject.ι.mapCocone t) U e α j
  have hz : (0 : ℤ) ∉ away p hp := fun h => h (dvd_zero _)
  obtain ⟨R,η,hη⟩ := reflection.{u} hz
  have hl : Local (away p hp) c.pt := by
    intro n hn
    have := hx n hn
    have eq : n • 𝟙 c.pt = a.hom ≫ (n • 𝟙 X) ≫ a.inv := by
      rw [Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,a.hom_inv_id]
      rfl
    rw [eq]
    infer_instance
  have := fixed hz (hη c.pt) hl
  refine ⟨I,o,dir,ne,_,R.mapCocone c,⟨(asIso (η.app c.pt)).symm ≪≫ a⟩,
    ?_,mapped hz R η hη h,?_⟩
  · exact ⟨F ⋙ CofibrantObject.ι,CofibrantObject.ι.mapCocone t,hF,col,
      fun i => ⟨(F.obj i).property,cell i⟩,Functor.whiskerLeft (F ⋙ Telescope.R e) η,
      η.app c.pt,hη _,fun i => ⟨hη _,(η.naturality (c.ι.app i)).symm⟩⟩
  · intro Z
    have := adj Z
    exact mappedSmash hz R η hη h (smashBy e Z) (Telescope.smash d m hw hc e ⟨α⟩ Z)
      (tensorComputes e α V Z)

section Direct
open LevelModel
variable {F : I ⥤ Sp.{u}}

def below (i : I) : Set.Iio i ⥤ I :=
  (show Monotone (fun j : Set.Iio i => j.val) from fun _ _ h => h).functor

def Direct (F : I ⥤ Sp.{u}) : Prop :=
  ∀ i, ∃ (l : Cocone (below i ⋙ F)) (a : l.pt ⟶ F.obj i),
    Nonempty (IsColimit l) ∧ cof orth a ∧
    ∀ j : Set.Iio i, l.ι.app j ≫ a = F.map (homOfLE j.property.le)

variable {B C : I ⥤ Sp.{u}} (p : B ⟶ C) (g : F ⟶ C)

def GoodAt (r : ∀ i, F.obj i ⟶ B.obj i) (i : I) : Prop :=
  r i ≫ p.app i = g.app i ∧
    ∀ j (h : j < i), F.map (homOfLE h.le) ≫ r i = r j ≫ B.map (homOfLE h.le)

lemma nextLift (hF : Direct F)
    (hp : ∀ i, ∀ {A Y : Sp.{u}} (a : A ⟶ Y), cof orth a → HasLiftingProperty a (p.app i))
    (i : I) (r : ∀ j, F.obj j ⟶ B.obj j)
    (hr : ∀ j, j < i → GoodAt p g r j) :
    ∃ f : F.obj i ⟶ B.obj i, f ≫ p.app i = g.app i ∧
      ∀ j (h : j < i), F.map (homOfLE h.le) ≫ f = r j ≫ B.map (homOfLE h.le) := by
  obtain ⟨l,a,⟨hl⟩,ha,e⟩ := hF i
  let d : Cocone (below i ⋙ F) := {
    pt := B.obj i
    ι := {
      app := fun j => r j.val ≫ B.map (homOfLE j.property.le)
      naturality := by
        intro j k f
        have h : j.val ≤ k.val := leOfHom f
        change F.map ((below i).map f) ≫ _ = _ ≫ 𝟙 _
        rw [Category.comp_id]
        rcases h.eq_or_lt with he|hlt
        · have eq : j = k := Subtype.ext he
          subst k
          rw [Subsingleton.elim f (𝟙 _),(below i).map_id,F.map_id,Category.id_comp]
        · rw [Subsingleton.elim ((below i).map f) (homOfLE hlt.le),← Category.assoc,
            (hr _ k.property).2 _ hlt,Category.assoc,← B.map_comp]
          rfl } }
  have eq (j : Set.Iio i) : l.ι.app j ≫ hl.desc d =
      r j.val ≫ B.map (homOfLE j.property.le) := hl.fac d j
  have := hp i a ha
  have sq : CommSq (hl.desc d) a (p.app i) (g.app i) := by
    constructor
    apply hl.hom_ext
    intro j
    rw [← Category.assoc,eq,Category.assoc,p.naturality,← Category.assoc,
      (hr _ j.property).1,← Category.assoc,e,g.naturality]
  refine ⟨sq.lift,sq.fac_right,fun j h => ?_⟩
  rw [← e ⟨j,h⟩,Category.assoc,sq.fac_left,eq]

lemma extendLift (hF : Direct F) (wf : WellFounded ((· < ·) : I → I → Prop))
    (hp : ∀ i, ∀ {A Y : Sp.{u}} (a : A ⟶ Y), cof orth a → HasLiftingProperty a (p.app i))
    (s : Set I) (hs : IsLowerSet s) (v : ∀ i, F.obj i ⟶ B.obj i)
    (hv : ∀ i ∈ s, GoodAt p g v i) :
    ∃ r : F ⟶ B, r ≫ p = g ∧ ∀ i ∈ s, r.app i = v i := by
  classical
  let step (i : I) (w : ∀ j : I, j < i → (F.obj j ⟶ B.obj j)) :=
    let r := fun j => if h : j < i then w j h else v j
    if i ∈ s then v i else
    if h : ∀ j, j < i → GoodAt p g r j then (nextLift p g hF hp i r h).choose else v i
  let r := wf.fix (C := fun i => F.obj i ⟶ B.obj i) step
  have fix (i) (hi : i ∈ s) : r i = v i := by
    unfold r
    rw [WellFounded.fix_eq]
    simp only [step,ite_eq_left hi]
  have good (i) : GoodAt p g r i := by
    induction i using wf.induction with
    | h i ih =>
      by_cases hi : i ∈ s
      · refine ⟨by rw [fix i hi]; exact (hv i hi).1,fun j hj => ?_⟩
        rw [fix i hi,fix j (hs hj.le hi)]
        exact (hv i hi).2 j hj
      let t := fun j => if _h : j < i then r j else v j
      have te (j) (hj : j < i) : t j = r j := dite_eq_left hj
      have ht (j) (hj : j < i) : GoodAt p g t j := by
        refine ⟨by rw [te j hj]; exact (ih j hj).1,fun k hk => ?_⟩
        rw [te j hj,te k (hk.trans hj)]
        exact (ih j hj).2 k hk
      have re : r i = (nextLift p g hF hp i t ht).choose := by
        rw [show r i = step i (fun j _ => r j) from wf.fix_eq step i]
        change (if i ∈ s then v i else if h : ∀ j, j < i → GoodAt p g t j then
          (nextLift p g hF hp i t h).choose else v i) = _
        rw [ite_eq_right hi,dite_eq_left ht]
      have spec := (nextLift p g hF hp i t ht).choose_spec
      refine ⟨by rw [re]; exact spec.1,fun j hj => ?_⟩
      rw [re,spec.2 j hj,te j hj]
  refine ⟨⟨r,?_⟩,NatTrans.ext (funext fun i => (good i).1),fix⟩
  intro i j f
  rcases (leOfHom f).eq_or_lt with he|h
  · subst j
    rw [Subsingleton.elim f (𝟙 _),F.map_id,B.map_id,Category.id_comp,Category.comp_id]
  · exact (good j).2 i h

lemma directProjective [ModelCategory Sp.{u}] (hc : cofibrations Sp.{u} = cof orth)
    (hF : Direct F) (wf : WellFounded ((· < ·) : I → I → Prop)) :
    FiniteApproximationSpec.Projective F := by
  intro B C p hp g
  choose v _ using fun i => orthConcrete.zero (F.obj i) (B.obj i)
  have lift (i : I) {A Y : Sp.{u}} (a : A ⟶ Y) (ha : cof orth a) :
      HasLiftingProperty a (p.app i) := by
    have : Cofibration a := (cofibration_iff _).mpr (hc.symm ▸ ha)
    have := (hp i).1
    have := (hp i).2
    infer_instance
  obtain ⟨r,h,_⟩ := extendLift p g hF wf lift ∅ (fun _ _ _ h => h.elim) v (fun _ h => h.elim)
  exact ⟨r,h⟩

variable {t : Cocone F}

lemma extendMaps (hF : Direct F) (wf : WellFounded ((· < ·) : I → I → Prop))
    (ht : IsColimit t) (s : Set I) (hs : IsLowerSet s)
    {Z : Sp.{u}} (v : ∀ i, F.obj i ⟶ Z)
    (hv : ∀ i ∈ s, ∀ j (h : j < i), F.map (homOfLE h.le) ≫ v i = v j) :
    ∃ (Y : Sp) (a : Z ⟶ Y) (b : t.pt ⟶ Y),
      (∀ n, Topology.IsEmbedding (orth.map a n).hom) ∧ ∀ i ∈ s, t.ι.app i ≫ b = v i ≫ a := by
  obtain ⟨Y,a,ha,hY⟩ := orthTargets Z
  have := orthLimits.{u}
  let q := terminal.from Y
  have hq : (fib orth ⊓ weak orth) q := by
    refine ⟨StableModel.terminalLevel (U := restriction) StableModel.orthGenerators.some
      terminalIsTerminal q,?_⟩
    intro n
    apply JointTopology.Homotopy.HWeakLaws.ofHomotopyInverse
    let g := (JointGeometry.Spectra.Specs.BasedMap.const (orth.obj (⊤_ Sp) n) (orth.obj Y n)).hom
    refine ⟨g,hY n,?_⟩
    obtain ⟨z,hz⟩ := orthConcrete.zero (⊤_ Sp) (⊤_ Sp)
    have e := terminalIsTerminal.hom_ext z (𝟙 _)
    have eq : (orth.map q n).hom.comp g = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro x
      rw [e] at hz
      exact (orth.map q n).point_eq.trans (hz n x).symm
    rw [eq]
  let p := (Functor.const I).map q
  let g : F ⟶ (Functor.const I).obj (⊤_ Sp) := ⟨fun _ => terminal.from _,
    fun _ _ _ => terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨r,_,hr⟩ := extendLift p g hF wf (fun _ {_ _} _ ha => ha q hq)
    s hs (fun i => v i ≫ a) (by
      intro i hi
      refine ⟨terminalIsTerminal.hom_ext _ _,fun j h => ?_⟩
      change _ = _ ≫ 𝟙 Y
      rw [Category.comp_id,← Category.assoc,hv i hi j h])
  let d : Cocone F := ⟨Y,r⟩
  exact ⟨Y,a,ht.desc d,ha,fun i hi => (ht.fac d i).trans (hr i hi)⟩

open JointGeometry.Spectra.Specs StableModel Topology Set

open private coneBottom coneApex cone_quot_eq from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

/-- Two maps agreeing on a cofibration, separating every point off its image.
One uses the extended cone track and the other the half-height slice. -/
lemma distinguish {A Y : Sp.{u}} (a : A ⟶ Y) (ha : cof orth a) :
    ∃ (Z : Sp.{u}) (f g : Y ⟶ Z), a ≫ f = a ≫ g ∧
      ∀ n x, orth.map f n x = orth.map g n x → x ∈ range (orth.map a n).hom := by
  have := orthLimits.{u}
  obtain ⟨h,_,_,hh⟩ := liftTrack (U := restriction) orthConcrete orthPowers orthFree
    orthGenerators.some ha (orthData a)
  let r : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have r0 : r ≠ 0 := by intro e; have := congrArg Subtype.val e; norm_num [r] at this
  have r1 : r ≠ 1 := by intro e; have := congrArg Subtype.val e; norm_num [r] at this
  let w := orthSquare (i := a) (j := 𝟙 Y) (f := a) (g := 𝟙 Y) rfl
  refine ⟨_,h r ≫ w.map,w.t.path r,by rw [← Category.assoc,hh]; exact w.path r,?_⟩
  intro n x he
  change orth.map w.map n (orth.map (h r) n x) = coneCylinder (orth.map (𝟙 Y) n) (r,x) at he
  generalize orth.map (h r) n x = y at he
  change mappingCone (orth.map a n) at y
  suffices ∀ z : mappingCone (orth.map a n),
      orth.map w.map n z = coneCylinder (orth.map (𝟙 Y) n) (r,x) →
        x ∈ range (orth.map a n).hom from this y he
  intro z
  induction z using Quot.ind with
  | mk v =>
    let p : orth.obj Y n ⊕ (unitInterval × orth.obj Y n) :=
      Sum.map id (fun z => (z.1,orth.map a n z.2)) v
    have ep : orth.map w.map n (Quot.mk (coneRel (orth.map a n)) v) =
        (Quot.mk (coneRel (orth.map (𝟙 Y) n)) p : mappingCone _) := by cases v <;> rfl
    rw [ep]
    change (Quot.mk (coneRel (orth.map (𝟙 Y) n)) p : mappingCone _) =
      Quot.mk _ (.inr (r,x)) → _
    intro eq
    rcases (cone_quot_eq _ _ _).mp eq with h|h|h
    · unfold p at h
      rcases v with b|⟨s,b⟩
      · simp at h
      · exact ⟨b,congrArg Prod.snd (Sum.inr.inj h)⟩
    · exact (r0 h.2.1).elim
    · have hx : r = 1 ∨ x = (orth.obj Y n).point ∨ (r = 0 ∧ _) := h.2
      exact ⟨_,(orth.map a n).point_eq.trans
        ((hx.resolve_left r1).resolve_right fun h => r0 h.1).symm⟩

lemma directEmbedding (hF : Direct F) (wf : WellFounded ((· < ·) : I → I → Prop))
    (ht : IsColimit t) (i : I) (n : ℕ) :
    IsEmbedding (orth.map (t.ι.app i) n).hom := by
  classical
  choose z _ using fun j => orthConcrete.zero (F.obj j) (F.obj i)
  let v := fun j => if h : j ≤ i then F.map (homOfLE h) else z j
  obtain ⟨Y,a,b,ha,hb⟩ := extendMaps hF wf ht (Iic i) (fun _ _ h e => h.trans e) v
    (by
      intro k hk j h
      rw [show v k = _ from dite_eq_left (show k ≤ i from hk),
        show v j = _ from dite_eq_left (h.le.trans hk),← F.map_comp]
      rfl)
  have e := hb i le_rfl
  simp only [v,dite_eq_left le_rfl,homOfLE_refl,F.map_id,Category.id_comp] at e
  apply IsEmbedding.of_comp (orth.map (t.ι.app i) n).hom.continuous
    (orth.map b n).hom.continuous
  change IsEmbedding (orth.map (t.ι.app i ≫ b) n).hom
  rw [e]
  exact ha n

lemma principal (hF : Direct F) (wf : WellFounded ((· < ·) : I → I → Prop))
    (ht : IsColimit t) (i : I) {Z : Sp.{u}} (g : F.obj i ⟶ Z) :
    ∃ (Y : Sp) (a : Z ⟶ Y) (b : t.pt ⟶ Y),
      (∀ n, IsEmbedding (orth.map a n).hom) ∧ t.ι.app i ≫ b = g ≫ a := by
  classical
  choose z _ using fun j => orthConcrete.zero (F.obj j) Z
  let v := fun j => if h : j ≤ i then F.map (homOfLE h) ≫ g else z j
  obtain ⟨Y,a,b,ha,hb⟩ := extendMaps hF wf ht (Iic i) (fun _ _ h e => h.trans e) v
    (by
      intro k hk j h
      dsimp only [v]
      rw [dite_eq_left (show k ≤ i from hk),dite_eq_left (h.le.trans hk),← Category.assoc,
        ← F.map_comp]
      rfl)
  have e := hb i le_rfl
  simp only [v,dite_eq_left le_rfl,homOfLE_refl,F.map_id,Category.id_comp] at e
  exact ⟨Y,a,b,ha,e⟩

lemma least (hF : Direct F) (wf : WellFounded ((· < ·) : I → I → Prop))
    (ht : IsColimit t) (n : ℕ) (i : I) (x : orth.obj (F.obj i) n)
    (hx : orth.map (t.ι.app i) n x ≠ (orth.obj t.pt n).point)
    (hi : ∀ k, k < i → orth.map (t.ι.app i) n x ∉ range (orth.map (t.ι.app k) n).hom)
    (j : I) (y : orth.obj (F.obj j) n)
    (he : orth.map (t.ι.app j) n y = orth.map (t.ι.app i) n x) : i ≤ j := by
  classical
  by_contra h
  obtain ⟨l,a,⟨hl⟩,ha,e⟩ := hF i
  obtain ⟨Z,f,g,hfg,sep⟩ := distinguish a ha
  obtain ⟨Y,u,b,hu,hb⟩ := principal hF wf ht i g
  let v := fun k => if p : k = i then F.map (eqToHom p) ≫ f ≫ u else t.ι.app k ≫ b
  have vi : v i = f ≫ u := by simp [v]
  obtain ⟨W,w,d,hw,hd⟩ := extendMaps hF wf ht {k | ¬ i < k}
    (fun _ _ h e l => e (l.trans_le h)) v (by
      intro k hk m hm
      have l : m ≠ i := fun eq => hk (eq ▸ hm)
      rw [show v m = t.ι.app m ≫ b from dite_eq_right l]
      by_cases q : k = i
      · subst k
        rw [vi,← e ⟨m,hm⟩,Category.assoc,← Category.assoc a,hfg,
          Category.assoc a,← hb,← Category.assoc,← Category.assoc,e,t.w]
      · rw [show v k = t.ι.app k ≫ b from dite_eq_right q,← Category.assoc,t.w])
  have di := hd i (lt_irrefl i)
  have dj := hd j (fun hij => h hij.le)
  rw [vi] at di
  rw [show v j = t.ι.app j ≫ b from dite_eq_right (fun e => h (le_of_eq e.symm))] at dj
  have eq : orth.map f n x = orth.map g n x := by
    apply (hu n).injective
    apply (hw n).injective
    change orth.map ((f ≫ u) ≫ w) n x = orth.map ((g ≫ u) ≫ w) n x
    rw [← di,← hb,Category.assoc,orth.comp,orth.comp (t.ι.app i)]
    change orth.map d n (orth.map (t.ι.app i) n x) =
      orth.map (b ≫ w) n (orth.map (t.ι.app i) n x)
    rw [← he]
    exact congrArg (fun r => orth.map r n y) (dj.trans (Category.assoc _ _ _))
  obtain ⟨z,rfl⟩ := sep n x eq
  rcases (Quillen.finalOn (orthFinal _) l hl).1 n z with rfl|⟨k,q,rfl⟩
  · exact hx ((congrArg (orth.map (t.ι.app i) n) (orth.map a n).point_eq).trans
      (orth.map (t.ι.app i) n).point_eq)
  · apply hi k.val k.property
    refine ⟨q,?_⟩
    exact congrArg (fun r => orth.map r n q) (show t.ι.app k.val =
      (l.ι.app k ≫ a) ≫ t.ι.app i by rw [e,t.w])

lemma directUnion (hF : Direct F) (wf : WellFounded ((· < ·) : I → I → Prop))
    (fin : ∀ i : I, (Iic i).Finite) (ht : IsColimit t) (n : ℕ) :
    Nonempty (StableConesSpec.CellUnion (restriction.mapCocone t) n) := by
  classical
  obtain ⟨cover,closed⟩ := Quillen.finalOn (orthFinal F) t ht
  let X := orth.obj t.pt n
  let m := fun i => (orth.map (t.ι.app i) n).hom
  let o : I := Classical.arbitrary _
  have label (x : X) : ∃ i : I, x ∈ range (m i) ∧
      ∀ j, x ∈ range (m j) → i ∈ insert o (Iic j) := by
    rcases cover n x with eq|⟨k,y,e⟩
    · exact ⟨o,⟨_,(orth.map (t.ι.app o) n).point_eq.trans eq.symm⟩,
        fun _ _ => Or.inl rfl⟩
    by_cases hx : x = X.point
    · exact ⟨o,⟨_,(orth.map (t.ι.app o) n).point_eq.trans hx.symm⟩,
        fun _ _ => Or.inl rfl⟩
    obtain ⟨i,⟨z,ez⟩,h⟩ := wf.has_min {j | x ∈ range (m j)} ⟨k,y,e⟩
    refine ⟨i,⟨z,ez⟩,?_⟩
    rintro j ⟨w,ew⟩
    exact Or.inr (least hF wf ht n i z (fun he => hx (ez.symm.trans he))
      (fun l hl hh => h l (show x ∈ range (m l) from ez ▸ hh) hl) j w (ew.trans ez.symm))
  choose cell hc hb using label
  refine ⟨⟨fun i => directEmbedding hF wf ht i n,I,cell,?_,?_⟩⟩
  · intro i
    refine ⟨i,?_⟩
    intro x hx
    change cell x = i at hx
    subst i
    exact hc x
  · intro s hs
    apply closed n
    intro j
    have mem (x) : m j x ∈ cell ⁻¹' insert o (Iic j) := hb _ j (mem_range_self x)
    exact (hs _ ((fin j).insert o)).preimage ((m j).continuous.subtype_mk mem)

lemma directTensor [MonoidalCategory Sp.{u}] [MonoidalClosed Sp.{u}]
    (Y : Sp.{u}) (hY : ∀ {A B : Sp.{u}} (i : A ⟶ B), cof orth i →
      cof orth ((tensorLeft Y).map i)) (hF : Direct F) : Direct (F ⋙ tensorLeft Y) := by
  intro i
  obtain ⟨l,a,⟨hl⟩,ha,e⟩ := hF i
  refine ⟨(tensorLeft Y).mapCocone l,_,⟨isColimitOfPreserves _ hl⟩,hY a ha,?_⟩
  intro j
  exact ((tensorLeft Y).map_comp _ _).symm.trans (congrArg (tensorLeft Y).map (e j))
end Direct

section Construction
open LevelModel
variable {F : I ⥤ Sp.{u}}

lemma directCof (hF : Direct F) (wf : WellFounded ((· < ·) : I → I → Prop))
    {t : Cocone F} (ht : IsColimit t) {A : Sp.{u}} (hA : IsInitial A) :
    cof orth (hA.to t.pt) := by
  intro B C q hq
  constructor
  intro a b sq
  choose v _ using fun i => orthConcrete.zero (F.obj i) B
  obtain ⟨r,hr,_⟩ := extendLift ((Functor.const I).map q) (t.ι ≫ (Functor.const I).map b)
    hF wf (fun _ {_ _} _ h => h q hq) ∅ (fun _ _ _ h => h.elim) v (fun _ h => h.elim)
  let c : Cocone F := ⟨B,r⟩
  refine ⟨⟨ht.desc c,hA.hom_ext _ _,?_⟩⟩
  apply ht.hom_ext
  intro i
  rw [← Category.assoc, ht.fac]
  exact NatTrans.congr_app hr i

lemma directModel [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    [SymmetricCategory Sp.{u}] [MonoidalClosed Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]
    (box : DerivedSmash.BoxLaw Sp.{u}) (hc : cofibrations Sp.{u} = cof orth)
    (e : O.{u} ≌ H.{u}) (X : H.{u}) (wf : WellFounded ((· < ·) : I → I → Prop))
    (fin : ∀ i : I, (Set.Iic i).Finite)
    (hF : Direct F) (cf : ∀ i, IsCofibrant (F.obj i))
    (cell : ∀ i, Cell ((orthQ ⋙ e.functor).obj (F.obj i)))
    {t : Cocone F} (ht : IsColimit t)
    (hx : Nonempty ((orthQ ⋙ e.functor).obj t.pt ≅ X)) : Models e X := by
  have co : IsCofibrant t.pt := by
    rw [isCofibrant_iff,cofibration_iff,hc]
    exact directCof hF wf ht initialIsInitial
  let G : I ⥤ CO.{u} := {
    obj := fun i => ⟨F.obj i,cf i⟩
    map := fun f => CofibrantObject.homMk (F.map f)
    map_id := fun i => ObjectProperty.hom_ext _ (F.map_id i)
    map_comp := fun f g => ObjectProperty.hom_ext _ (F.map_comp f g) }
  let s : Cocone G := {
    pt := ⟨t.pt,co⟩
    ι := { app := fun i => CofibrantObject.homMk (t.ι.app i)
           naturality := fun _ _ f => ObjectProperty.hom_ext _ (t.ι.naturality f) } }
  refine ⟨I,‹PartialOrder I›,‹IsDirectedOrder I›,‹Nonempty I›,G,s,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact directProjective hc hF wf
  · exact ⟨ht⟩
  · exact cell
  · exact hx
  · exact directUnion hF wf fin ht
  intro Y n
  have hY {A B : Sp.{u}} (i : A ⟶ B) (hi : cof orth i) :
      cof orth ((tensorLeft Y.obj).map i) := by
    rw [← hc,← cofibration_iff] at hi ⊢
    exact (DerivedSmash.leftTensor box Y.obj Y.property _ hi).1
  exact directUnion (directTensor _ hY hF) wf fin (isColimitOfPreserves (tensorLeft Y.obj) ht) n
end Construction

open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open StableModel LevelModel

abbrev K := restriction.{u} ⋙ L

lemma weakIso {A B : Sp.{u}} (f : A ⟶ B) (hf : orthWeak f) : IsIso (K.map f) :=
  convenientStableEquivalence.Q_inverts (restriction.map f) hf

lemma coneOfZero {A B : ConvenientSpectrum.{u}} (f : A ⟶ B)
    (ha : IsZero (L.obj A)) : IsIso (L.map (convenientCofiberInclusion f)) := by
  obtain ⟨e,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{u}
  have hs : IsZero (L.obj (convenientSuspension A)) :=
    (e.functor.map_isZero ha).of_iso (α.app A)
  obtain ⟨h,k,_⟩ := Triangles.exactness (inferInstance : Preadditive H) f
  apply isIso_of_yoneda_map_bijective
  intro T
  constructor
  · intro x y eq
    obtain ⟨z,hz⟩ := ((h T).2 (x-y)).mp (by
      dsimp only; rw [Preadditive.sub_comp,sub_eq_zero]; exact eq)
    exact sub_eq_zero.mp (hz.symm.trans ((congrArg (· ≫ L.map f) (ha.eq_of_tgt z 0)).trans
      zero_comp))
  · intro x
    exact ((k T).2 x).mp (hs.eq_of_tgt _ _)

lemma boundaryIso {A B : ConvenientSpectrum.{u}} (f : A ⟶ B)
    (hb : IsZero (L.obj B)) : IsIso (L.map (convenientBoundary f)) := by
  obtain ⟨_,h,_⟩ := Triangles.exactness (inferInstance : Preadditive H) f
  obtain ⟨s,hs⟩ := Triangles.splitBoundary f (hb.eq_of_tgt _ _)
  apply isIso_of_yoneda_map_bijective
  intro T
  constructor
  · intro x y eq
    obtain ⟨z,hz⟩ := ((h T).2 (x-y)).mp (by
      dsimp only; rw [Preadditive.sub_comp,sub_eq_zero]; exact eq)
    exact sub_eq_zero.mp (hz.symm.trans ((congrArg (· ≫ L.map (convenientCofiberInclusion f))
      (hb.eq_of_tgt z 0)).trans zero_comp))
  · exact fun x => ⟨x ≫ s,by dsimp only; rw [Category.assoc,hs,Category.comp_id]⟩

lemma conePushIso {A B Y Z : Sp.{u}} {f : A ⟶ Y} {a : A ⟶ B} {g : Y ⟶ Z} {b : B ⟶ Z}
    (sq : IsPushout f a g b) (hf : cof orth f) (hb : IsZero (K.obj B)) :
    Nonempty (K.obj Z ≅ L.obj (convenientMappingCofiber (restriction.map f))) := by
  have := orthLimits.{u}
  obtain ⟨v,hv,h₀,hh⟩ := liftTrack (U := restriction) orthConcrete orthPowers orthFree
    orthGenerators.some hf (orthData f)
  let w := orthSquare sq.w
  have hw : orthWeak w.map :=
    JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence _
      (coneWeak orthConcrete orthPowers sq w v hv h₀ hh)
  have := weakIso _ hw
  have := coneOfZero (restriction.map b) hb
  exact ⟨asIso (L.map (convenientCofiberInclusion (restriction.map b))) ≪≫
    (L.mapIso (Triangles.reflCone (restriction.map b))).symm ≪≫
    (asIso (K.map w.map)).symm ≪≫ L.mapIso (Triangles.reflCone (restriction.map f))⟩

def Extension {A B : Sp.{u}} (a : A ⟶ B) : Prop :=
  cof orth a ∧ ∀ {Y Z : Sp} {f : A ⟶ Y} {g : Y ⟶ Z} {b : B ⟶ Z},
    IsPushout a f b g → Cell (K.obj Y) → Cell (K.obj Z)

lemma cobase {A B Y Z : Sp.{u}} {a : A ⟶ B} {f : A ⟶ Y} {g : Y ⟶ Z} {b : B ⟶ Z}
    (sq : IsPushout a f b g) (ha : cof orth a) : cof orth g :=
  MorphismProperty.of_isPushout (P := (fib orth ⊓ weak orth).llp) sq.flip ha

lemma Extension.push {A B Y Z : Sp.{u}} {a : A ⟶ B} {f : A ⟶ Y} {g : Y ⟶ Z} {b : B ⟶ Z}
    (ha : Extension a) (sq : IsPushout a f b g) : Extension g :=
  ⟨cobase sq ha.1,fun t h => ha.2 (sq.paste_vert t) h⟩


section Attach
variable [ModelCategory Sp.{u}] (hw : weakEquivalences Sp.{u} = orthWeak)
    (hc : cofibrations Sp.{u} = cof orth)

include hw hc in
lemma pushCone {A B Y Z : Sp.{u}} {a : A ⟶ B} {f : A ⟶ Y} {g : Y ⟶ Z} {b : B ⟶ Z}
    (sq : IsPushout a f b g) (ha : cof orth a) (hb : IsZero (K.obj B)) :
    ∃ (W : Sp) (i : A ⟶ W), Nonempty (K.obj W ≅ K.obj Y) ∧
      Nonempty (K.obj Z ≅ L.obj (convenientMappingCofiber (restriction.map i))) := by
  let r := MorphismProperty.factorizationData (cofibrations Sp) (trivialFibrations Sp) f
  have hi : cof orth r.i := by rw [← hc]; exact r.hi
  have hp : orthWeak r.p := by rw [← hw]; exact r.hp.2
  have := weakIso _ hp
  let s := IsPushout.of_hasPushout a r.i
  let q := pushout.desc b (r.p ≫ g) (show a ≫ b = r.i ≫ r.p ≫ g by
    rw [← Category.assoc,r.fac,sq.w])
  have left : IsPushout (pushout.inr a r.i) r.p q g := by
    apply IsPushout.of_top _ (pushout.inr_desc _ _ _) s
    rw [show pushout.inl a r.i ≫ q = b from pushout.inl_desc _ _ _,r.fac]
    exact sq
  have := weakIso q (orthProper left (cobase s ha) hp)
  obtain ⟨u⟩ := conePushIso s.flip hi hb
  exact ⟨_,r.i,⟨asIso (K.map r.p)⟩,⟨(asIso (K.map q)).symm ≪≫ u⟩⟩

include hw hc in
lemma attach {A B : Sp.{u}} {a : A ⟶ B} (ha : cof orth a)
    (hs : Sphere (K.obj A)) (hb : IsZero (K.obj B)) : Extension a := by
  refine ⟨ha,?_⟩
  intro Y Z f g b sq h
  obtain ⟨W,i,⟨w⟩,⟨u⟩⟩ := pushCone hw hc sq ha hb
  exact (Cell.attach (restriction.map i) hs (h.iso w.symm)).iso u.symm

open private forwardShift_convenientShift from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
variable [K.{u}.IsLocalization (weakEquivalences _)]

def terminalInitial {Z : Sp.{u}} (hZ : IsInitial Z) : IsTerminal Z := by
  choose z hz using fun A => orthConcrete.zero A Z
  apply IsTerminal.ofUniqueHom z
  intro Y f
  have e := hZ.hom_ext (𝟙 Z) (z Z)
  rw [← Category.comp_id f,e]
  exact orthConcrete.ext (fun n x => (hz _ n _).trans (hz _ n _).symm)

lemma zeroInitial {Z : Sp.{u}} (hZ : IsInitial Z) : IsZero (K.obj Z) := by
  have : IsIso (initial.to Z) := isIso_of_isInitial initialIsInitial hZ _
  have : IsCofibrant Z := (isCofibrant_iff _).mpr inferInstance
  have : IsIso (terminal.from Z) := isIso_of_isTerminal (terminalInitial hZ) terminalIsTerminal _
  have : IsFibrant Z := (isFibrant_iff _).mpr inferInstance
  apply (IsZero.iff_id_eq_zero _).mpr
  obtain ⟨f,hf⟩ := map_surjective_of_isLocalization K Z Z 0
  rw [← hf,hZ.hom_ext f (𝟙 _),K.map_id]

lemma repCof (A : H.{u}) : ∃ Y : Sp.{u}, IsCofibrant Y ∧ Nonempty (K.obj Y ≅ A) := by
  have := Localization.essSurj (CofibrantObject.ι ⋙ K.{u}) (weakEquivalences _)
  exact ⟨_,((CofibrantObject.ι ⋙ K).objPreimage A).property,
    ⟨(CofibrantObject.ι ⋙ K).objObjPreimageIso A⟩⟩

include hw hc in
lemma basedGenerator {A : H.{u}} (ha : Sphere A) :
    ∃ (Z Y : Sp.{u}) (i : Z ⟶ Y), Nonempty (IsInitial Z) ∧ Extension i ∧
      Nonempty (K.obj Y ≅ A) := by
  obtain ⟨S,j,hS,⟨u⟩⟩ := ha
  obtain ⟨W,hW,⟨w⟩⟩ := repCof (L.obj (convenientShift (j-1) S))
  have hs : Sphere (K.obj W) := ⟨S,j-1,hS,⟨w⟩⟩
  let Z := ⊥_ Sp.{u}
  have hZ : IsInitial Z := initialIsInitial
  let f := (terminalInitial hZ).from W
  let r := MorphismProperty.factorizationData (cofibrations Sp) (trivialFibrations Sp) f
  have hi : cof orth r.i := by rw [← hc]; exact r.hi
  have hp : orthWeak r.p := by rw [← hw]; exact r.hp.2
  have := weakIso _ hp
  have hz := zeroInitial hZ
  have hb := hz.of_iso (asIso (K.map r.p))
  let sq := IsPushout.of_hasPushout r.i f
  obtain ⟨V,b,⟨v⟩,⟨c⟩⟩ := pushCone hw hc sq hi hb
  have := boundaryIso (restriction.map b) (hz.of_iso v)
  obtain ⟨T,⟨α⟩,⟨β⟩⟩ := Triangles.suspensionEquivalence.{u}
  refine ⟨Z,_,_,⟨hZ⟩,(attach hw hc hi hs hb).push sq,
    ⟨c ≪≫ asIso (L.map (convenientBoundary (restriction.map b))) ≪≫
      α.app _ ≪≫ T.functor.mapIso w ≪≫ (β.app _).symm ≪≫ ?_ ≪≫ u.symm⟩⟩
  exact L.mapIso (eqToIso (by
    rw [forwardShift_convenientShift,sub_add_cancel]))

include hw hc in
lemma prepend {Y B Z : Sp.{u}} {a : Y ⟶ B} {b : B ⟶ Z}
    (ha : trivialCofibrations Sp a) (hb : Extension b) : Extension (a ≫ b) := by
  refine ⟨?_,?_⟩
  · rw [← hc]
    exact (cofibrations Sp).comp_mem _ _ ha.1 (hc.symm ▸ hb.1)
  intro V W f g k sq h
  let s := IsPushout.of_hasPushout a f
  have hw' : orthWeak (pushout.inr a f) := by
    rw [← hw]
    exact (MorphismProperty.of_isPushout (P := trivialCofibrations Sp) s.flip ha).2
  have := weakIso _ hw'
  let m := pushout.desc (b ≫ k) g (show a ≫ b ≫ k = f ≫ g by rw [← Category.assoc,sq.w])
  have t : IsPushout b (pushout.inl a f) k m := by
    apply IsPushout.of_left _ (pushout.inl_desc _ _ _).symm s
    rw [show pushout.inr a f ≫ m = g from pushout.inr_desc _ _ _]
    exact sq
  exact hb.2 t (h.iso (asIso (K.map (pushout.inr a f))))

include hw hc in
lemma kill {Y T : Sp.{u}} [IsFibrant T] (v : Y ⟶ T) {A : H.{u}} (ha : Sphere A)
    (y : A ⟶ K.obj Y) (hy : y ≫ K.map v = 0) :
    ∃ (Z : Sp) (i : Y ⟶ Z) (g : Z ⟶ T), Extension i ∧ i ≫ g = v ∧ y ≫ K.map i = 0 := by
  obtain ⟨U,hu,⟨u⟩⟩ := repCof A
  let r := MorphismProperty.factorizationData (trivialCofibrations Sp) (fibrations Sp) v
  have := isFibrant_of_fibration r.p
  have hw' : orthWeak r.i := by rw [← hw]; exact r.hi.2
  have := weakIso _ hw'
  obtain ⟨f,hf⟩ := map_surjective_of_isLocalization K U r.Z (u.hom ≫ y ≫ K.map r.i)
  let O := ⊥_ Sp.{u}
  have hO : IsInitial O := initialIsInitial
  let b := MorphismProperty.factorizationData (cofibrations Sp) (trivialFibrations Sp)
    ((terminalInitial hO).from U)
  have hi : cof orth b.i := by rw [← hc]; exact b.hi
  have hp : orthWeak b.p := by rw [← hw]; exact b.hp.2
  have := weakIso _ hp
  have hb := (zeroInitial hO).of_iso (asIso (K.map b.p))
  let q := b.p ≫ hO.to T
  have he : RightHomotopyRel (b.i ≫ q) (f ≫ r.p) := by
    apply (RightHomotopyRel.iff_map_eq K U T).mpr
    rw [K.map_comp b.i,K.map_comp f,hf,Category.assoc,Category.assoc,← K.map_comp r.i,r.fac,hy,
      comp_zero,hb.eq_of_tgt (K.map b.i) 0,zero_comp]
  obtain ⟨P,hP,⟨l⟩⟩ := he.exists_good_pathObject
  obtain ⟨m,l',hm⟩ := l.homotopy_extension b.i q rfl
  have em : b.i ≫ m = f ≫ r.p := by
    rw [← l'.h₁,← Category.assoc,hm,l.h₁]
  let s := IsPushout.of_hasPushout b.i f
  have hs : Sphere (K.obj U) := by
    obtain ⟨S,j,hS,⟨d⟩⟩ := ha
    exact ⟨S,j,hS,⟨u ≪≫ d⟩⟩
  refine ⟨_,r.i ≫ pushout.inr b.i f,pushout.desc m r.p em,
    prepend hw hc r.hi ((attach hw hc hi hs hb).push s),by rw [Category.assoc,
      pushout.inr_desc,r.fac],?_⟩
  apply (cancel_epi u.hom).mp
  rw [K.map_comp,← Category.assoc y,← Category.assoc,← hf,← K.map_comp,← s.w,
    K.map_comp,hb.eq_of_tgt (K.map b.i) 0,zero_comp,comp_zero]
end Attach

section Add
variable [ModelCategory Sp.{u}] (hw : weakEquivalences Sp.{u} = orthWeak)
    (hc : cofibrations Sp.{u} = cof orth) [K.{u}.IsLocalization (weakEquivalences _)]
include hw hc in
lemma addClass {Y T : Sp.{u}} [IsFibrant T] (v : Y ⟶ T) {A : H.{u}} (ha : Sphere A)
    (x : A ⟶ K.obj T) :
    ∃ (Z : Sp) (i : Y ⟶ Z) (g : Z ⟶ T), Extension i ∧ i ≫ g = v ∧
      ∃ y : A ⟶ K.obj Z, y ≫ K.map g = x := by
  obtain ⟨O,B,a,⟨hO⟩,ha,⟨w⟩⟩ := basedGenerator hw hc ha
  have : IsCofibrant B := by
    have : IsIso (initial.to O) := isIso_of_isInitial initialIsInitial hO _
    have : IsCofibrant O := (isCofibrant_iff _).mpr inferInstance
    have : Cofibration a := (cofibration_iff _).mpr (hc.symm ▸ ha.1)
    exact isCofibrant_of_cofibration a
  obtain ⟨m,hm⟩ := map_surjective_of_isLocalization K B T (w.hom ≫ x)
  let f := hO.to Y
  let h := hO.hom_ext (a ≫ m) (f ≫ v)
  refine ⟨_,_,pushout.desc m v h,ha.push (IsPushout.of_hasPushout a f),
    pushout.inr_desc _ _ _,w.inv ≫ K.map (pushout.inl a f),?_⟩
  rw [Category.assoc,← K.map_comp,pushout.inl_desc,hm,w.inv_hom_id_assoc]
end Add

abbrev Sph := DegreeLocalization.sphere.{u}
abbrev Letter := Σ j k : ℤ, (P.{u} j).obj (Sph k)
abbrev Code := List Letter.{u}

lemma wordSphere {Y : H.{u}} (hy : Sphere Y) (j : ℤ) :
    ∃ f : (Sph j ⟶ Y) → Letter.{u}, Function.Injective f := by
  obtain ⟨S,k,hS,⟨a⟩⟩ := hy
  have st : S = Triangles.sphereSeq := by
    generalize ht : Triangles.sphereSeq.{u} = T
    have eq : S.obj = T.obj := by rw [← ht]; exact hS
    cases S; cases T; congr
  subst S
  obtain ⟨e,_⟩ := DegreeLocalization.represent.{u} j
  refine ⟨fun x => ⟨j,k,e _ (x ≫ a.hom)⟩,?_⟩
  intro x y h
  exact (cancel_mono a.hom).mp ((e _).injective
    (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2))

lemma words {Y : H.{u}} (hy : Cell Y) (j : ℤ) :
    ∃ f : (Sph j ⟶ Y) → Code.{u}, Function.Injective f := by
  induction hy with
  | zero h => exact ⟨fun _ => [],fun _ _ _ => h.eq_of_tgt _ _⟩
  | sphere h =>
    obtain ⟨f,hf⟩ := wordSphere h j
    exact ⟨fun x => [f x],fun x y h => hf (List.cons.inj h).1⟩
  | iso _ a ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨fun x => f (x ≫ a.inv),fun x y h => (cancel_mono _).mp (hf h)⟩
  | @attach X Y f hx _ ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨k,hk⟩ := wordSphere (Compactness.sphereSusp hx) j
    let i := L.map (convenientCofiberInclusion f)
    let d := L.map (convenientBoundary f)
    let b := fun x : Sph j ⟶ _ => x ≫ d
    let r := Function.invFun b
    have ex (x : Sph j ⟶ L.obj (convenientMappingCofiber f)) :
        ∃ y, y ≫ i = x - r (b x) := by
      apply (((Triangles.exactness (inferInstance : Preadditive H) f).2.1 _).2 _).mp
      change (x - r (b x)) ≫ d = 0
      rw [Preadditive.sub_comp,sub_eq_zero]
      exact (Function.invFun_eq (f := b) ⟨x,rfl⟩).symm
    choose a ha using ex
    refine ⟨fun x => k (b x) :: g (a x),?_⟩
    intro x y h
    obtain ⟨h₁,h₂⟩ := List.cons.inj h
    have eq := congrArg (· ≫ i) (hg h₂)
    rw [ha,ha,hk h₁] at eq
    exact sub_left_injective eq

open Classical in
def readWord (Y : H.{u}) (j : ℤ) : Code.{u} → (Sph j ⟶ Y) :=
  if h : Cell Y then Function.invFun (words h j).choose else fun _ => 0

lemma readSurj {Y : H.{u}} (hy : Cell Y) (j : ℤ) : Function.Surjective (readWord Y j) := by
  rw [readWord,dite_eq_left hy]
  exact Function.invFun_surjective (words hy j).choose_spec

def Cellular (F : I ⥤ Sp.{u}) : Prop :=
  ∀ i, ∃ (l : Cocone (below i ⋙ F)) (a : l.pt ⟶ F.obj i),
    Nonempty (IsColimit l) ∧ Extension a ∧
    ∀ j : Set.Iio i, l.ι.app j ≫ a = F.map (homOfLE j.property.le)

lemma Cellular.direct {F : I ⥤ Sp.{u}} (h : Cellular F) : Direct F := by
  intro i
  obtain ⟨l,a,hl,ha,e⟩ := h i
  exact ⟨l,a,hl,ha.1,e⟩

section Finite
open Set
variable {F : I ⥤ Sp.{u}}

def sub (s : Set I) : s ⥤ I :=
  (show Monotone (fun j : s => j.val) from fun _ _ h => h).functor

lemma peel {s : Set I} (hs : IsLowerSet s) (i : I) (hi : i ∈ s)
    (mx : ∀ j ∈ s, i ≤ j → j ≤ i)
    {l : Cocone (below i ⋙ F)} {a : l.pt ⟶ F.obj i}
    (hl : IsColimit l) (e : ∀ j : Iio i, l.ι.app j ≫ a = F.map (homOfLE j.property.le))
    {d : Cocone (sub (s \ {i}) ⋙ F)} (hd : IsColimit d)
    {c : Cocone (sub s ⋙ F)} (hc : IsColimit c) :
    ∃ (f : l.pt ⟶ d.pt) (b : d.pt ⟶ c.pt), IsPushout a f (c.ι.app ⟨i,hi⟩) b := by
  classical
  let emb : Iio i → ↥(s \ {i}) := fun j => ⟨j.val,hs j.property.le hi,j.property.ne⟩
  let incl : ↥(s \ {i}) → ↥s := fun j => ⟨j.val,j.property.1⟩
  let p : Cocone (below i ⋙ F) := {
    pt := d.pt
    ι := {app := fun j => d.ι.app (emb j)
          naturality := fun j k g => d.ι.naturality (show emb j ⟶ emb k from homOfLE (leOfHom g))} }
  let q : Cocone (sub (s \ {i}) ⋙ F) := {
    pt := c.pt
    ι := {app := fun j => c.ι.app (incl j)
          naturality := fun j k g => c.ι.naturality (show incl j ⟶ incl k from homOfLE (leOfHom g))} }
  let f := hl.desc p
  let b := hd.desc q
  have ef (j) : l.ι.app j ≫ f = d.ι.app (emb j) := hl.fac p j
  have eb (j) : d.ι.app j ≫ b = c.ι.app (incl j) := hd.fac q j
  let m : s := ⟨i,hi⟩
  refine ⟨f,b,IsPushout.mk' ?_ ?_ ?_⟩
  · apply hl.hom_ext
    intro j
    rw [← Category.assoc,e,← Category.assoc,ef,eb]
    exact c.w (show incl (emb j) ⟶ m from homOfLE j.property.le)
  · intro T u v eu ev
    apply hc.hom_ext
    intro j
    by_cases h : j.val = i
    · have hj : j = m := Subtype.ext h
      subst j
      exact eu
    · let k : ↥(s \ {i}) := ⟨j.val,j.property,h⟩
      change c.ι.app (incl k) ≫ u = c.ι.app (incl k) ≫ v
      rw [← eb,Category.assoc,Category.assoc,ev]
  · intro T u v huv
    let w (j : s) : F.obj j.val ⟶ T :=
      if h : j.val = i then F.map (eqToHom h) ≫ u else d.ι.app ⟨j.val,j.property,h⟩ ≫ v
    have wm : w m = u := by simp [w,m]
    have wo (j : ↥(s \ {i})) : w (incl j) = d.ι.app j ≫ v :=
      dite_eq_right (show j.val ≠ i from j.property.2)
    have nat (j k : s) (g : j ⟶ k) : F.map ((sub s).map g) ≫ w k = w j := by
      have h : j.val ≤ k.val := leOfHom g
      by_cases hj : j.val = i
      · have eq : j = k := Subtype.ext (le_antisymm h (hj.symm ▸ mx k.val k.property (hj ▸ h)))
        subst k
        rw [Subsingleton.elim g (𝟙 _),(sub s).map_id,F.map_id,Category.id_comp]
      let j' : ↥(s \ {i}) := ⟨j.val,j.property,hj⟩
      rw [show w j = d.ι.app j' ≫ v from wo j']
      by_cases hk : k.val = i
      · have eq : k = m := Subtype.ext hk
        subst k
        let z : Iio i := ⟨j.val,lt_of_le_of_ne h hj⟩
        rw [wm,Subsingleton.elim ((sub s).map g) (homOfLE z.property.le),
          ← e z,Category.assoc,huv,← Category.assoc,ef]
      · let k' : ↥(s \ {i}) := ⟨k.val,k.property,hk⟩
        rw [show w k = d.ι.app k' ≫ v from wo k']
        exact d.w_assoc (show j' ⟶ k' from homOfLE h) v
    let r : Cocone (sub s ⋙ F) :=
      ⟨T,⟨w,fun j k g => (nat j k g).trans (Category.comp_id _).symm⟩⟩
    refine ⟨hc.desc r,(hc.fac r m).trans wm,?_⟩
    apply hd.hom_ext
    intro j
    rw [← Category.assoc,eb,hc.fac]
    exact wo j

variable [ModelCategory Sp.{u}] [K.{u}.IsLocalization (weakEquivalences _)]
    (hc : cofibrations Sp.{u} = cof orth)

include hc in
lemma finiteLower (hF : Cellular F) (s : Set I) (hs : IsLowerSet s) (fin : s.Finite)
    (c : Cocone (sub s ⋙ F)) (h : IsColimit c) : Cell (K.obj c.pt) ∧ IsCofibrant c.pt := by
  classical
  by_cases ne : s.Nonempty
  · obtain ⟨i,hi,mx⟩ := fin.exists_maximal ne
    have low : IsLowerSet (s \ {i}) := by
      intro b a he h
      refine ⟨hs he h.1,?_⟩
      intro e
      change a = i at e
      subst a
      exact h.2 (le_antisymm (mx h.1 he) he)
    let d := (orthFinal (sub (s \ {i}) ⋙ F)).s
    have hd : IsColimit d := (orthFinal _).hc
    obtain ⟨cell,co⟩ := finiteLower hF (s \ {i}) low fin.sdiff d hd
    obtain ⟨l,a,⟨hl⟩,ha,e⟩ := hF i
    obtain ⟨f,b,sq⟩ := peel hs i hi (fun _ h => mx h) hl e hd h
    have : Cofibration b := (cofibration_iff _).mpr (hc.symm ▸ cobase sq ha.1)
    exact ⟨ha.2 sq cell,isCofibrant_of_cofibration b⟩
  · have empty : IsEmpty s := ⟨fun x => ne ⟨_,x.property⟩⟩
    have h0 : IsInitial c.pt := IsInitial.ofUniqueHom
      (fun Y => h.desc ⟨Y,⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩⟩)
      (fun _ _ => h.hom_ext fun i => isEmptyElim i)
    have : IsIso (initial.to c.pt) := isIso_of_isInitial initialIsInitial h0 _
    exact ⟨.zero (zeroInitial h0),(isCofibrant_iff _).mpr inferInstance⟩
termination_by s.ncard
decreasing_by exact Set.ncard_sdiff_singleton_lt_of_mem hi fin

include hc in
lemma finiteStage (hF : Cellular F) (fin : ∀ i : I, (Iic i).Finite) (i : I) :
    Cell (K.obj (F.obj i)) ∧ IsCofibrant (F.obj i) := by
  let c : Cocone (sub (Iic i) ⋙ F) := {
    pt := F.obj i
    ι := {app := fun j => F.map (homOfLE j.property)
          naturality := by
            intro j k f
            change F.map _ ≫ F.map _ = _ ≫ 𝟙 _
            rw [← F.map_comp,Category.comp_id]
            rfl} }
  apply finiteLower hc hF (Iic i) (fun _ _ a b => a.trans b) (fin i) c
  let m : Iic i := ⟨i,le_rfl⟩
  refine {
    desc := fun d => d.ι.app m
    fac := fun d j => d.w (show j ⟶ m from homOfLE j.property)
    uniq := ?_ }
  intro d f h
  have eq := h m
  change F.map (𝟙 i) ≫ f = _ at eq
  rwa [F.map_id,Category.id_comp] at eq
end Finite

/- Each finite subset has a fresh successor for every request. The greatest
time stamp recovers both the request and the original subset. -/
section Schedule
open Classical
variable (B : Type u)

abbrev Stages := Finset (ℕ × B)
def advance (a : Stages B × B) : Stages B :=
  insert (a.1.sup Prod.fst + 1,a.2) a.1

lemma smaller (a : Stages B × B) : a.1 < advance B a := by
  apply Finset.ssubset_insert
  exact fun h => (Nat.not_succ_le_self _) (Finset.le_sup (f := Prod.fst) h)

lemma advanceInj : Function.Injective (advance B) := by
  rintro ⟨s,b⟩ ⟨t,c⟩ h
  let p := (s.sup Prod.fst + 1,b)
  let q := (t.sup Prod.fst + 1,c)
  change insert p s = insert q t at h
  have pm : p ∈ insert q t := h ▸ Finset.mem_insert_self _ _
  have qm : q ∈ insert p s := h.symm ▸ Finset.mem_insert_self _ _
  have eq : p = q := by
    by_contra ne
    have x : s.sup Prod.fst + 1 ≤ t.sup Prod.fst :=
      Finset.le_sup (f := Prod.fst) ((Finset.mem_insert.mp pm).resolve_left ne)
    have y : t.sup Prod.fst + 1 ≤ s.sup Prod.fst :=
      Finset.le_sup (f := Prod.fst) ((Finset.mem_insert.mp qm).resolve_left (Ne.symm ne))
    omega
  have hs : p ∉ s := fun h => (Nat.not_succ_le_self _) (Finset.le_sup (f := Prod.fst) h)
  have ht : q ∉ t := fun h => (Nat.not_succ_le_self _) (Finset.le_sup (f := Prod.fst) h)
  have e : s = t := by
    rw [eq] at h hs
    simpa only [Finset.erase_insert hs,Finset.erase_insert ht] using
      congrArg (fun u => Finset.erase u q) h
  exact Prod.ext e (show b = c from congrArg Prod.snd eq)

def schedule (i : Stages B) : Option (Set.Iio i × B) :=
  if h : ∃ a, advance B a = i then
    some (⟨h.choose.1,lt_of_lt_of_eq (smaller B h.choose) h.choose_spec⟩,h.choose.2)
  else none

lemma scheduled (i : Stages B) (b : B) :
    ∃ (k : Stages B) (h : i < k), schedule B k = some (⟨i,h⟩,b) := by
  refine ⟨_,smaller B (i,b),?_⟩
  have e : ∃ a, advance B a = advance B (i,b) := ⟨_,rfl⟩
  rw [schedule,dite_eq_left e]
  exact congrArg some (Prod.ext (Subtype.ext (congrArg Prod.fst (advanceInj B e.choose_spec)))
    (show e.choose.2 = b from congrArg Prod.snd (advanceInj B e.choose_spec)))
end Schedule

abbrev Job (T : Sp.{u}) := (Σ j, (P j).obj (K.obj T)) ⊕ (ℤ × Code.{u})

def fulfill {T Y Z : Sp.{u}} (v : Y ⟶ T) (g : Z ⟶ T) (m : Y ⟶ Z) : Job T → Prop
  | .inl ⟨j,x⟩ => ∃ y : (P j).obj (K.obj Z), (P j).map (K.map g) y = x
  | .inr (j,c) => readWord (K.obj Y) j c ≫ K.map v = 0 →
      readWord (K.obj Y) j c ≫ K.map m = 0

section
variable [ModelCategory Sp.{u}] (hw : weakEquivalences Sp.{u} = orthWeak)
    (hc : cofibrations Sp.{u} = cof orth) [K.{u}.IsLocalization (weakEquivalences _)]
    {T : Sp.{u}} [IsFibrant T]

include hw hc in
lemma perform {Y V : Sp.{u}} (v : V ⟶ T) (m : Y ⟶ V) (b : Job T) :
    ∃ (Z : Sp) (a : V ⟶ Z) (g : Z ⟶ T), Extension a ∧ a ≫ g = v ∧
      fulfill (m ≫ v) g (m ≫ a) b := by
  rcases b with ⟨j,x⟩|⟨j,c⟩
  · obtain ⟨e,he⟩ := DegreeLocalization.represent.{u} j
    obtain ⟨Z,a,g,ha,hg,y,hy⟩ := addClass hw hc v
      (show Sphere (Sph j) from ⟨_,j,rfl,⟨Iso.refl _⟩⟩) ((e _).symm x)
    exact ⟨Z,a,g,ha,hg,e _ y,by rw [← he,hy,AddEquiv.apply_symm_apply]⟩
  · let y := readWord (K.obj Y) j c
    by_cases h : y ≫ K.map (m ≫ v) = 0
    · obtain ⟨Z,a,g,ha,hg,hy⟩ := kill hw hc v
        (show Sphere (Sph j) from ⟨_,j,rfl,⟨Iso.refl _⟩⟩) (y ≫ K.map m)
        (by rw [Category.assoc,← K.map_comp,h])
      refine ⟨Z,a,g,ha,hg,fun _ => ?_⟩
      rw [K.map_comp,← Category.assoc]
      exact hy
    · obtain ⟨Z,a,g,ha,hg,_⟩ := addClass hw hc v
        (show Sphere (Sph j) from ⟨_,j,rfl,⟨Iso.refl _⟩⟩) 0
      exact ⟨Z,a,g,ha,hg,fun e => (h e).elim⟩
end

section Recursion
open Set Classical
variable {T : Sp.{u}}

/-- During well-founded recursion we retain the source object argument
explicitly. Only the entry at the actual predecessor object is read. -/
structure Node (I : Type u) (T : Sp.{u}) where
  obj : Sp.{u}
  leg : obj ⟶ T
  enter : ∀ _ : I, ∀ X : Sp.{u}, X ⟶ obj

abbrev Past (i : I) (T : Sp.{u}) := Iio i → Node I T

def Fits {i : I} (r : Past i T) (x : Node I T) : Prop :=
  (∀ j, x.enter j.val (r j).obj ≫ x.leg = (r j).leg) ∧
  ∀ j k : Iio i, j < k →
    (r k).enter j.val (r j).obj ≫ x.enter k.val (r k).obj = x.enter j.val (r j).obj

def Ready {i : I} (r : Past i T) : Prop :=
  ∀ k : Iio i, Fits (i := k.val) (fun j => r ⟨j.val,j.property.trans k.property⟩) (r k)

def pastDiagram {i : I} (r : Past i T) (hr : Ready r) : Iio i ⥤ Sp.{u} where
  obj j := (r j).obj
  map {j k} _ := if h : j.val = k.val then eqToHom (congrArg (fun a => (r a).obj)
    (Subtype.ext h)) else (r k).enter j.val (r j).obj
  map_id := by intro j; simp
  map_comp := by
    intro j k l f g
    by_cases a : j.val = k.val
    · have e : j = k := Subtype.ext a
      subst k
      simp
    by_cases b : k.val = l.val
    · have e : k = l := Subtype.ext b
      subst l
      simp
    have jk : j.val < k.val := lt_of_le_of_ne (leOfHom f) a
    have kl : k.val < l.val := lt_of_le_of_ne (leOfHom g) b
    simp only [dite_eq_right a,dite_eq_right b,dite_eq_right (jk.trans kl).ne]
    exact ((hr l).2 ⟨_,jk.trans kl⟩ ⟨_,kl⟩ jk).symm

def pastCone {i : I} (r : Past i T) (hr : Ready r) : Cocone (pastDiagram r hr) where
  pt := T
  ι := {app := fun j => (r j).leg
        naturality := by
          intro j k f
          by_cases e : j.val = k.val
          · have eq : j = k := Subtype.ext e
            subst k
            simp [pastDiagram]
          have h : j.val < k.val := lt_of_le_of_ne (leOfHom f) e
          simp only [pastDiagram,dite_eq_right e,Functor.const_obj_map]
          exact (hr k).1 ⟨_,h⟩ }

def Done (jobs : ∀ i : I, Option (Iio i × Job T))
    {i : I} (r : Past i T) (x : Node I T) : Prop :=
  Fits r x ∧ (∀ hr : Ready r, ∃ (l : Cocone (pastDiagram r hr)) (a : l.pt ⟶ x.obj),
    Nonempty (IsColimit l) ∧ Extension a ∧ ∀ j : Iio i,
    l.ι.app j ≫ a = x.enter j.val (r j).obj) ∧
  ∀ j b, jobs i = some (j,b) → fulfill (r j).leg x.leg (x.enter j.val (r j).obj) b

lemma record {i : I} (r : Past i T) {Z : Sp.{u}} (v : ∀ j, (r j).obj ⟶ Z) :
    ∃ w : ∀ _ : I, ∀ X : Sp.{u}, X ⟶ Z, ∀ j, w j.val (r j).obj = v j := by
  choose z _ using fun X => orthConcrete.zero X Z
  refine ⟨fun j X => if h : j < i then
    (if e : X = (r ⟨j,h⟩).obj then eqToHom e ≫ v ⟨j,h⟩ else z X) else z X,?_⟩
  intro j
  simp [show j.val < i from j.property]

lemma extensionId [ModelCategory Sp.{u}] (hc : cofibrations Sp.{u} = cof orth)
    (V : Sp.{u}) : Extension (𝟙 V) := by
  refine ⟨by rw [← hc]; exact (cofibration_iff _).mp inferInstance,?_⟩
  intro Y Z f g b sq h
  have := sq.isIso_inr_of_isIso
  exact h.iso (K.mapIso (asIso g))

variable [ModelCategory Sp.{u}] (hw : weakEquivalences Sp.{u} = orthWeak)
    (hc : cofibrations Sp.{u} = cof orth) [K.{u}.IsLocalization (weakEquivalences _)]
    [IsFibrant T] (jobs : ∀ i : I, Option (Iio i × Job T))

include hw hc in
lemma buildOne {i : I} (r : Past i T) (hr : Ready r) : ∃ x, Done jobs r x := by
  let l := (orthFinal (pastDiagram r hr)).s
  have hl : IsColimit l := (orthFinal _).hc
  let v : l.pt ⟶ T := hl.desc (pastCone r hr)
  have hv (j : Iio i) : l.ι.app j ≫ v = (r j).leg := hl.fac _ j
  have step : ∃ (Z : Sp) (a : l.pt ⟶ Z) (g : Z ⟶ T), Extension a ∧ a ≫ g = v ∧
      ∀ j b, jobs i = some (j,b) → fulfill (r j).leg g (l.ι.app j ≫ a) b := by
    cases h : jobs i with
    | none => exact ⟨_,𝟙 _,v,extensionId hc _,Category.id_comp _,by simp⟩
    | some z =>
      obtain ⟨j,b⟩ := z
      obtain ⟨Z,a,g,ha,hg,q⟩ := perform hw hc v (l.ι.app j) b
      rw [hv] at q
      refine ⟨Z,a,g,ha,hg,?_⟩
      intro k c e
      cases e
      exact q
  obtain ⟨Z,a,g,ha,hg,q⟩ := step
  obtain ⟨w,ew⟩ := record r (Z := Z) (fun j => l.ι.app j ≫ a)
  refine ⟨⟨Z,g,w⟩,⟨?_,?_⟩,fun _ => ⟨l,a,⟨hl⟩,ha,fun j => (ew j).symm⟩,?_⟩
  · intro j
    dsimp only
    rw [ew,Category.assoc,hg,hv]
  · intro j k h
    dsimp only
    rw [ew,ew]
    have eq := l.w_assoc (homOfLE h.le) a
    simpa only [pastDiagram,dite_eq_right (show j.val ≠ k.val from h.ne ∘ Subtype.ext)] using eq
  · intro j b h
    dsimp only
    rw [ew]
    exact q j b h

include hw hc in
lemma run (wf : WellFounded ((· < ·) : I → I → Prop)) :
    ∃ r : I → Node I T, ∀ i, Done jobs (i := i) (fun j => r j.val) (r i) := by
  choose z _ using fun X => orthConcrete.zero X T
  let step (i : I) (a : ∀ j, j < i → Node I T) :=
    let p : Past i T := fun j => a j.val j.property
    if h : Ready p then (buildOne hw hc jobs p h).choose else ⟨T,𝟙 _,fun _ => z⟩
  let r := wf.fix (C := fun _ => Node I T) step
  refine ⟨r,?_⟩
  intro i
  induction i using wf.induction with
  | h i ih =>
    let p : Past i T := fun j => r j.val
    have hp : Ready p := fun k => (ih k.val k.property).1
    have e : r i = (buildOne hw hc jobs p hp).choose := by
      rw [show r i = step i (fun j _ => r j) from wf.fix_eq step i]
      exact dite_eq_left hp
    rw [e]
    exact (buildOne hw hc jobs p hp).choose_spec

include hw hc in
lemma construct (wf : WellFounded ((· < ·) : I → I → Prop)) :
    ∃ (F : I ⥤ Sp.{u}) (g : ∀ i, F.obj i ⟶ T), Cellular F ∧
      (∀ {i k} (f : i ⟶ k), F.map f ≫ g k = g i) ∧
      ∀ i j b, jobs i = some (j,b) → fulfill (g j.val) (g i)
        (F.map (homOfLE j.property.le)) b := by
  obtain ⟨r,hr⟩ := run hw hc jobs wf
  let F : I ⥤ Sp.{u} := {
    obj := fun j => (r j).obj
    map := fun {j k} _ => if h : j = k then eqToHom (congrArg (fun a => (r a).obj) h)
      else (r k).enter j (r j).obj
    map_id := by intro j; simp
    map_comp := by
      intro j k l f g
      by_cases a : j = k
      · subst k; simp
      by_cases b : k = l
      · subst l; simp
      have jk : j < k := lt_of_le_of_ne (leOfHom f) a
      have kl : k < l := lt_of_le_of_ne (leOfHom g) b
      simp only [dite_eq_right a,dite_eq_right b,dite_eq_right (jk.trans kl).ne]
      exact ((hr l).1.2 ⟨_,jk.trans kl⟩ ⟨_,kl⟩ jk).symm }
  have fmap {j k : I} (h : j < k) :
      F.map (homOfLE h.le) = (r k).enter j (r j).obj := dite_eq_right h.ne
  refine ⟨F,fun i => (r i).leg,?_,?_,?_⟩
  · intro i
    obtain ⟨l,a,hl,ha,e⟩ := (hr i).2.1 (fun k => (hr k.val).1)
    refine ⟨l,a,hl,ha,?_⟩
    intro j
    rw [fmap j.property]
    exact e j
  · intro i k f
    rcases (leOfHom f).eq_or_lt with h|h
    · subst k
      rw [Subsingleton.elim f (𝟙 _),F.map_id,Category.id_comp]
    · rw [Subsingleton.elim f (homOfLE h.le),fmap h]
      exact (hr k).1.1 ⟨i,h⟩
  · intro i j b h
    rw [fmap j.property]
    exact (hr i).2.2 j b h
end Recursion

section Identification
variable {T : Sp.{u}} {F : I ⥤ Sp.{u}} {t : Cocone F}

lemma identify (wf : WellFounded ((· < ·) : I → I → Prop))
    (fin : ∀ i : I, (Set.Iic i).Finite)
    (ht : IsColimit t) (hF : Direct F) (hcell : ∀ i, Cell (K.obj (F.obj i)))
    (g : ∀ i, F.obj i ⟶ T) (hg : ∀ {i k} (f : i ⟶ k), F.map f ≫ g k = g i)
    (requests : ∀ i (b : Job T), ∃ (k : I) (h : i < k),
      fulfill (g i) (g k) (F.map (homOfLE h.le)) b) :
    Nonempty (K.obj t.pt ≅ K.obj T) := by
  let c : Cocone F := ⟨T,⟨g,fun _ _ f => (hg f).trans (Category.comp_id _).symm⟩⟩
  let a := ht.desc c
  have ha (i) : t.ι.app i ≫ a = g i := ht.fac c i
  suffices IsIso (K.map a) from ⟨asIso (K.map a)⟩
  apply Telescope.detect
  intro j
  let d := (Sequential.stableGroupFunctor j).mapCocone (restriction.mapCocone t)
  have : IsIso ((colimit.isColimit _).desc d) := StableCones.unionComparison _ _
    (directUnion hF wf fin ht) j
  have hd : IsColimit ((K ⋙ P j).mapCocone t) :=
    IsColimit.mapCoconeEquiv (πfac j).symm (c := restriction.mapCocone t)
      (IsColimit.ofPointIso (t := d) (colimit.isColimit _))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply (injective_iff_map_eq_zero ((P j).map (K.map a)).hom).mpr
    intro x hx
    obtain ⟨i,y,hy⟩ := Concrete.isColimit_exists_rep _ hd x
    change (P j).map (K.map (t.ι.app i)) y = x at hy
    change (P j).map (K.map a) x = 0 at hx
    erw [← hy,← ConcreteCategory.comp_apply,← Functor.map_comp,← Functor.map_comp,ha] at hx
    obtain ⟨e,he⟩ := DegreeLocalization.represent.{u} j
    obtain ⟨z,hz⟩ := (e (K.obj (F.obj i))).surjective y
    obtain ⟨word,hw⟩ := readSurj (hcell i) j z
    obtain ⟨k,h,q⟩ := requests i (.inr (j,word))
    have zero : z ≫ K.map (g i) = 0 := by
      apply (e _).injective
      rw [he,hz,hx,map_zero]
    have kill : z ≫ K.map (F.map (homOfLE h.le)) = 0 := by
      rw [← hw] at zero ⊢
      exact q zero
    rw [← hy,← t.w (homOfLE h.le),K.map_comp,Functor.map_comp,
      ConcreteCategory.comp_apply,← hz,← he,kill,map_zero,map_zero]
  · intro x
    obtain ⟨k,_,q⟩ := requests (Classical.arbitrary I) (.inl ⟨j,x⟩)
    obtain ⟨y,hy⟩ := q
    refine ⟨(P j).map (K.map (t.ι.app k)) y,?_⟩
    erw [← ConcreteCategory.comp_apply,← Functor.map_comp,← Functor.map_comp,ha]
    exact hy
end Identification

section Assembly
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    [SymmetricCategory Sp.{u}] [MonoidalClosed Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]
    (box : DerivedSmash.BoxLaw Sp.{u})
    (hw : weakEquivalences Sp.{u} = orthWeak) (hc : cofibrations Sp.{u} = cof orth)
    (e : O.{u} ≌ H.{u}) (α : orthQ ⋙ e.functor ≅ K)
    [K.{u}.IsLocalization (weakEquivalences _)]

include box hw hc α in
lemma buildModel (X : H.{u}) : Models e X := by
  classical
  obtain ⟨Y,hy,⟨y⟩⟩ := repCof X
  let v := MorphismProperty.factorizationData (trivialCofibrations Sp) (fibrations Sp)
    (terminal.from Y)
  let T := v.Z
  have : IsFibrant (⊤_ Sp.{u}) := (isFibrant_iff _).mpr (by rw [terminalIsTerminal.hom_ext (terminal.from _) (𝟙 _)]; infer_instance)
  have ht : IsFibrant T := isFibrant_of_fibration v.p
  have := weakIso v.i (by rw [← hw]; exact v.hi.2)
  let x : K.obj T ≅ X := (asIso (K.map v.i)).symm ≪≫ y
  let J := Stages (Job T)
  have wf : WellFounded ((· < ·) : J → J → Prop) :=
    Subrelation.wf (fun {_ _} h => Finset.card_lt_card h) (measure Finset.card).wf
  have fin (i : J) : (Set.Iic i).Finite := Set.finite_Iic i
  obtain ⟨F,g,hF,hg,hq⟩ := construct hw hc (T := T) (schedule (Job T)) wf
  let t := orthFinal F
  have cell (i) := finiteStage hc hF fin i
  obtain ⟨a⟩ := identify wf fin t.hc hF.direct (fun i => (cell i).1) g hg (by
    intro i b
    obtain ⟨k,h,eq⟩ := scheduled _ i b
    exact ⟨k,h,hq k ⟨i,h⟩ b eq⟩)
  exact directModel box hc e X wf fin hF.direct (fun i => (cell i).2)
    (fun i => (cell i).1.iso (α.app (F.obj i)).symm) t.hc ⟨α.app _ ≪≫ a ≪≫ x⟩
end Assembly

omit [Preadditive H.{u}] in
theorem result : FiniteApproximationSpec.result.{u} := by
  intro p M N C R I d m hw hc B Q e α adj q hq X hx
  obtain ⟨α⟩ := α
  have loc : K.{u}.IsLocalization (weakEquivalences Sp) := by
    rw [hw]
    exact Functor.IsLocalization.of_equivalence_target orthQ orthWeak K e α
  exact ofModels d m hw hc e α adj q hq X hx
    (buildModel (DerivedSmash.boxOfDay hw hc d m) hw hc e α X)

section Unit
variable [MonoidalCategory O.{u}] (e : O.{u} ≌ H.{u}) {Z : O.{u}} (u₀ : 𝟙_ O ⟶ Z)

/-- Smashing the unit map with the variable spectrum, transported across
the orthogonal comparison. -/
def unitAction : 𝟭 H ⟶ smashBy e Z :=
  e.counitIso.inv ≫ Functor.whiskerRight (Functor.whiskerLeft e.inverse
    ((leftUnitorNatIso O).inv ≫ (tensoringLeft O).map u₀)) e.functor

/-- Apply the presentation at the original target. Taking Z = MU and its
unit gives the finite factorization of a class in the Hurewicz kernel. -/
lemma unitFactor [ModelCategory Sp.{u}] {p : ℕ} {hp : p.Prime}
    (pres : Presentation e (away p hp) c) (det : Detects c (smashBy e Z))
    (iso : c.pt ≅ X) {A : H.{u}} (ha : Sphere A) (x : A ⟶ X)
    (hx : x ≫ (unitAction e u₀).app X = 0) :
    ∃ i, Local (away p hp) (D.obj i) ∧
      (∃ (B : H.{u}) (f : B ⟶ D.obj i), Cell B ∧ Inverts (away p hp) f) ∧
      ∃ y : A ⟶ D.obj i, y ≫ c.ι.app i ≫ iso.hom = x ∧
        y ≫ (unitAction e u₀).app (D.obj i) = 0 := by
  obtain ⟨i,y,hy,hz⟩ := det.2 (unitAction e u₀) A ha (x ≫ iso.inv) (by
    rw [Category.assoc,show iso.inv ≫ _ = _ from (unitAction e u₀).naturality iso.inv,
      ← Category.assoc,hx,zero_comp])
  obtain ⟨F,s,_,_,hF,a,_,_,h⟩ := pres
  have h0 : (0 : ℤ) ∉ away p hp := fun h => h (dvd_zero _)
  exact ⟨i,(DegreeLocalization.universal h0 (h i).1).1,⟨_,a.app i,(hF i).2,(h i).1⟩,
    y,by rw [← Category.assoc,hy,Category.assoc,iso.inv_hom_id,Category.comp_id],hz⟩
end Unit
end IndexGeometry.TOP05.FiniteApproximation
