import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FirstDetection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result6_5

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra CategoryTheory.Limits
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
universe u
namespace IndexGeometry.TOP05.FirstDetection
open TheoriesSpec AdamsSpec TowerSpec TowerSpec.Multiplication CobarSpec
open ModTwoAdamsSpec AdamsCompletionSpec Couples FirstDetectionSpec IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

section
variable {C H : Type*} [Category* C] [Category* H] [ModelCategory C]
  (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]

lemma resolveSquare {A B X Y : C} (i : A ⟶ B) (j : X ⟶ Y)
    (a : L.obj A ⟶ L.obj X) (b : L.obj B ⟶ L.obj Y)
    (w : L.map i ≫ b = a ≫ L.map j) :
    ∃ (A' B' X' Y' : C) (s : A' ⟶ B') (t : X' ⟶ Y')
      (p : A' ⟶ A) (q : B' ⟶ B) (r : X ⟶ X') (u : Y ⟶ Y')
      (x : A' ⟶ X') (y : B' ⟶ Y'),
      IsIso (L.map p) ∧ IsIso (L.map q) ∧ IsIso (L.map r) ∧ IsIso (L.map u) ∧
      s ≫ q = p ≫ i ∧ j ≫ u = r ≫ t ∧ s ≫ y = x ≫ t ∧
      L.map x = L.map p ≫ a ≫ L.map r ∧ L.map y = L.map q ≫ b ≫ L.map u := by
  obtain ⟨B',hb,q,_,hq⟩ := CofibrantObject.HoCat.exists_resolution B
  obtain ⟨A',ha,p,_,hp⟩ := CofibrantObject.HoCat.exists_resolution A
  obtain ⟨Y',hy,u,_,hu⟩ := FibrantObject.HoCat.exists_resolution Y
  let e := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) (j ≫ u)
  have := (fibration_iff _).mpr e.hp
  have := isFibrant_of_fibration e.p
  have d : CommSq (initial.to B') (initial.to A') q (p ≫ i) := ⟨initial.hom_ext _ _⟩
  obtain ⟨y,ey⟩ := map_surjective_of_isLocalization L B' Y' (L.map q ≫ b ≫ L.map u)
  obtain ⟨x,hx,ex⟩ := RealizationFiber.strictLift L e.p (d.lift ≫ y)
    (L.map p ≫ a ≫ L.map e.i) (by
      rw [Category.assoc,Category.assoc,← L.map_comp,e.fac,L.map_comp,
        ← Category.assoc a,← w,L.map_comp,ey,← Category.assoc (L.map d.lift),← L.map_comp,d.fac_right,
        L.map_comp]; simp only [Category.assoc])
  have invt {U V : C} {f : U ⟶ V} (h : WeakEquivalence f) :
      IsIso (L.map f) := Localization.inverts L _ _ ((weakEquivalence_iff _).mp h)
  exact ⟨_,_,_,_,d.lift,e.p,p,q,e.i,u,x,y,invt hp,invt hq,
    invt ((weakEquivalence_iff _).mpr e.hi.2),invt hu,d.fac_right,e.fac.symm,hx.symm,ex,ey⟩
end

variable {P : Presentation.{u}} {E T : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F (AdamsSpec.sphere P)} {V : Data D}
open JointGeometry.StableModels.SuspensionGeometry.Specs
open CategoryTheory.Limits

def bd (K : Calibration P T) {A B : SequentialSpectrum.{u}} (i : A ⟶ B) :
    (seq P).obj (convenientMappingCofiber i) ⟶ smash P ((seq P).obj A) T :=
  letI := P.derived
  letI := P.braiding
  (seq P).map (convenientBoundary i) ≫ K.compare.inv.app A ≫ (β_ T _).hom

abbrev inc (P : Presentation.{u}) {A B : SequentialSpectrum.{u}} (i : A ⟶ B) :=
  (seq P).map (convenientCofiberInclusion i)

lemma strict (K : Calibration P T) {A B X Y : SequentialSpectrum.{u}}
    {i : A ⟶ B} {j : X ⟶ Y} {x : A ⟶ X} {y : B ⟶ Y} (w : i ≫ y = x ≫ j) :
    ∃ c, inc P i ≫ c = (seq P).map y ≫ inc P j ∧
      c ≫ bd K j = bd K i ≫ right P ((seq P).map x) T ∧
      (IsIso ((seq P).map x) → IsIso ((seq P).map y) → IsIso c) := by
  let := P.derived
  let := P.braiding
  obtain ⟨pr,_⟩ := Triangles.additive.{u}
  let := pr
  obtain ⟨c,hc,l,m⟩ := Triangles.coneMapExists x y w
  refine ⟨(seq P).map c,by unfold inc; rw [← Functor.map_comp,l,Functor.map_comp],?_,?_⟩
  · have h : (seq P).map (convenientSuspendedMap x) ≫ K.compare.inv.app X =
        K.compare.inv.app A ≫ T ◁ (seq P).map x := K.compare.inv.naturality x
    unfold bd right
    rw [← Functor.map_comp_assoc,← m,Functor.map_comp,Category.assoc,← Category.assoc _ (K.compare.inv.app X),
      h,Category.assoc,BraidedCategory.braiding_naturality_right]
    simp only [Category.assoc]
  · intro a b
    have : IsIso (localizeSpectrum.map c) := stableEquivalences.Q_inverts _
      (hc (TowerRealization.FilteredSmash.detectsSeq P x a)
        (TowerRealization.FilteredSmash.detectsSeq P y b))
    exact inferInstanceAs (IsIso (P.comparison.functor.map (localizeSpectrum.map c)))

lemma square (K : Calibration P T) {A B X Y : SequentialSpectrum.{u}}
    (i : A ⟶ B) (j : X ⟶ Y) (a : (seq P).obj A ⟶ (seq P).obj X)
    (b : (seq P).obj B ⟶ (seq P).obj Y)
    (w : (seq P).map i ≫ b = a ≫ (seq P).map j) :
    ∃ c, inc P i ≫ c = b ≫ inc P j ∧ c ≫ bd K j = bd K i ≫ right P a T := by
  let := P.derived
  obtain ⟨_,_,_,_,_,_,_,_,M,_,_,_,_⟩ := StableModel.both.{u}.1
  let := M
  have : (seq P).IsLocalization (weakEquivalences SequentialSpectrum.{u}) :=
    Functor.IsLocalization.of_equivalence_target localizeSpectrum _ _ P.comparison (Iso.refl _)
  obtain ⟨_,_,_,_,s,t,p,q,r,u,x,y,wp,wq,wr,wu,h₁,h₂,h₃,hx,hy⟩ :=
    resolveSquare (seq P) i j a b w
  obtain ⟨l,il,dl,el⟩ := strict K h₁
  obtain ⟨m,im,dm,em⟩ := strict K h₂
  obtain ⟨v,iv,dv,_⟩ := strict K h₃
  have := el wp wq
  have := em wr wu
  refine ⟨inv l ≫ v ≫ inv m,?_,?_⟩
  · apply (cancel_epi ((seq P).map q)).mp
    apply (cancel_mono m).mp
    simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id,im]
    rw [← Category.assoc,← il,Category.assoc,IsIso.hom_inv_id_assoc,iv,hy]
    simp only [Category.assoc]
  · unfold right at *
    apply (cancel_epi l).mp
    apply (cancel_mono ((seq P).map r ▷ T)).mp
    simp only [Category.assoc,IsIso.hom_inv_id_assoc,← dm,IsIso.inv_hom_id_assoc,dv,hx,
      comp_whiskerRight]
    rw [← Category.assoc l,dl]
    simp only [Category.assoc]

lemma pinchEq (K : Calibration P T) {A B C : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (W : TowerSpec.Cone P f g) :
    pinch K W = W.c.hom ≫ bd K W.w ≫ right P W.a.inv T := by
  let := P.derived
  let := P.braiding
  simp only [pinch,bd,right,Iso.trans_inv,Functor.mapIso_inv,Iso.app_inv,
    Category.assoc,← SymmetricCategory.braiding_swap_eq_inv_braiding]
  erw [BraidedCategory.braiding_naturality_right]

lemma fill (K : Calibration P T) {A B C X Y : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {i : X ⟶ B} {j : B ⟶ Y} (W : TowerSpec.Cone P f g) (J : TowerSpec.Cone P i j)
    (l : A ⟶ X) (hl : l ≫ i = f) :
    ∃ v, g ≫ v = j ∧ v ≫ pinch K J = pinch K W ≫ right P l T := by
  let := P.derived
  obtain ⟨c,hc,hd⟩ := square K W.w J.w (W.a.inv ≫ l ≫ J.a.hom)
    (W.b.inv ≫ J.b.hom) (by
      apply (cancel_epi W.a.hom).mp
      rw [← Category.assoc,← W.left,Category.assoc,Iso.hom_inv_id_assoc,
        ← Category.assoc,W.a.hom_inv_id_assoc,Category.assoc,← J.left,← Category.assoc,hl])
  refine ⟨W.c.hom ≫ c ≫ J.c.inv,?_,?_⟩
  · apply (cancel_mono J.c.hom).mp
    rw [← Category.assoc,W.right,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
      J.right]
    change W.b.hom ≫ inc P W.w ≫ c = _
    rw [hc,Category.assoc,W.b.hom_inv_id_assoc]
  · rw [pinchEq,pinchEq]
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    rw [← Category.assoc c,hd]
    simp only [right,Category.assoc,← comp_whiskerRight,
      Iso.hom_inv_id,Category.comp_id]

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] (E : C) [MonObj E]
  {Y Z : C}

def retractMap (v : Y ⟶ E) := E ◁ v ≫ MonObj.mul (X := E) ≫ (ρ_ E).inv

lemma splitUnit (g : 𝟙_ C ⟶ Y) (v : Y ⟶ E) (h : g ≫ v = MonObj.one) :
    E ◁ g ≫ retractMap E v = 𝟙 _ := by
  rw [retractMap,← whiskerLeft_comp_assoc,h,MonObj.mul_one_assoc,Iso.hom_inv_id]

lemma bottom (v : Y ⟶ E) :
    middle E Y ≫ E ◁ retractMap E v = E ◁ v ≫ E ◁ (ρ_ E).inv := by
  rw [middle,← whiskerLeft_comp,retractMap,Cobar.frontNat_assoc,front,Category.assoc,
    MonObj.one_mul_assoc,Iso.inv_hom_id_assoc,whiskerLeft_comp]

lemma natural (p : Y ⟶ Z) :
    middle E Y ≫ E ◁ E ◁ p = E ◁ p ≫ middle E Z := by
  rw [middle,middle,← whiskerLeft_comp,← whiskerLeft_comp,Cobar.frontNat]

lemma unitSphere : front E (𝟙_ C) ≫ (ρ_ E).hom = MonObj.one := by
  rw [front,Category.assoc,rightUnitor_naturality,← unitors_equal,Iso.inv_hom_id_assoc]
end

lemma decompose {A B C : Ab.{u}} {i : A ⟶ B} {r : B ⟶ A} {p : B ⟶ C}
    (Q : Cobar.Complement i r p) (x y : B) (z : A)
    (hx : r x = z) (hy : r y = 0) (h : p x = p y) : x = y + i z := by
  have a (t : B) : i (r t) + Q.s (p t) = t := ConcreteCategory.congr_hom Q.sum t
  have b := a x
  have c := a y
  rw [hy,map_zero,zero_add] at c
  rw [hx,h,c,add_comm] at b
  exact b.symm

lemma coaction [Preadditive Ho.{u}] {C B : Ho.{u}} {q : ℤ}
    [ (homotopy.{u} q).Additive ] (R : StableRing P E)
    (g : AdamsSpec.sphere P ⟶ C) (v : C ⟶ E) (p : C ⟶ B)
    (s : group B q) (a : group (smash P E C) q)
    (ha : (homotopy q).map (letI := P.derived; E ◁ p) a =
      (homotopy q).map (insert P R B) s)
    (al : letI := P.derived; (tensorLeft E).Additive)
    (Q : letI := P.derived; letI : MonObj E := R
         Cobar.Complement (E ◁ g) (retractMap E v) (E ◁ p))
    (hz : Subsingleton (group (smash P E (AdamsSpec.sphere P)) q)) :
    letI := P.derived
    letI : MonObj E := R
    (homotopy q).map (middle E C) a =
        (homotopy q).map (front E (E ⊗ C)) a +
        (homotopy q).map ((letter P E).hom ≫ E ◁ E ◁ g) ((homotopy q).map (E ◁ v) a) := by
  let := P.derived
  let : MonObj E := R
  let H := homotopy.{u} q
  rw [Functor.map_comp,ConcreteCategory.comp_apply]
  apply decompose ((Q.map (tensorLeft E)).map H)
  · change H.map (E ◁ retractMap E v) (H.map (middle E C) a) = _
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,bottom,Functor.map_comp,ConcreteCategory.comp_apply]
    rfl
  · change H.map (E ◁ retractMap E v) (H.map (front E _) a) = _
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,Cobar.frontNat,Functor.map_comp,
      ConcreteCategory.comp_apply,show H.map (retractMap E v) a = 0 from hz.elim _ _,map_zero]
  · change H.map (E ◁ E ◁ p) (H.map (middle E C) a) =
      H.map (E ◁ E ◁ p) (H.map (front E _) a)
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp,
      ← Functor.map_comp,natural,Cobar.frontNat,Functor.map_comp,Functor.map_comp,
      ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
    change H.map (E ◁ front E B) (H.map (E ◁ p) a) = H.map _ (H.map (E ◁ p) a)
    change H.map (E ◁ p) a = H.map (front E B) s at ha
    rw [ha,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp,
      ← Functor.map_comp,Cobar.frontNat]

lemma vanish (P : Presentation.{u}) {q : ℤ} (he : ModPrime two E) (hq : 0 < q) :
    Subsingleton (group (smash P E (AdamsSpec.sphere P)) q) := by
  let := P.derived
  let e := ((homotopy q).mapIso (ρ_ E)).addCommGroupIsoToAddEquiv
  have := he.2 q hq.ne'
  exact e.injective.subsingleton

lemma words (P : Presentation.{u}) (R : StableRing P E) {q : ℤ}
    (he : ModPrime two E) (hq : 0 < q) :
    ∃ w : Gamma P E q ≃+ normalized P E R (AdamsSpec.sphere P) 1 q,
      ∀ z, (w z).val = (homotopy q).map (letter P E).hom z := by
  let e := ((homotopy q).mapIso (letter P E)).addCommGroupIsoToAddEquiv
  have allmem (x : group (cobarObject P E (AdamsSpec.sphere P) 1) q) :
      x ∈ normalized P E R (AdamsSpec.sphere P) 1 q := by
    simp only [normalized,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker]
    intro i
    exact (vanish P he hq).elim _ _
  let d := AddEquiv.ofBijective (normalized P E R (AdamsSpec.sphere P) 1 q).subtype
    ⟨Subtype.val_injective,fun x => ⟨⟨x,allmem x⟩,rfl⟩⟩
  exact ⟨e.trans d.symm,fun z => d.apply_symm_apply (e z)⟩

lemma liftMap (D : Resolution F (AdamsSpec.sphere P)) {n : ℤ}
    {A : Ho.{u}} {x : group A (-n)} (hx : Universal A (-n) x)
    (f : A ⟶ AdamsSpec.sphere P) (hf : (homotopy (-n)).map (f ≫ unit P R) x = 0) :
    ∃ l : A ⟶ stage F (AdamsSpec.sphere P) 1, l ≫ step F _ 0 (D.localStage 0) = f := by
  let := P.derived
  let : MonObj E := R
  have eq : insert P R (AdamsSpec.sphere P) = unit P R ≫ (ρ_ E).inv :=
    by rw [← cancel_mono (ρ_ E).hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]; exact unitSphere E
  have k : (homotopy (-n)).map (insert P R (AdamsSpec.sphere P)) ((homotopy (-n)).map f x) = 0 := by
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,eq,← Category.assoc,
      Functor.map_comp,ConcreteCategory.comp_apply,hf,map_zero]
  obtain ⟨y,hy⟩ := (Adams.triangleExact (D.triangles 0) (-n) _).mp k
  obtain ⟨l,hl⟩ := (hx _).surjective y
  refine ⟨l,(hx _).injective ?_⟩
  dsimp only at hl ⊢
  rw [Functor.map_comp,ConcreteCategory.comp_apply,hl]
  exact hy

lemma stripLift [Preadditive Ho.{u}] (R : StableRing P E)
    {Y C A Z : Ho.{u}} {q j : ℤ} (H : Cobar.ShiftDown P T q j)
    (p : C ⟶ smash P A T) (l : A ⟶ Z) (v : C ⟶ smash P E Y)
    (b : smash P E Y ⟶ smash P Z T) (hb : v ≫ b = p ≫ right P l T)
    (x : group A j) (a : group (smash P E C) q)
    (ha : (homotopy q).map (letI := P.derived; E ◁ p) a =
      (homotopy q).map (insert P R _) ((H.e A).symm x)) :
    Cobar.strip H (Y := Y) (E := E) b 0
      ((homotopy q).map (letI := P.derived; E ◁ v) a) =
        (homotopy j).map (l ≫ insert P R Z) x := by
  let := P.derived
  let : MonObj E := R
  have k : Cobar.boundaryMap (Y := Y) (E := E) b 0 =
      E ◁ b ≫ (α_ E Z T).inv := by
    change 𝟙 _ ≫ _ ≫ (𝟙 _ ▷ T) = _
    rw [Category.id_comp,id_whiskerRight,Category.comp_id]
    rfl
  have m : insert P R (smash P A T) ≫ E ◁ right P l T ≫ (α_ E Z T).inv =
      right P (l ≫ insert P R Z) T := by
    change front E (A ⊗ T) ≫ E ◁ (l ▷ T) ≫ (α_ E Z T).inv = (l ≫ front E Z) ▷ T
    rw [Cobar.frontNat_assoc,comp_whiskerRight]
    have h : front E (Z ⊗ T) = front E Z ▷ T ≫ (α_ E Z T).hom :=
      (TowerRealization.η_whisker E Z T).symm
    rw [h,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  change H.e _ ((homotopy q).map (Cobar.boundaryMap (Y := Y) (E := E) b 0)
    ((homotopy q).map (E ◁ v) a)) = _
  erw [← ConcreteCategory.comp_apply,← Functor.map_comp,k,← whiskerLeft_comp_assoc,hb,
    whiskerLeft_comp,Category.assoc,Functor.map_comp,ConcreteCategory.comp_apply]
  erw [ha,← ConcreteCategory.comp_apply,← Functor.map_comp,m,H.natural,AddEquiv.apply_symm_apply]
  rfl

lemma allPages (U : Symbols V) (I : Identification V) (n q : ℤ) (h : q = 1-n)
    {A : Ho.{u}} (x : group A (-n)) (f : A ⟶ AdamsSpec.sphere P)
    (l : A ⟶ stage F (AdamsSpec.sphere P) 1) (hl : l ≫ toInput D 1 = f)
    (a : V.cpl.E 1 n) (ha : a = (homotopy (-n)).map (l ≫ insert P R _) x) :
    differential P E R (AdamsSpec.sphere P) 1 q
      (PrimeAdamsSpec.reindex I 1 n q (by omega) a).val = 0 ∧
    ∃ y : filtration V.lim (-n) 1,
      y.val = (homotopy (-n)).map (f ≫ V.lim.compare) x ∧
      Detects V 1 n y.val a ∧
      ∃ cycles : ∀ r, Z V.cpl r 1 n a,
        (∀ r (hr : 1 ≤ r), U.symbol 1 r n hr (V.cls 1 n y) =
          (V.pages.page r 1 n).cls a (cycles r)) ∧
        ((V.pages.page 1 1 n).cls a (cycles 1) ≠ 0 →
          V.cls 1 n y ≠ 0 ∧ ∀ r, 1 ≤ r →
            (V.pages.page r 1 n).cls a (cycles r) ≠ 0) := by
  have mem : (homotopy (-n)).map (f ≫ V.lim.compare) x ∈ filtration V.lim (-n) 1 := by
    rw [Functor.map_comp,ConcreteCategory.comp_apply,Tower.pullbackFiltration]
    exact ⟨(homotopy (-n)).map l x,by erw [← ConcreteCategory.comp_apply,← Functor.map_comp,hl]⟩
  let y : filtration V.lim (-n) 1 := ⟨_,mem⟩
  have eq : (homotopy (-n)).map (V.quot.incl 1) a = (homotopy (-n)).map (f ≫ V.quot.q 2) x := by
    rw [ha]
    erw [← ConcreteCategory.comp_apply,← Functor.map_comp,Category.assoc,V.quot.factor,
      ← Category.assoc,hl]
  have det : Detects V 1 n y.val a := by
    change (homotopy (-n)).map (V.quot.incl 1) a = (homotopy (-n)).map (V.lim.into ≫ V.lim.pr 2)
      ((homotopy (-n)).map (f ≫ V.lim.compare) x)
    rw [eq,← ConcreteCategory.comp_apply,← Functor.map_comp,Category.assoc,V.lim.compatible]
  have cyc (r : ℕ) : Z V.cpl r 1 n a := by
    apply (U.cycles 1 r n a).mpr
    have e : V.quot.q (2+r) ≫ AdamsSpec.descend V.quot 2 r = V.quot.q 2 := by
      induction r with
      | zero => exact Category.comp_id _
      | succ r ih => erw [AdamsSpec.descend,← Category.assoc,V.quot.comm,ih]
    refine ⟨(homotopy (-n)).map (f ≫ V.quot.q (2+r)) x,?_⟩
    erw [eq,← ConcreteCategory.comp_apply,← Functor.map_comp,Category.assoc,e]
  have sym (r : ℕ) (hr : 1 ≤ r) := (U.formula 1 r n hr y a det).choose_spec
  refine ⟨?_,y,rfl,det,cyc,sym,?_⟩
  · change differential _ _ _ _ _ _ (PrimeAdams.coord I 1 n q (by omega) a).val = _
    erw [← PrimeAdams.transport, (PrimeAdams.cycles V.cpl V.pages 1 n a).mp (cyc 1),map_zero]
    rfl
  · intro hn
    have nz : V.cls 1 n y ≠ 0 := by
      intro hh
      apply hn
      erw [← sym 1 le_rfl,hh,map_zero]
    refine ⟨nz,fun r hr he => nz (U.inj 1 r n hr ?_)⟩
    erw [sym r hr,he,map_zero]

lemma shifted (K : Calibration P T) {q j : ℤ} (h : q = j+1)
    (A : Ho.{u}) (x : group A j) :
    letI := P.derived
    letI := P.braiding
    ((Cobar.lowerShift K q j h).e A).symm x = (homotopy q).map (β_ T A).hom
      (by rw [h]; exact (K.shift j).hom.app A x) := by
  subst q
  let := P.derived
  let := P.braiding
  change (homotopy (j+1)).map (β_ A T).inv ((K.shift j).hom.app A x) = _
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
  rfl

section
variable [Preadditive Ho.{u}] [∀ i : ℤ, (homotopy.{u} i).Additive]
  (al : letI := P.derived; (tensorLeft E).Additive)
  (B : Cobar.Boundaries V T)

lemma firstRead (n q : ℤ) (h : q = 1-n) (w : normalized P E R (AdamsSpec.sphere P) 1 q) :
    (PrimeAdamsSpec.reindex (Cobar.identification (Cobar.descend al B)) 1 n q (by omega)).symm w =
      Cobar.strip (B.down q (-n) (by omega)) (Y := AdamsSpec.sphere P) (E := E)
        (B.a 0) 0 w.val := by
  have e : (PrimeAdamsSpec.reindex (Cobar.identification (Cobar.descend al B)) 1 n q (by omega)).symm =
      Cobar.fromWords (Cobar.descend al B) 1 q n (by omega) := by subst q; rfl
  rw [e]
  have aux (j : ℤ) (hj : j = -n) :
      Cobar.castDegree (layer F (AdamsSpec.sphere P) 1) hj
        (Cobar.strip (B.down q j (by omega)) (Y := AdamsSpec.sphere P) (E := E)
          (B.a 0) 0 w.val) =
      Cobar.strip (B.down q (-n) (by omega)) (Y := AdamsSpec.sphere P) (E := E)
          (B.a 0) 0 w.val := by subst j; rfl
  exact aux (Cobar.stem q 1) (by rw [Cobar.stem_eq]; omega)
end

lemma splitCone [Preadditive Ho.{u}] (R : StableRing P E)
    (K : Calibration P T) {A C : Ho.{u}} {f : A ⟶ AdamsSpec.sphere P}
    {g : AdamsSpec.sphere P ⟶ C} (W : TowerSpec.Cone P f g)
    (v : C ⟶ E) (hv : g ≫ v = unit P R)
    (adj : letI := P.derived; ∀ X : Ho.{u}, (tensorLeft X).IsLeftAdjoint)
    (adj' : letI := P.derived; ∀ X : Ho.{u}, (tensorRight X).IsLeftAdjoint) :
    letI := P.derived
    letI : MonObj E := R
    Nonempty (Cobar.Complement (E ◁ g) (retractMap E v) (E ◁ pinch K W)) := by
  let := P.derived
  let : MonObj E := R
  obtain ⟨pr,_⟩ := Triangles.additive.{u}
  obtain ⟨i,b,c⟩ := Cobar.outTriangle Triangles.exactness pr K W
  let L := tensorLeft E
  have r : L.map g ≫ retractMap E v = 𝟙 _ := splitUnit E g v hv
  have z : E ◁ f = 0 := by
    change L.map f = 0
    rw [← Category.comp_id (L.map f),← r,← Category.assoc,(i.map L).zero,zero_comp]
  apply (b.map L).split (c.map L) _ r
  change E ◁ (f ▷ T) = 0
  apply (cancel_mono (α_ E _ T).inv).mp
  rw [associator_inv_naturality_middle,z,zero_comp]
  have hz : (0 : E ⊗ A ⟶ E ⊗ AdamsSpec.sphere P) ▷ T = 0 := (tensorRight T).map_zero _ _
  rw [hz,comp_zero]

open BraidedCategory
theorem result : FirstDetectionSpec.result.{u} := by
  intro P E R F D V U he
  let := P.derived
  let := P.braiding
  let : MonObj E := R
  obtain ⟨pre,S,π,hπ,_,al,_⟩ := Cobar.algebraCore.{u} P
  let := pre
  let := Cobar.piAdd S π hπ
  let K := TowerSpheres.calibrate P (S.S 1) V.model.hs V.model.e S.cal.compare
  obtain ⟨pr,_⟩ := Triangles.additive.{u}
  let adj := RightBasis.leftAdjoints P
  have left (Y : Ho.{u}) : (tensorLeft Y).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (tensorLeftIsoTensorRight Y).symm
  let B : Cobar.Boundaries V (S.S 1) :=
    { a := fun r => pinch K (V.model.cone r)
      split := fun r => (Cobar.edgeSplit R K (V.model.cone r) Triangles.exactness pr left adj).some
      down := Cobar.lowerShift K
      realizes := fun r => Cobar.realizes K (V.model.cone r) }
  let I := Cobar.identification (Cobar.descend (al E) B)
  refine ⟨I,?_⟩
  intro n q hq h
  obtain ⟨w,hw⟩ := words P R he hq
  let d := PrimeAdamsSpec.reindex I 1 n q (by omega)
  let e := w.trans d.symm
  have eqw (z : Gamma P E q) : (d (e z)).val = (homotopy q).map (letter P E).hom z := by
    rw [show d (e z) = w z from d.apply_symm_apply _]
    exact hw z
  refine ⟨e,eqw,?_⟩
  intro A x hx f hf C g W
  obtain ⟨l,hl⟩ := liftMap D hx f hf
  have ht : l ≫ toInput D 1 = f := by erw [toInput,toInput,Category.comp_id,hl]
  obtain ⟨u,hu,hb⟩ := fill K W (V.model.cone 0) l hl
  let v : C ⟶ E := u ≫ (ρ_ E).hom
  have hv : g ≫ v = unit P R := by
    unfold v
    erw [← Category.assoc,hu]
    exact unitSphere E
  obtain ⟨Q⟩ := splitCone R K W v hv left adj
  let H := Cobar.lowerShift K q (-n) (by omega)
  let s := (H.e A).symm x
  let a := (homotopy q).map Q.s ((homotopy q).map (insert P R _) s)
  have ha : (homotopy q).map (E ◁ pinch K W) a = (homotopy q).map (insert P R _) s := by
    unfold a
    erw [← ConcreteCategory.comp_apply,← Functor.map_comp,Q.sb,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] <;> rfl
  let z := (homotopy q).map (E ◁ v) a
  have hz : (homotopy q).map (letter P E).hom z = (homotopy q).map (E ◁ u) a := by
    change (homotopy q).map (E ◁ (ρ_ E).inv) ((homotopy q).map (E ◁ (u ≫ (ρ_ E).hom)) a) = _
    erw [← ConcreteCategory.comp_apply,← Functor.map_comp,← whiskerLeft_comp,Category.assoc,
      Iso.hom_inv_id,Category.comp_id] <;> rfl
  have read : e z = (homotopy (-n)).map (l ≫ insert P R _) x := by
    refine (firstRead (al E) B n q h (w z)).trans ?_
    erw [hw,hz]
    exact stripLift R H (pinch K W) l u _ hb x a ha
  have pages := allPages U I n q h x f l ht (e z) read
  refine ⟨_,K,l,v,a,z,ht,hv,?_,coaction R g v (pinch K W) s a ha (al E) Q
    (vanish P he hq),rfl,read,?_,pages.2⟩
  · exact ha.trans (congrArg ((homotopy q).map (insert P R _)) (shifted K (by omega) A x))
  · rw [← eqw]
    exact pages.1

end IndexGeometry.TOP05.FirstDetection
