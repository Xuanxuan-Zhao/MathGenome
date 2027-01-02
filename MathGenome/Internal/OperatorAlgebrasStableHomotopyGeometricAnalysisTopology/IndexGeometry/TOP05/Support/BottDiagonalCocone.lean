import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottDiagonalProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottDiagonalMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottDiagonalCocone

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.BottDiagonalCocone
open OrthogonalSpec BottDiagonalMapSpec BottDiagonalProductSpec CentralSpec TriangleSpec
open BottDiagonalCoconeSpec
open TelescopeSpec (next step)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

lemma square (s : Shifts) {X Z : Seq.{0}} (j : X ⟶ Z)
    (f : S4.obj X ⟶ T2.obj X) (g : S4.obj Z ⟶ T2.obj Z)
    (h : f ≫ T2.map j = S4.map j ≫ g) :
    action s f ≫ s.R.functor.map (L.map j) = L.map j ≫ action s g := by
  apply s.A.functor.map_injective
  have u : s.A.functor.map (L.map j) ≫ s.α.inv.app Z =
      s.α.inv.app X ≫ L.map (S4.map j) := s.α.inv.naturality j
  have v : L.map (T2.map j) ≫ s.β.hom.app Z =
      s.β.hom.app X ≫ s.A.functor.map (s.R.functor.map (L.map j)) := s.β.hom.naturality j
  unfold action
  rw [Functor.map_comp,Functor.map_comp,s.A.functor.map_preimage,s.A.functor.map_preimage,
    Category.assoc,Category.assoc,← v,← Category.assoc (L.map f),← L.map_comp,h,L.map_comp,
    Category.assoc,← Category.assoc,← u,Category.assoc]

variable {R : C ⥤ C} {X Z : C}

lemma step_eq (a : X ⟶ R.obj X) (i : Idx) :
    (diagram R a).map (step i) = (power R i.down).map a :=
  Functor.ofSequence_map_homOfLE_succ _ _

lemma compatible (a : X ⟶ R.obj X) (j : X ⟶ Z) (b : Z ≅ R.obj Z)
    (h : a ≫ R.map j = j ≫ b.hom) (i : Idx) :
    (diagram R a).map (step i) ≫ family R a j b (next i) = family R a j b i := by
  rw [step_eq]
  change _ ≫ (power R i.down).map (R.map j) ≫ (power R i.down).map b.inv ≫ _ = _
  rw [← Category.assoc,← Functor.map_comp,h,← Category.assoc,← Functor.map_comp,
    Category.assoc,b.hom_inv_id,Category.comp_id]
  rfl

lemma signs_of_additive [Preadditive C] (a : X ⟶ R.obj X)
    (ha : ∀ i, (power R i).Additive) : signs R a := by
  let t (i : Idx) : (diagram R a).obj i ≅ (diagram R (-a)).obj i :=
    { hom := ((-1 : ℤ)^i.down) • 𝟙 ((power R i.down).obj X)
      inv := ((-1 : ℤ)^i.down) • 𝟙 ((power R i.down).obj X)
      hom_inv_id := by
        change (_ • 𝟙 ((power R i.down).obj X)) ≫ (_ • 𝟙 _) = 𝟙 ((power R i.down).obj X)
        rw [Preadditive.zsmul_comp,Preadditive.comp_zsmul,Category.id_comp,smul_smul,← mul_pow]
        simp
      inv_hom_id := by
        change (_ • 𝟙 ((power R i.down).obj X)) ≫ (_ • 𝟙 _) = 𝟙 ((power R i.down).obj X)
        rw [Preadditive.zsmul_comp,Preadditive.comp_zsmul,Category.id_comp,smul_smul,← mul_pow]
        simp }
  have hs (i : Idx) : (diagram R a).map (step i) ≫ (t (next i)).hom =
      (t i).hom ≫ (diagram R (-a)).map (step i) := by
    rw [step_eq, step_eq]
    change _ ≫ (((-1 : ℤ)^(i.down+1)) • 𝟙 ((power R i.down).obj (R.obj X))) =
      (((-1 : ℤ)^i.down) • 𝟙 ((power R i.down).obj X)) ≫ (power R i.down).map (-a)
    rw [Preadditive.comp_zsmul,Preadditive.zsmul_comp,Category.comp_id,Category.id_comp,
      Functor.map_neg,pow_succ,mul_neg_one,neg_smul,smul_neg]
  refine ⟨NatIso.ofComponents t ?_,fun _ => rfl⟩
  intro i k f
  have l : i.down ≤ k.down := (show i ≤ k from leOfHom f)
  obtain ⟨i⟩ := i
  obtain ⟨k⟩ := k
  change i ≤ k at l
  induction k, l using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim f (𝟙 _),CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
  | succ k l ih =>
    let g : (⟨i⟩ : Idx) ⟶ ⟨k⟩ := homOfLE l
    erw [Subsingleton.elim f (g ≫ step ⟨k⟩),(diagram R a).map_comp,(diagram R (-a)).map_comp,
      Category.assoc,hs,← Category.assoc,ih g,Category.assoc]


section
variable {Q : PiFamily} (t : ∀ d, R ⋙ Q d ≅ Q (d+2))

def translate (Q : PiFamily) (R : C ⥤ C) (i : ℕ) (d : ℤ) :=
  (power R i) ⋙ Q d

variable (b : Z ≅ R.obj Z) (z : ∀ d, (Q d).obj Z →+ ℤ) (ε : ℤ)

include t in
/-- Transport a numerator down the iterated inverse, using naturality of the
degree shift at each step. The same transport applies to localization. -/
lemma coefficients (hs : ε = 1 ∨ ε = -1)
    (hb : ∀ d x, z _ ((t d).hom.app Z ((Q d).map b.hom x)) = ε * z d x)
    (d : ℤ) (i : ℕ) :
    ∃ e : translate Q R i d ≅ Q (d+2*i), ∀ x,
      z d ((Q d).map (inversePower R b i) x) = ε^i * z _ (e.hom.app Z x) := by
  suffices ∀ k : ℤ, k = d+2*i → ∃ e : translate Q R i d ≅ Q k, ∀ x,
      z d ((Q d).map (inversePower R b i) x) = ε^i * z k (e.hom.app Z x) from this _ rfl
  induction i with
  | zero =>
    intro k hk
    obtain rfl : k = d := by omega
    refine ⟨Iso.refl _,fun x => ?_⟩
    erw [inversePower,CategoryTheory.Functor.map_id,pow_zero,one_mul]
    rfl
  | succ i ih =>
    intro D h
    obtain ⟨e,he⟩ := ih _ rfl
    have hD : D = (d+2*i)+2 := by omega
    clear h
    subst D
    refine ⟨Functor.isoWhiskerLeft R e ≪≫ t _,fun x => ?_⟩
    rw [inversePower,Functor.map_comp,ConcreteCategory.comp_apply,he]
    let k := d+2*i
    have n : e.hom.app Z ((Q d).map ((power R i).map b.inv) x) =
        (Q k).map b.inv (e.hom.app (R.obj Z) x) :=
      ConcreteCategory.congr_hom (e.hom.naturality b.inv) x
    erw [n]
    have l := hb k ((Q k).map b.inv (e.hom.app (R.obj Z) x))
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,b.inv_hom_id,
      CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at l
    change _ = ε^(i+1) * z (k+2) ((t k).hom.app Z (e.hom.app (R.obj Z) x))
    rw [l,pow_succ,mul_assoc,← mul_assoc ε,show ε * ε = 1 by rcases hs with rfl|rfl <;> decide,one_mul]

end

lemma pull {U V : AddCommGrpCat.{0}} (f : V →+ ℤ) (e : U ⟶ V) [IsIso e]
    (p : ℤ → Prop) (hf : Function.Injective f ∧ ∀ x, x ∈ Set.range f ↔ p x) :
    Function.Injective (f.comp e.hom) ∧ ∀ x, x ∈ Set.range (f.comp e.hom) ↔ p x := by
  have h := (ConcreteCategory.isIso_iff_bijective e).mp inferInstance
  refine ⟨hf.1.comp h.1,fun x => ?_⟩
  rw [← hf.2]
  exact ⟨fun ⟨a,ha⟩ => ⟨e a,ha⟩,fun ⟨b,hb⟩ => by
    obtain ⟨a,rfl⟩ := h.2 b
    exact ⟨a,hb⟩⟩

section
variable {M : Model} {c : Coordinates M} {Q : PiFamily} (e : ∀ d, L ⋙ Q d ≅ P d)
def coord (e : ∀ d, L ⋙ Q d ≅ P d) (c : Coordinates M) (d : ℤ) :
    (Q d).obj (L.obj M.Z) →+ ℤ := (c d).comp ((e d).hom.app M.Z).hom

lemma numer (hm : MapCalculation M) (hc : Normalized M c) (d : ℤ) (i : ℕ) :
    let f := (coord e c (d+2*i)).comp ((Q (d+2*i)).map (L.map M.j)).hom
    Function.Injective f ∧ ∀ x, x ∈ Set.range f ↔ numerator d i x := by
  let k := d+2*i
  have aux (r : ℤ) (hr : r = k) :
      let f := (coord e c r).comp ((Q r).map (L.map M.j)).hom
      Function.Injective f ∧ ∀ x, x ∈ Set.range f ↔ numerator d i x := by
    let a := (e r).hom.app M.Y
    have h : (coord e c r).comp ((Q r).map (L.map M.j)).hom =
        ((c r).comp ((P r).map M.j).hom).comp a.hom := by
      ext x
      exact congrArg (c r) (ConcreteCategory.congr_hom ((e r).hom.naturality M.j) x)
    dsimp only
    rw [h]
    apply pull
    obtain ⟨_,_,_,neg,pos⟩ := hm
    by_cases h0 : 0 ≤ r
    · have hi : IsIso ((P r).map M.j) := by
        obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h0
        exact (pos n).1
      apply pull
      refine ⟨(hc.1 r).1,fun x => ?_⟩
      rw [(hc.1 r).2,numerator]
      unfold k at hr
      subst r
      rw [and_iff_right h0,Int.even_add]
      simp
    · obtain ⟨hs,hz⟩ := neg r (by omega)
      refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun x => ?_⟩
      unfold k at hr
      rw [numerator,← hr,hz]
      simp [h0,eq_comm]
  exact aux _ rfl
end

lemma assemble [Preadditive C] (M : Model) (s : Shifts) (Q : PiFamily)
    (e : ∀ d, L ⋙ Q d ≅ P d) (c : Coordinates M)
    (a : L.obj M.Y ⟶ s.R.functor.obj (L.obj M.Y))
    (b : L.obj M.Z ≅ s.R.functor.obj (L.obj M.Z))
    (hm : MapCalculation M) (hc : Normalized M c)
    (hs : a ≫ s.R.functor.map (L.map M.j) = L.map M.j ≫ b.hom)
    (t : ∀ d, s.R.functor ⋙ Q d ≅ Q (d+2))
    (hb : ∀ d x, coord e c _ ((t d).hom.app _ ((Q d).map b.hom x)) = M.ε * coord e c d x) :
    Data M s Q e c a b := by
  refine ⟨hs,compatible _ _ _ hs,fun d => ⟨t d,hb d⟩,?_⟩
  intro d
  let R := s.R.functor
  let j := L.map M.j
  choose u hu using coefficients t b (coord e c) M.ε M.sign hb d
  let v (i : Idx) := ((coord e c (d+2*i.down)).comp ((Q _).map j).hom).comp
      ((u i.down).hom.app (L.obj M.Y)).hom
  have hz := pull (c d) ((e d).hom.app M.Z) _ (hc.1 d)
  refine ⟨v,fun i => pull _ _ _ (numer e hm hc d i.down),hz.1,hz.2,?_⟩
  intro i x
  change coord e c d ((Q d).map ((power R i.down).map j ≫ inversePower R b i.down) x) = _
  rw [Functor.map_comp,ConcreteCategory.comp_apply,hu]
  have h := ConcreteCategory.congr_hom ((u i.down).hom.naturality j) x
  exact congrArg (fun y => M.ε ^ i.down * coord e c _ y) h

lemma shifts (E : C ≌ C) (a : S ⋙ L ≅ L ⋙ E.functor) (b : T ⋙ L ≅ L ⋙ E.functor) :
    Nonempty Shifts := by
  let B := E.trans E
  let A := B.trans B
  let u : S ⋙ S ⋙ L ≅ L ⋙ B.functor :=
    Functor.isoWhiskerLeft S a ≪≫ Functor.isoWhiskerRight a E.functor
  let v : T2 ⋙ L ≅ L ⋙ B.functor :=
    Functor.isoWhiskerLeft T b ≪≫ Functor.isoWhiskerRight b E.functor
  let α : S4 ⋙ L ≅ L ⋙ A.functor :=
    Functor.isoWhiskerLeft (S ⋙ S) u ≪≫ Functor.isoWhiskerRight u B.functor
  let β : T2 ⋙ L ≅ L ⋙ B.inverse ⋙ A.functor :=
    v ≪≫ Functor.isoWhiskerLeft L (Functor.isoWhiskerRight B.counitIso.symm B.functor)
  exact ⟨⟨A,B.symm,α,β,⟨u⟩⟩⟩

local instance : L.{0}.IsLocalization convenientStableEquivalence :=
  inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)

lemma descend {U V : C ⥤ AddCommGrpCat.{0}} (a : L ⋙ U ≅ L ⋙ V) :
    ∃ t : U ≅ V, ∀ X, t.hom.app (L.obj X) = a.hom.app X := by
  let h := Localization.fullyFaithfulWhiskeringLeft L convenientStableEquivalence AddCommGrpCat.{0}
  refine ⟨h.preimageIso a,fun X => ?_⟩
  exact NatTrans.congr_app (h.map_preimage a.hom) X

/-- The forward shift removes two spectrum levels. Reindex the abelian
tail so both diagrams use literally the same levels and cube dimensions. -/
def offset (d : ℤ) : ℕ := tailStart (d+4)+2-tailStart (d+2)
def bump (d : ℤ) := (show Monotone (fun i : ℕ => offset d + i) from
  fun _ _ h => Nat.add_le_add_left h _).functor
instance (d : ℤ) : (bump d).Final :=
  (Monotone.final_functor_iff (show Monotone (fun i : ℕ => offset d + i) from
    fun _ _ h => Nat.add_le_add_left h _)).2 (fun n => ⟨n,Nat.le_add_left n _⟩)

lemma indices (d : ℤ) (i : ℕ) :
    tailStart (d+4)+i+2 = tailStart (d+2)+(bump d).obj i ∧
    excessDegree (d+4)+i = excessDegree (d+2)+(bump d).obj i := by
  change _ = _ + (offset d+i) ∧ _ = _ + (offset d+i)
  unfold offset tailStart excessDegree
  omega

abbrev stage (X : Seq.{0}) (k n : ℕ) :=
  AddCommGrpCat.of (Additive (Spaces.pi (n+2) (X.obj.stage k)))
def advance (X : Seq.{0}) (k n : ℕ) : stage X k n ⟶ stage X (k+1) (n+1) :=
  AddCommGrpCat.ofHom ((piMap (X.obj.structureMap k) (n+1)).comp
    (suspendPi (X.obj.stage k) n)).toAdditive
def reindex (X : Seq.{0}) {k n l m : ℕ} (h : k=l) (g : n=m) : stage X k n ≅ stage X l m :=
  eqToIso (congrArg₂ (stage X) h g)

lemma reindex_comm (X : Seq.{0}) {k n l m : ℕ} (h : k=l) (g : n=m) :
    advance X k n ≫ (reindex X (congrArg Nat.succ h) (congrArg Nat.succ g)).hom =
      (reindex X h g).hom ≫ advance X l m := by
  subst l m
  simp [reindex]

abbrev Dg (X : Seq.{0}) (d : ℤ) := stablePiDiagram X.obj d
def shiftTrans (X : Seq.{0}) (d : ℤ) :
    Dg (T2.obj X) (d+4) ⟶ bump d ⋙ Dg X (d+2) :=
  NatTrans.ofSequence (fun i => (reindex X (indices d i).1 (indices d i).2).hom) (by
    intro i
    have h : (bump d).map (homOfLE (Nat.le_succ i)) =
        homOfLE (Nat.le_succ ((bump d).obj i)) := Subsingleton.elim _ _
    simp only [Dg,Functor.comp_map,h,stablePiDiagram,Functor.ofSequence_map_homOfLE_succ]
    exact reindex_comm X (indices d i).1 (indices d i).2)

def shiftIso (X : Seq.{0}) (d : ℤ) : (P (d+4)).obj (T2.obj X) ≅ (P (d+2)).obj X := by
  have (i : ℕ) : IsIso ((shiftTrans X d).app i) :=
    (reindex X (indices d i).1 (indices d i).2).isIso_hom
  have : IsIso (shiftTrans X d) := NatIso.isIso_of_isIso_app _
  exact colim.mapIso (asIso (shiftTrans X d)) ≪≫ Functor.Final.colimitIso (bump d) (Dg X (d+2))

lemma shift_incl (X : Seq.{0}) (d : ℤ) (i : ℕ) :
    colimit.ι (Dg (T2.obj X) (d+4)) i ≫ (shiftIso X d).hom =
      (reindex X (indices d i).1 (indices d i).2).hom ≫ colimit.ι (Dg X (d+2)) ((bump d).obj i) := by
  change _ ≫ colimMap (shiftTrans X d) ≫ (Functor.Final.colimitIso _ _).hom = _
  rw [ι_colimMap_assoc,Functor.Final.ι_colimitIso_hom]
  rfl

def stageMap {X Y : Seq.{0}} (f : X ⟶ Y) (k n : ℕ) : stage X k n ⟶ stage Y k n :=
  AddCommGrpCat.ofHom (piMap (f.hom.level k) n).toAdditive

lemma reindex_nat {X Y : Seq.{0}} (f : X ⟶ Y) {k n l m : ℕ} (h : k=l) (g : n=m) :
    stageMap f k n ≫ (reindex Y h g).hom =
      (reindex X h g).hom ≫ stageMap f l m := by
  subst l m
  simp [reindex]

def forwardIso (d : ℤ) : T2 ⋙ P (d+4) ≅ P (d+2) :=
  NatIso.ofComponents (fun X => shiftIso X d) (by
    intro X Y f
    change colimMap (stablePiNatTrans (T2.map f).hom (d+4)) ≫ _ =
      _ ≫ colimMap (stablePiNatTrans f.hom (d+2))
    apply colimit.hom_ext
    intro i
    erw [ι_colimMap_assoc,shift_incl Y d i,← Category.assoc (colimit.ι _ i) (shiftIso X d).hom,shift_incl X d i,
      Category.assoc,ι_colimMap,← Category.assoc,← Category.assoc]
    exact congrArg (fun z => z ≫ colimit.ι (Dg Y (d+2)) ((bump d).obj i))
      (reindex_nat f (indices d i).1 (indices d i).2))

open JointGeometry.StableExcision.Specs

def quad {X : BasedSpace.{0}} {n : ℕ} (x : CubicalLoop (n+2) X) :=
  suspendFirstLoop (suspendFirstLoop (suspendFirstLoop (suspendFirstLoop x)))

abbrev SC := ∀ d : ℤ, P d ≅ S ⋙ P (d+1)
def fourAux (a : SC) (d : ℤ) : P d ≅ S4 ⋙ P (d+1+1+1+1) :=
  a d ≪≫ Functor.isoWhiskerLeft S (a (d+1) ≪≫ Functor.isoWhiskerLeft S
    (a (d+1+1) ≪≫ Functor.isoWhiskerLeft S (a (d+1+1+1))))

def four' (a : SC) (d k : ℤ) (h : d+1+1+1+1 = k) : P d ≅ S4 ⋙ P k := h ▸ fourAux a d
def four (a : SC) (d : ℤ) := four' a d (d+4) (by omega)

lemma transport (s : Shifts) (Q : PiFamily) (e : ∀ d, L ⋙ Q d ≅ P d)
    (a : SC) (d : ℤ) :
    ∃ t : s.R.functor ⋙ Q d ≅ Q (d+2), ∀ (X : Seq.{0}) (g : S4.obj X ⟶ T2.obj X),
      (Q d).map (action s g) ≫ t.hom.app (L.obj X) ≫ (e _).hom.app X =
        (e d).hom.app X ≫ (four a d).hom.app X ≫ (P (d+4)).map g ≫ (forwardIso d).hom.app X := by
  let m : L ⋙ Q d ≅ L ⋙ s.A.functor ⋙ Q (d+4) :=
    e d ≪≫ four a d ≪≫ Functor.isoWhiskerLeft S4 (e (d+4)).symm ≪≫
      Functor.isoWhiskerRight s.α (Q (d+4))
  obtain ⟨u,hu⟩ := descend (U := Q d) (V := s.A.functor ⋙ Q (d+4)) m
  let n : L ⋙ s.R.functor ⋙ Q d ≅ L ⋙ Q (d+2) :=
    Functor.isoWhiskerLeft (L ⋙ s.R.functor) u ≪≫
    Functor.isoWhiskerRight s.β.symm (Q (d+4)) ≪≫
    Functor.isoWhiskerLeft T2 (e (d+4)) ≪≫ forwardIso d ≪≫ (e (d+2)).symm
  obtain ⟨t,ht⟩ := descend (U := s.R.functor ⋙ Q d) (V := Q (d+2)) n
  refine ⟨t,fun X g => ?_⟩
  rw [ht]
  dsimp only [n,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom,Functor.whiskerLeft_app,Functor.whiskerRight_app,Functor.comp_obj]
  erw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id_app,Category.comp_id,
    ← Category.assoc,u.hom.naturality,hu]
  dsimp only [m,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom,Functor.whiskerLeft_app,Functor.whiskerRight_app,Functor.comp_map]
  unfold action
  erw [s.A.functor.map_preimage]
  simp only [Functor.map_comp,Category.assoc]
  have h : (Q (d+4)).map (L.map g) ≫ (e (d+4)).hom.app (T2.obj X) =
      (e (d+4)).hom.app (S4.obj X) ≫ (P (d+4)).map g := (e _).hom.naturality g
  erw [← Category.assoc ((Q _).map (s.α.hom.app X)),← (Q _).map_comp,
    Iso.hom_inv_id_app,(Q _).map_id,Category.id_comp,
    ← Category.assoc ((Q _).map (s.β.hom.app X)),← (Q _).map_comp,
    Iso.hom_inv_id_app,(Q _).map_id,Category.id_comp,
    ← Category.assoc ((Q _).map (L.map g)),h,Category.assoc,Iso.inv_hom_id_app_assoc]
  rfl

abbrev Box := Fin 4 → I
abbrev Susp4 (X : BasedSpace.{0}) := suspension (suspension (suspension (suspension X)))

lemma packed (X : BasedSpace.{0}) (z : Susp4 X) : ∃ t x, pack X t x = z := by
  induction z using Quot.inductionOn with | _ p =>
    obtain ⟨a,z⟩ := p
    induction z using Quot.inductionOn with | _ p =>
      obtain ⟨b,z⟩ := p
      induction z using Quot.inductionOn with | _ p =>
        obtain ⟨c,z⟩ := p
        induction z using Quot.inductionOn with | _ p =>
          exact ⟨![a,b,c,p.1],p.2,rfl⟩

def collapse {K : Type} [TopologicalSpace K] [LocallyCompactSpace K]
    {X Y : BasedSpace.{0}} (p : K → I → X → Y)
    (h : Continuous (fun z : K × I × X => p z.1 z.2.1 z.2.2))
    (hp : ∀ k t x, t = 0 ∨ t = 1 ∨ x = X.point → p k t x = Y.point) :
    C(K × suspension X,Y) :=
  ⟨fun z => Quot.lift (fun w : I × X => p z.1 w.1 w.2)
    (fun _ _ r => (hp _ _ _ r.1).trans (hp _ _ _ r.2).symm) z.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right h⟩

def descendBox {X Y : BasedSpace.{0}} (p : Box → X → Y)
    (h : Continuous (fun z : Box × X => p z.1 z.2))
    (hp : ∀ t x, (∃ i, t i = 0 ∨ t i = 1) ∨ x = X.point → p t x = Y.point) :
    BasedMap (Susp4 X) Y := by
  let u := collapse (fun a : I × I × I => fun b x => p ![a.1,a.2.1,a.2.2,b] x)
    (h.comp (show Continuous (fun z : (I × I × I) × I × X =>
      (![z.1.1,z.1.2.1,z.1.2.2,z.2.1],z.2.2)) from by
        apply Continuous.prodMk _ continuous_snd.snd
        apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop))
    (by intro a b x l; apply hp; rcases l with l|l|l
        · exact .inl ⟨3,.inl l⟩
        · exact .inl ⟨3,.inr l⟩
        · exact .inr l)
  let v := collapse (fun a : I × I => fun b x => u ((a.1,a.2,b),x))
    (u.continuous.comp (show Continuous (fun z : (I × I) × I × suspension X =>
      ((z.1.1,z.1.2,z.2.1),z.2.2)) from by fun_prop))
    (by intro a b x l; rcases l with l|l|rfl
        · induction x using Quot.inductionOn with | _ w => exact hp _ _ (.inl ⟨2,.inl l⟩)
        · induction x using Quot.inductionOn with | _ w => exact hp _ _ (.inl ⟨2,.inr l⟩)
        · exact hp _ _ (.inr rfl))
  let w := collapse (fun a : I => fun b x => v ((a,b),x))
    (v.continuous.comp (show Continuous (fun z : I × I × suspension (suspension X) =>
      ((z.1,z.2.1),z.2.2)) from by fun_prop))
    (by intro a b x l; rcases l with l|l|rfl
        · induction x using Quot.inductionOn with | _ z =>
            obtain ⟨s,r⟩ := z; induction r using Quot.inductionOn with | _ q =>
              exact hp ![a,b,s,q.1] q.2 (.inl ⟨1,.inl l⟩)
        · induction x using Quot.inductionOn with | _ z =>
            obtain ⟨s,r⟩ := z; induction r using Quot.inductionOn with | _ q =>
              exact hp ![a,b,s,q.1] q.2 (.inl ⟨1,.inr l⟩)
        · exact hp _ _ (.inr rfl))
  refine suspDesc w ?_
  rintro ⟨a,x⟩ (l|l|l)
  · induction x using Quot.inductionOn with | _ z =>
      obtain ⟨b,y⟩ := z; induction y using Quot.inductionOn with | _ q =>
        obtain ⟨c,v⟩ := q; induction v using Quot.inductionOn with | _ r =>
          exact hp ![a,b,c,r.1] r.2 (.inl ⟨0,.inl l⟩)
  · induction x using Quot.inductionOn with | _ z =>
      obtain ⟨b,y⟩ := z; induction y using Quot.inductionOn with | _ q =>
        obtain ⟨c,v⟩ := q; induction v using Quot.inductionOn with | _ r =>
          exact hp ![a,b,c,r.1] r.2 (.inl ⟨0,.inr l⟩)
  · change x = _ at l
    subst x
    exact hp _ _ (.inr rfl)

lemma descendBox_apply {X Y : BasedSpace.{0}} (p : Box → X → Y) (h hp) (t : Box) (x : X) :
    descendBox p h hp (pack X t x) = p t x := by
  change p ![t 0,t 1,t 2,t 3] x = _
  congr 1
  funext i
  fin_cases i <;> rfl

def bond (X : Seq.{0}) (i : ℕ) (s : I) (x : X.obj.stage i) :=
  X.obj.structureMap i (suspMk _ s x)

lemma makeAction (X : Seq.{0}) (p : ∀ i, Box → X.obj.stage i → X.obj.stage (i+2))
    (h : ∀ i, Continuous (fun z : Box × X.obj.stage i => p i z.1 z.2))
    (hp : ∀ i t x, (∃ j, t j = 0 ∨ t j = 1) ∨ x = (X.obj.stage i).point →
      p i t x = (X.obj.stage (i+2)).point)
    (hs : ∀ i t x s, p (i+1) t (bond X i s x) = bond X (i+2) s (p i t x)) :
    ∃ f : S4.obj X ⟶ T2.obj X, ∀ i t x, f.hom.level i (pack _ t x) = p i t x := by
  let l := fun i => descendBox (p i) (h i) (hp i)
  refine ⟨ObjectProperty.homMk { level := l, commute := ?_ },fun i => descendBox_apply (p i) (h i) (hp i)⟩
  intro i s z
  obtain ⟨t,x,rfl⟩ := packed (X.obj.stage i) z
  change l (i+1) (pack _ t (bond X i s x)) = bond X (i+2) s (l i (pack _ t x))
  unfold l
  rw [descendBox_apply,descendBox_apply,hs]

open KTheoryFoundations.Topology Opposite MonoidalCategory CartesianMonoidalCategory
open PermutationSpec (Deg)
open private realizationChart productInverse productInverseCurried productInverse_projection
  realizationChart_naturality realizationChart_map from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

lemma joint {A B : SSet.{0}} (x : realization.obj A) (y : realization.obj B) :
    ∃ (q : Deg) (a : A.obj q) (b : B.obj q) (t : PermutationSpec.D q),
      realizationChart a t = x ∧ realizationChart b t = y := by
  obtain ⟨e,he⟩ := realizationProduct A B
  let z := e.inv (x,y)
  have h := he z
  unfold z at h
  erw [← TopCat.comp_app,e.inv_hom_id] at h
  change (x,y) = (realization.map (fst _ _) z,realization.map (snd _ _) z) at h
  obtain ⟨m,⟨a,b⟩,⟨t⟩,hz⟩ := exists_simplexMap_eq _ z
  change realizationChart (X := A ⊗ B) (a,b) t = z at hz
  erw [← hz,realizationChart_naturality,realizationChart_naturality] at h
  exact ⟨op m,a,b,t,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩

lemma together {A B : SSet.{0}} {X Y : BasedSpace.{0}}
    (a : realization.obj A ≃ₜ X) (b : realization.obj B ≃ₜ Y) (x : X) (y : Y) :
    ∃ (q : Deg) (u : A.obj q) (v : B.obj q) (t : PermutationSpec.D q),
      a (realizationChart u t) = x ∧ b (realizationChart v t) = y := by
  obtain ⟨q,u,v,t,h,k⟩ := joint (A := A) (B := B) (a.symm x) (b.symm y)
  exact ⟨q,u,v,t,a.eq_symm_apply.mp h,b.eq_symm_apply.mp k⟩

lemma contPair {A B D : SSet.{0}} {X Y Z : BasedSpace.{0}}
    (a : realization.obj A ≃ₜ X) (b : realization.obj B ≃ₜ Y)
    (c : realization.obj D ≃ₜ Z) (p : A ⊗ B ⟶ D) (y : C(Box,Y)) :
    Continuous (fun z : Box × X => c (realization.map p
      (productInverse (X := A) (Y := B) (a.symm z.2,b.symm (y z.1))))) := by
  let v : C(Box,realization.obj B) := ⟨_,b.symm.continuous.comp y.continuous⟩
  let F := (ContinuousMap.compRightContinuousMap (realization.obj (A ⊗ B)) v).comp (productInverseCurried A B)
  exact c.continuous.comp ((realization.map p).hom.continuous.comp
    (F.uncurry.continuous.comp ((a.symm.continuous.comp continuous_snd).prodMk continuous_fst)))

abbrev kuLevel (M : Model) (i : ℕ) := (model M.a M.v).level i

def simpMul (M : Model) (i : ℕ) :
    (kuLevel M i).obj ⊗ (kuLevel M 2).obj ⟶ (kuLevel M (i+2)).obj where
  app q := TypeCat.ofHom fun z => M.r.pair q i 2 z.1 z.2
  naturality p q f := by
    apply ConcreteCategory.hom_ext
    intro z
    exact (M.r.simpNat f i 2 z.1 z.2).symm

def kuPair (M : Model) (i : ℕ) (x : M.Y.obj.stage i) (y : M.Y.obj.stage 2) :=
  M.e (i+2) (realization.map (simpMul M i)
    (productInverse (X := (kuLevel M i).obj) (Y := (kuLevel M 2).obj)
      ((M.e i).symm x,(M.e 2).symm y)))

lemma ku_chart (M : Model) (i : ℕ) (q : Deg) (x : (kuLevel M i).obj.obj q)
    (y : (kuLevel M 2).obj.obj q) (t : PermutationSpec.D q) :
    kuPair M i (M.e i (realizationChart x t)) (M.e 2 (realizationChart y t)) =
      M.e (i+2) (realizationChart (M.r.pair q i 2 x y) t) := by
  unfold kuPair
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  have h := productInverse_projection (kuLevel M i).obj (kuLevel M 2).obj
    (realizationChart (X := (kuLevel M i).obj ⊗ (kuLevel M 2).obj) (x,y) t)
  change productInverse (realization.map (fst _ _) _,realization.map (snd _ _) _) = _ at h
  erw [realizationChart_naturality,realizationChart_naturality] at h
  erw [h,realizationChart_naturality]
  rfl

open DiagonalSpec (block)
open PermutationSpec (swapBlocks Edge time)
open Diagonal (A bl br sl sr al am ar)
lemma rotate (i : ℕ) :
    ((block (Equiv.refl (Fin i)) (swapBlocks 1 2)).trans (A i 1 2)).trans
      (block (finRotate (i+1)) (Equiv.refl (Fin 2))) =
      (A i 2 1).trans (finRotate (i+2+1)) := by
  apply Equiv.ext
  apply Fin.addCases
  · intro k
    simp only [Equiv.trans_apply,bl,al,Equiv.refl_apply]
    rw [show finRotate (i+1) (Fin.castAdd 1 k) = k.succ from finRotate_of_lt k.isLt,
        show finRotate (i+2+1) (Fin.castAdd 1 (Fin.castAdd 2 k)) =
          (Fin.castAdd 2 k).succ from finRotate_of_lt (Fin.castAdd 2 k).isLt]
    rfl
  apply Fin.addCases
  · intro k
    simp only [Equiv.trans_apply,br,sl,ar,am,Equiv.refl_apply]
    rw [show finRotate (i+2+1) (Fin.castAdd 1 (Fin.natAdd i k)) =
          (Fin.natAdd i k).succ from finRotate_of_lt (Fin.natAdd i k).isLt]
    apply Fin.ext
    simp [Fin.val_natAdd]; omega
  · intro k
    fin_cases k
    simp only [Equiv.trans_apply,br,sr,am,ar,bl]
    change Fin.castAdd 2 (finRotate (i+1) (Fin.last i)) = finRotate (i+2+1) (Fin.last _)
    rw [finRotate_last,finRotate_last]
    rfl

lemma ku_move (M : Model) {i : ℕ} {q : Deg} (s : Edge q)
    (x : (kuLevel M i).obj.obj q) (y : (kuLevel M 2).obj.obj q) :
    M.r.pair q (i+1) 2 ((model M.a M.v).act ⟨_,.susp s⟩ x) y =
      (model M.a M.v).act ⟨_,.susp s⟩ (M.r.pair q i 2 x y) := by
  erw [Diagonal.stepPair M.r,Diagonal.stepPair M.r,Diagonal.pl,Diagonal.pa,
    Diagonal.ps M.r (DiagonalSpec.susp M.r q s) y,Diagonal.pr,
    Diagonal.pc,Diagonal.pc,Diagonal.pa,Diagonal.pc,rotate]

lemma z_move (M : Model) {i : ℕ} {q : Deg} (s : Edge q)
    (x : DiagonalSpec.Level (model M.a M.v) i q) (y : DiagonalSpec.Level (model M.a M.v) 2 q) :
    M.L.mul (CentralSpec.advance M.L x s) y =
      CentralSpec.advance M.L (M.L.mul x y) s := by
  have l {a b c : ℕ} (e : DiagonalSpec.E a c)
      (u : DiagonalSpec.Level (model M.a M.v) a q)
      (v : DiagonalSpec.Level (model M.a M.v) b q) :
      M.L.mul (M.L.act e u) v = M.L.act (block e (Equiv.refl _)) (M.L.mul u v) := by
    simpa only [M.laws.id] using M.laws.equiv e (Equiv.refl _) u v
  have r {a b c : ℕ} (e : DiagonalSpec.E b c)
      (u : DiagonalSpec.Level (model M.a M.v) a q)
      (v : DiagonalSpec.Level (model M.a M.v) b q) :
      M.L.mul u (M.L.act e v) = M.L.act (block (Equiv.refl _) e) (M.L.mul u v) := by
    simpa only [M.laws.id] using M.laws.equiv (Equiv.refl _) e u v
  unfold CentralSpec.advance
  erw [l,M.laws.assoc,M.laws.switch (M.L.unit q s) y,r,M.laws.comp,M.laws.comp,
    M.laws.assoc,M.laws.comp,rotate]

lemma triple {A B : SSet.{0}} {X Y : BasedSpace.{0}}
    (a : realization.obj A ≃ₜ X) (b : realization.obj B ≃ₜ Y) (x : X) (y : Y) (s : I) :
    ∃ (q : Deg) (u : A.obj q) (v : B.obj q) (t : PermutationSpec.D q) (e : Edge q),
      a (realizationChart u t) = x ∧ b (realizationChart v t) = y ∧ time e t = s := by
  obtain ⟨q,u,v,t,rfl,rfl⟩ := together a b x y
  obtain ⟨r,f,e,w,h⟩ := PermutationRestriction.prismCover (p := q) (t,s)
  refine ⟨r,A.map f u,B.map f v,w,e,?_,?_,congrArg Prod.snd h⟩
  · exact congrArg a ((realizationChart_map f.unop u w).trans
      (congrArg (realizationChart u) (congrArg Prod.fst h)))
  · exact congrArg b ((realizationChart_map f.unop v w).trans
      (congrArg (realizationChart v) (congrArg Prod.fst h)))

open BottDiagonalProduct (lev pair realizes_pair)
lemma ku_bond (M : Model) (i : ℕ) (x : M.Y.obj.stage i) (y : M.Y.obj.stage 2) (s : I) :
    kuPair M (i+1) (bond M.Y i s x) y = bond M.Y (i+2) s (kuPair M i x y) := by
  obtain ⟨q,u,v,t,e,rfl,rfl,rfl⟩ := triple (M.e i) (M.e 2) x y s
  have step' (k) (z : (kuLevel M k).obj.obj q) :
      bond M.Y k (time e t) (M.e k (realizationChart z t)) =
        M.e (k+1) (realizationChart ((model M.a M.v).act ⟨_,.susp e⟩ z) t) :=
    M.estep k q z t e
  erw [step',ku_chart,ku_chart,step',ku_move]

lemma z_bond (M : Model) (i : ℕ) (x : M.Z.obj.stage i) (y : M.Z.obj.stage 2) (s : I) :
    pair M (i+1) 2 (bond M.Z i s x) y = bond M.Z (i+2) s (pair M i 2 x y) := by
  obtain ⟨q,u,v,t,e,rfl,rfl,rfl⟩ := triple (M.chart i) (M.chart 2) x y s
  have step' (k) (z : (lev M k).obj.obj q) :
      bond M.Z k (time e t) (M.chart k (realizationChart z t)) =
        M.chart (k+1) (realizationChart (X := (lev M (k+1)).obj) (CentralSpec.advance M.L z e) t) :=
    M.step k q z t e
  erw [step',realizes_pair,realizes_pair,step',z_move]

lemma ku_pt (M : Model) (i : ℕ) (q : Deg) (t : PermutationSpec.D q) :
    M.e i (realizationChart ((kuLevel M i).pt q) t) = (M.Y.obj.stage i).point :=
  (congrArg (M.e i) (PermutationRestriction.Realize.chart_pt _ q t)).trans (M.ept i)

lemma ku_exists (M : Model) (y : CubeAt M.Y 2 2) : ∃ f, KuAction M y f := by
  have h (i : ℕ) (t : Box) (x : M.Y.obj.stage i)
      (l : (∃ j, t j = 0 ∨ t j = 1) ∨ x = (M.Y.obj.stage i).point) :
      kuPair M i x (y t) = (M.Y.obj.stage (i+2)).point := by
    rcases l with l|rfl
    · obtain ⟨q,u,w,e,hx,_⟩ := BottDiagonalMap.cover M i x 0
      rw [GenLoop.boundary y _ l,← hx,← ku_pt M 2 q w,ku_chart,M.r.right]
      exact ku_pt M _ _ _
    · obtain ⟨q,u,w,e,hx,_⟩ := BottDiagonalMap.cover M 2 (y t) 0
      rw [← hx,← ku_pt M i q w,ku_chart,M.r.left]
      exact ku_pt M _ _ _
  obtain ⟨f,hf⟩ := makeAction M.Y (fun i t x => kuPair M i x (y t))
    (fun i => contPair (M.e i) (M.e 2) (M.e (i+2)) (simpMul M i) y.val)
    h (fun i t x => ku_bond M i x (y t))
  exact ⟨f,kuPair M,ku_chart M,hf⟩

lemma z_exists (M : Model) (y : CubeAt M.Y 2 2) : ∃ g, ZAction M y g := by
  let v := mapLoop (M.j.hom.level 2) y
  have h (i : ℕ) (t : Box) (x : M.Z.obj.stage i)
      (l : (∃ j, t j = 0 ∨ t j = 1) ∨ x = (M.Z.obj.stage i).point) :
      pair M i 2 x (v t) = (M.Z.obj.stage (i+2)).point := by
    rcases l with l|rfl
    · rw [GenLoop.boundary v _ l]; exact BottDiagonalProduct.pair_right M _ _ _
    exact BottDiagonalProduct.pair_left M _ _ _
  obtain ⟨g,hg⟩ := makeAction M.Z (fun i t x => pair M i 2 x (v t))
    (fun i => contPair (M.chart i) (M.chart 2) (M.chart (i+2))
      (BottDiagonalProduct.simPair M i 2) v.val) h (fun i t x => z_bond M i x (v t))
  exact ⟨g,pair M,realizes_pair M,hg⟩

variable {M : Model} {y : CubeAt M.Y 2 2}

lemma strict_square {f : S4.obj M.Y ⟶ T2.obj M.Y} {g : S4.obj M.Z ⟶ T2.obj M.Z}
    (hf : KuAction M y f) (hg : ZAction M y g) :
    f ≫ T2.map M.j = S4.map M.j ≫ g := by
  obtain ⟨p,hp,hf⟩ := hf
  obtain ⟨r,hr,hg⟩ := hg
  apply ObjectProperty.hom_ext
  apply SpectrumMap.ext
  intro i z
  obtain ⟨t,x,rfl⟩ := packed (M.Y.obj.stage i) z
  change M.j.hom.level (i+2) (f.hom.level i (pack _ t x)) =
    g.hom.level i (pack _ t (M.j.hom.level i x))
  rw [hf,hg]
  obtain ⟨q,u,v,w,hx,hy⟩ := together (M.e i) (M.e 2) x (y t)
  erw [← hx,← hy,hp,M.loc,M.loc,M.loc,hr,M.laws.locMul]

open BottDiagonalProduct (stage_iso qcl cls_natural)
lemma positive_exists (M : Model) (hm : MapCalculation M) : ∃ y, Positive M y := by
  obtain ⟨h,he,hi,_,hj⟩ := hm
  obtain ⟨x,hx⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (hi 2)).2 M.u
  obtain ⟨a,ha⟩ := stage_iso M 2 (k := 2) (n := 2) (by decide) (by decide)
  obtain ⟨b,hb⟩ := a.surjective ((P 2).map M.j x)
  obtain ⟨r,hr⟩ := (BottDiagonalMap.level_bij M (BottDiagonalMap.perfect M) 2).2 b
  induction r using Quotient.inductionOn with
  | _ y =>
    have eq : cls M.Y 2 (by decide) y = x := by
      apply ((ConcreteCategory.isIso_iff_bijective _).mp (hj 2).1).1
      erw [cls_natural,← ha,← hb,← hr]
      rfl
    refine ⟨y,fun k hk => ?_⟩
    have l : k = h := by
      apply ObjectProperty.hom_ext
      apply SpectrumMap.ext
      intro i z
      obtain ⟨q,u,t,_,rfl,_⟩ := BottDiagonalMap.cover M i z 0
      exact (hk _ _ _ _).trans (he _ _ _ _).symm
    rw [l,eq,hx]

lemma positive_coeff {c : Coordinates M} (hc : Normalized M c) (hy : Positive M y) :
    c 2 (cls M.Z 2 (by decide) (mapLoop (M.j.hom.level 2) y)) = 1 := by
  obtain ⟨h,he,_,hj⟩ := hc.2
  rw [← cls_natural]
  exact (hj 2 _).trans ((congrArg (M.c 2) (hy h he)).trans M.norm)

open private at_tail from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuLevelSigns
lemma cls_eq (X : Seq.{0}) (d : ℤ) {k n i : ℕ} (h : d + k = n + (2 : ℤ))
    (x : CubeAt X k n) (y : CubeAt X (tailStart d+i) (excessDegree d+i))
    (hk : k = tailStart d+i) (hn : n = excessDegree d+i) (he : HEq x y) :
    cls X d h x = colimit.ι (Dg X d) i (qcl y) := by
  subst k n
  rw [eq_of_heq he]
  exact at_tail _ _ _ _

def Suspends (a : SC) : Prop :=
  ∀ (X : Seq.{0}) (d : ℤ) (i n : ℕ) (h : d + i = n + (2 : ℤ)) (x : CubeAt X i n),
    (a d).hom.app X (cls X d h x) =
      cls (S.obj X) (d+1) (k := i) (n := n+1) (by omega) (suspendFirstLoop x)

lemma suspension_data (h : JointGeometry.StableExcision.Specs.Expected.stableSuspensionComparison.{0}) :
    ∃ a, Suspends a := by
  obtain ⟨a,hn,hr⟩ := h
  let b : SC := fun d => NatIso.ofComponents (fun X => a X.obj d) (fun f => hn f.hom d)
  refine ⟨b,?_⟩
  intro X d k n hd x
  obtain ⟨i,rfl,rfl⟩ : ∃ i, k = tailStart d+i ∧ n = excessDegree d+i :=
    ⟨k-tailStart d,by unfold tailStart; omega,by unfold excessDegree tailStart; omega⟩
  obtain ⟨y,hy,he⟩ := hr X.obj d i x
  rw [at_tail]
  refine Eq.trans (show (a X.obj d).hom (colimit.ι (Dg X d) i (qcl x)) = _ from he) ?_
  exact (cls_eq (S.obj X) (d+1) _ _ y (by unfold tailStart; omega)
    (by unfold excessDegree tailStart; omega) hy.symm).symm

lemma four_cls {a : SC} (ha : Suspends a) (X : Seq.{0}) (d k : ℤ)
    (hk : d+1+1+1+1 = k) {i n : ℕ} (h : d + i = n + (2 : ℤ)) (x : CubeAt X i n) :
    (four' a d k hk).hom.app X (cls X d h x) =
      cls (S4.obj X) k (k := i) (n := n+4) (by omega) (quad x) := by
  subst k
  change (a (d+1+1+1)).hom.app (S.obj (S.obj (S.obj X))) ((a (d+1+1)).hom.app
    (S.obj (S.obj X)) ((a (d+1)).hom.app (S.obj X) ((a d).hom.app X (cls X d h x)))) = _
  rw [ha,ha,ha,ha]
  rfl

lemma reindex_cube (X : Seq.{0}) {k n l m : ℕ} (h : k=l) (g : n=m)
    (x : CubeAt X k n) :
    (reindex X h g).hom (qcl x) = qcl (X := X) (k := l) (n := m)
      (cast (congrArg₂ (fun s t => ↥(CubeAt X s t)) h g) x) := by
  subst l m
  rfl

lemma forward_cls (X : Seq.{0}) (d : ℤ) {k n : ℕ} (h : d+4+k = n + (2 : ℤ))
    (x : CubeAt (T2.obj X) k n) :
    (forwardIso d).hom.app X (cls (T2.obj X) (d+4) h x) =
      cls X (d+2) (k := k+2) (n := n) (by omega) x := by
  obtain ⟨i,rfl,rfl⟩ : ∃ i, k = tailStart (d+4)+i ∧ n = excessDegree (d+4)+i :=
    ⟨k-tailStart (d+4),by unfold tailStart; omega,by unfold excessDegree tailStart; omega⟩
  rw [at_tail]
  refine (ConcreteCategory.congr_hom (shift_incl X d i) (qcl x)).trans ?_
  erw [ConcreteCategory.comp_apply,reindex_cube]
  symm
  apply cls_eq _ _ _ _ _ (indices d i).1 (indices d i).2
  exact (cast_heq _ _).symm

def twist (n : ℕ) : Equiv.Perm (Fin (n+2+4)) :=
  (swapBlocks 4 (n+2)).trans (finCongr (by omega))

lemma twist_even (n : ℕ) : (twist n).sign = 1 := by
  apply Units.ext
  change ((twist n).sign : ℤ) = 1
  rw [← BottBlockSigns.sg_self,twist,BottBlockSigns.sg_trans,BottBlockSigns.sg_swap,
    BottBlockSigns.sg_cast,one_mul]
  exact ((show Even (4 : ℕ) from ⟨2,rfl⟩).mul_right _).neg_one_pow

lemma twist_apply (n : ℕ) (w : Fin (n+2+4) → I) :
    w ∘ twist n = Fin.append (fun i : Fin (n+2) => w ⟨4+i.val,by omega⟩)
      (fun j : Fin 4 => w ⟨j.val,by omega⟩) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [twist,sl]; congr 1; apply Fin.ext; simp; omega
  | right i => simp [twist,sr]; rfl

/-- First-coordinate suspension puts four parameters before the original
cube. The stage pairing puts them last. Both this permutation and the
level-block interchange with the level-two Bott representative are even. -/
lemma product_class {g : S4.obj M.Z ⟶ T2.obj M.Z} (hg : ZAction M y g)
    {m : Product M} (hm : Induced M m)
    (d : ℤ) {i n : ℕ} (h : d+i = n + (2 : ℤ)) (x : CubeAt M.Z i n) :
    cls M.Z (d+2) (k := i+2) (n := n+4) (by omega) (mapLoop (g.hom.level i) (quad x)) =
      m d 2 (cls M.Z d h x) (cls M.Z 2 (k := 2) (n := 2) (by decide) (mapLoop (M.j.hom.level 2) y)) := by
  obtain ⟨p,hp,hg⟩ := hg
  obtain ⟨r,hr,hm⟩ := hm
  let v := mapLoop (M.j.hom.level 2) y
  obtain ⟨z,hz,he⟩ := hm d 2 i 2 n 2 h (by decide) x v
  rw [he,((show Even (2 : ℕ) from ⟨1,rfl⟩).mul_left i).neg_one_pow,one_smul]
  let w : CubeAt M.Z (i+2) (n+4) := mapLoop (g.hom.level i) (quad x)
  have e : qcl w = qcl z := by
    have H : ∀ t, w t = z (t ∘ twist n) := by
      intro t
      rw [twist_apply,hz]
      let b : Box := fun j => t ⟨j.val,by omega⟩
      let a : Fin (n+2) → I := fun j => t ⟨4+j.val,by omega⟩
      have l : quad x t = pack _ b (x a) := by
        change pack _ b (x (Fin.tail (Fin.tail (Fin.tail (Fin.tail t))))) = _
        have eq : Fin.tail (Fin.tail (Fin.tail (Fin.tail t))) = a := by
          funext j
          apply congrArg t
          apply Fin.ext
          simp; omega
        rw [eq]
      change g.hom.level i (quad x t) = r i 2 (x a) (v b)
      rw [l,hg]
      change p i 2 (x a) (v b) = _
      obtain ⟨q,u,v',s,hu,hv⟩ := together (M.chart i) (M.chart 2) (x a) (v b)
      rw [← hu,← hv,hp,hr]
    have o := KuCubeSigns.orientation (M.Z.obj.stage (i+2)) _ (twist n) z w H
    rw [ite_eq_left (twist_even n)] at o
    exact congrArg Additive.ofMul o
  obtain ⟨a,ha⟩ := stage_iso M (d+2) (k := i+2) (n := n+4) (by omega) (by omega)
  exact (ha w).symm.trans ((congrArg a e).trans (ha z))

lemma acts {a : SC} (ha : Suspends a) {c : Coordinates M} {m : Product M}
    (hc : Normalized M c) (hm : Induced M m) (hl : Laws M c m)
    {g : S4.obj M.Z ⟶ T2.obj M.Z} (hy : Positive M y) (hg : ZAction M y g)
    (d : ℤ) (z : G M d) :
    c _ ((forwardIso d).hom.app M.Z ((P (d+4)).map g ((four a d).hom.app M.Z z))) = c d z := by
  have h : d + (↑(tailStart d+1) : ℤ) = (↑(excessDegree d+1) : ℤ) + 2 := by
    unfold tailStart excessDegree; omega
  obtain ⟨e,he⟩ := stage_iso M d h (by omega)
  obtain ⟨u,rfl⟩ := e.surjective z
  induction u using Quotient.inductionOn with
  | _ x =>
    change c _ ((forwardIso d).hom.app M.Z ((P (d+4)).map g
      ((four a d).hom.app M.Z (e (qcl x))))) = c d (e (qcl x))
    rw [he,four,four_cls ha,cls_natural,forward_cls,product_class hg hm,hl.1,
      positive_coeff hc hy,mul_one]

section
variable [Preadditive C]
lemma additive (d : ℤ) : (Triangles.P.{0} d).Additive := by
  let : HasFiniteBiproducts stableCategory.{0} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  have : HasBinaryBiproducts stableCategory.{0} := hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨x,hx⟩ := Triangles.repAll.{0} d
  constructor
  intro X Y f g
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro y
  obtain ⟨a,rfl⟩ := (hx X).2 y
  let F := Triangles.P.{0} d
  change F.map (f+g) (F.map a x) = F.map f (F.map a x) + F.map g (F.map a x)
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    ← F.map_comp,← F.map_comp,← F.map_comp,Preadditive.comp_add]
  exact Triangles.addEval F _ x hx Y _ _

omit [Preadditive C] in
lemma identify (Q : PiFamily) (e : ∀ d, L ⋙ Q d ≅ P d) (d : ℤ) :
    Nonempty (Triangles.P.{0} d ≅ Q d) := by
  obtain ⟨a,_⟩ := descend (U := Triangles.P d) (V := Q d) (Triangles.πfac d ≪≫ (e d).symm)
  exact ⟨a⟩

lemma detects (Q : PiFamily) (e : ∀ d, L ⋙ Q d ≅ P d) {X Z : C}
    (f : X ⟶ Z) (h : ∀ d, IsIso ((Q d).map f)) : IsIso f := by
  apply Telescope.detect
  intro d
  obtain ⟨a⟩ := identify Q e d
  have h' : (Triangles.P d).map f = a.hom.app X ≫ (Q d).map f ≫ a.inv.app Z := by
    rw [← Category.assoc,← a.hom.naturality,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
  rw [h']
  infer_instance

lemma qadd (Q : PiFamily) (e : ∀ d, L ⋙ Q d ≅ P d) (d : ℤ) : (Q d).Additive := by
  have := additive d
  exact Functor.additive_of_iso (Classical.choice (identify Q e d))

lemma signed (Q : PiFamily) (e : ∀ d, L ⋙ Q d ≅ P d) (s : Shifts) {c : Coordinates M}
    {m : Product M} (hc : Normalized M c) (hm : Induced M m) (hl : Laws M c m)
    {g : S4.obj M.Z ⟶ T2.obj M.Z} (hy : Positive M y) (hg : ZAction M y g)
    {a : SC} (ha : Suspends a) (d : ℤ) :
    ∃ t : s.R.functor ⋙ Q d ≅ Q (d+2), ∀ x,
      coord e c _ (t.hom.app _ ((Q d).map (M.ε • action s g) x)) =
        M.ε * coord e c d x := by
  have := qadd Q e d
  obtain ⟨t,ht⟩ := transport s Q e a d
  refine ⟨t,fun x => ?_⟩
  have h : coord e c _ (t.hom.app _ ((Q d).map (action s g) x)) = coord e c d x :=
    (congrArg (c (d+2)) (ConcreteCategory.congr_hom (ht M.Z g) x)).trans
      (acts ha hc hm hl hy hg d ((e d).hom.app M.Z x))
  rw [Functor.map_zsmul]
  rcases M.sign with l|l
  · rw [l,one_smul,one_mul,h]
  · rw [l,neg_smul,one_smul,neg_one_mul]
    change coord e c _ (((t.hom.app _).hom) (-((Q d).map (action s g) x))) = _
    rw [map_neg,map_neg]
    exact congrArg Neg.neg h
end

lemma iso_of_coeff {U V : AddCommGrpCat.{0}} (f : U ⟶ V) (a : U →+ ℤ) (b : V →+ ℤ)
    (d ε : ℤ) (hs : ε = 1 ∨ ε = -1)
    (ha : Function.Injective a ∧ ∀ z, z ∈ Set.range a ↔ Even d ∨ z = 0)
    (hb : Function.Injective b ∧ ∀ z, z ∈ Set.range b ↔ Even (d+2) ∨ z = 0)
    (h : ∀ x, b (f x) = ε * a x) : IsIso f := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y e
    have w := congrArg b e
    rw [h,h] at w
    apply ha.1
    rcases hs with rfl|rfl <;> simpa using w
  · intro y
    have l : ε * b y ∈ Set.range a := by
      rw [ha.2]
      rcases (hb.2 _).mp ⟨y,rfl⟩ with l|l
      · exact .inl (by simpa using l.sub (show Even (2 : ℤ) from ⟨1,rfl⟩))
      exact .inr (by rw [l,mul_zero])
    obtain ⟨x,hx⟩ := l
    refine ⟨x,hb.1 ?_⟩
    rw [h,hx]
    rcases hs with rfl|rfl <;> simp

lemma invertible [Preadditive C] (Q : PiFamily) (e : ∀ d, L ⋙ Q d ≅ P d)
    {c : Coordinates M} (hc : Normalized M c)
    (f : L.obj M.Z ⟶ R.obj (L.obj M.Z))
    (t : ∀ d, R ⋙ Q d ≅ Q (d+2))
    (hf : ∀ d x, coord e c _ ((t d).hom.app _ ((Q d).map f x)) = M.ε * coord e c d x) :
    IsIso f := by
  apply detects Q e
  intro d
  have h (k : ℤ) : Function.Injective (coord e c k) ∧
      ∀ z, z ∈ Set.range (coord e c k) ↔ Even k ∨ z = 0 :=
    pull _ _ _ (hc.1 k)
  have : IsIso ((Q d).map f ≫ (t d).hom.app (L.obj M.Z)) :=
    iso_of_coeff _ (coord e c d) (coord e c (d+2)) d M.ε M.sign (h d) (h _) (hf d)
  exact IsIso.of_isIso_comp_right _ ((t d).hom.app (L.obj M.Z))

lemma power_additive [Preadditive C] (E : C ≌ C) (i : ℕ) :
    (power E.functor i).Additive := by
  have := Telescope.additiveEquiv E
  induction i with
  | zero => exact inferInstanceAs (𝟭 C).Additive
  | succ i ih => exact inferInstanceAs (E.functor ⋙ power E.functor i).Additive

theorem comparisonData : BottDiagonalCoconeSpec.comparisonData := by
  intro p
  obtain ⟨E,⟨u⟩,⟨v⟩⟩ := Triangles.suspensionEquivalence.{0}
  obtain ⟨s⟩ := shifts E u v
  obtain ⟨h,_⟩ := JointGeometry.StableExact.homotopyCofiberExact.{0}
  obtain ⟨a,ha⟩ := suspension_data h
  refine ⟨s,?_⟩
  intro Q e M hm hr
  refine ⟨positive_exists M hm,fun y hy => ⟨ku_exists M y,?_⟩⟩
  intro f hf
  have ad := power_additive s.R
  obtain ⟨g,hg⟩ := z_exists M y
  obtain ⟨c,m,hc,fr,ind,hl⟩ := hr
  choose t ht using signed Q e s hc ind hl hy hg ha
  have hi := invertible Q e hc (M.ε • action s g) t ht
  have l := strict_square hf hg
  refine ⟨signs_of_additive _ ad,g,c,m,asIso (M.ε • action s g),hg,l,hc,fr,ind,hl,rfl,?_⟩
  apply assemble M s Q e c _ _ hm hc _ t ht
  change (M.ε • action s f) ≫ _ = _ ≫ (M.ε • action s g)
  rw [Preadditive.zsmul_comp,Preadditive.comp_zsmul,square s M.j f g l]

section
variable [Preadditive C]

/-- Reversing the generator on a fixed localization reverses its inverse as well. -/
def oppositeAction (b : Z ≅ R.obj Z) : Z ≅ R.obj Z where
  hom := -b.hom
  inv := -b.inv
  hom_inv_id := by simp
  inv_hom_id := by simp

lemma inversePower_opposite (b : Z ≅ R.obj Z) (ad : ∀ i, (power R i).Additive) (i : ℕ) :
    inversePower R (oppositeAction b) i = ((-1 : ℤ)^i) • inversePower R b i := by
  induction i with
  | zero => simp [inversePower]
  | succ i ih =>
    simp only [inversePower,ih]
    change (power R i).map (-b.inv) ≫ _ = _
    erw [Functor.map_neg,Preadditive.neg_comp,Preadditive.comp_zsmul,
      pow_succ,mul_neg_one,neg_smul]

/-- On either realization the same localization at stage zero extends to
the two families, and the sign isomorphism intertwines them at every stage. -/
theorem opposite_family (S : C ≌ C) (a : X ⟶ S.functor.obj X) (j : X ⟶ Z)
    (b : Z ≅ S.functor.obj Z) (h : a ≫ S.functor.map j = j ≫ b.hom) :
    let F := S.functor
    let w := family F a j b
    let v := family F (-a) j (oppositeAction b)
    (w ⟨0⟩ = j ∧ v ⟨0⟩ = j) ∧
    (∀ i, (diagram F (-a)).map (step i) ≫ v (next i) = v i) ∧
    ∃ t : diagram F a ≅ diagram F (-a), ∀ i,
      t.hom.app i = ((-1 : ℤ)^i.down) • 𝟙 ((power F i.down).obj X) ∧
      t.hom.app i ≫ v i = w i := by
  have ad := power_additive S
  obtain ⟨t,ht⟩ := signs_of_additive a ad
  refine ⟨⟨Category.comp_id j,Category.comp_id j⟩,compatible _ _ _ ?_,t,fun i => ⟨ht i,?_⟩⟩
  · change (-a) ≫ _ = _ ≫ (-b.hom)
    rw [Preadditive.neg_comp,h,Preadditive.comp_neg]
  · dsimp only [family]
    erw [ht,inversePower_opposite b ad,Preadditive.zsmul_comp,Category.id_comp,
      Preadditive.comp_zsmul,smul_smul,← mul_pow]
    simp
end

end IndexGeometry.TOP05.BottDiagonalCocone
