import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Connectivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Compactness

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
universe u
namespace IndexGeometry.TOP05.Connectivity
open ConnectivitySpec TriangleSpec
open private shiftedTargetIso suspensionToStableShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
set_option maxHeartbeats 800000

abbrev S := Triangles.sphereSeq.{u}
abbrev D (j : ℤ) := ConnectivitySpec.sphere S.{u} j
abbrev E := JointGeometry.StableModels.stableShiftEquivalence.{u}

lemma vanishShift (i : ℤ) (A : H.{u}) :
    Subsingleton (D i ⟶ A) ↔ Subsingleton (D (i+1) ⟶ E.functor.obj A) :=
  (E.fullyFaithfulFunctor.homEquiv.trans
    ((shiftedTargetIso S i).homCongr (Iso.refl A |> E.functor.mapIso))).subsingleton_congr

lemma vanishSphere (j : ℤ) : ∀ i < j, Subsingleton (D.{u} i ⟶ D j) := by
  have next (i j : ℤ) : Subsingleton (D.{u} i ⟶ D j) ↔
      Subsingleton (D.{u} (i+1) ⟶ D (j+1)) :=
    (vanishShift i (D j)).trans
      ((Iso.refl (D (i+1))).homCongr (shiftedTargetIso S j)).subsingleton_congr
  induction j using Int.induction_on with
  | zero =>
    intro i hi
    obtain ⟨x,hx⟩ := Triangles.repAll.{u} i
    have h : Subsingleton (stablePi S.{u}.obj i) := JointGeometry.StableExact.sphereNegative i hi
    exact (Equiv.ofBijective _ (hx (L.obj S)) |>.trans
      ((Triangles.πfac i).app S).addCommGroupIsoToAddEquiv.toEquiv).subsingleton_congr.mpr h
  | succ n ih =>
    intro i hi
    have h := (next (i-1) n).mp (ih _ (by omega))
    rwa [sub_add_cancel] at h
  | pred n ih =>
    intro i hi
    apply (next i _).mpr
    rw [sub_add_cancel]
    exact ih _ (by omega)

lemma wedge (j : ℤ) (J : Type u) :
    ∃ (B : H.{u}) (a : J → (D j ⟶ B)), Nonempty (IsColimit (Cofan.mk B a)) := by
  obtain ⟨C,_,_,_,a,_,h⟩ := Compactness.derivedWedge
    (fun _ : J => convenientShift j S)
  exact ⟨_,a,h⟩

lemma transport {B C : H.{u}} {j : ℤ} (h : ConnectivitySpec.bouquet S j B) (e : B ≅ C) :
    ConnectivitySpec.bouquet S j C := by
  obtain ⟨J,a,⟨ha⟩⟩ := h
  refine ⟨J,fun k => a k ≫ e.hom,⟨IsColimit.ofIsoColimit ha ?_⟩⟩
  exact Cofan.ext e (fun _ => rfl)

lemma vanishWedge {B : H.{u}} {j : ℤ} (h : ConnectivitySpec.bouquet S j B) (i : ℤ) (hi : i < j) :
    Subsingleton (D i ⟶ B) := by
  classical
  obtain ⟨J,a,⟨ha⟩⟩ := h
  let P := Triangles.P.{u} i
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} i
  have : Subsingleton (D.{u} i ⟶ D j) := vanishSphere j i hi
  have : Subsingleton (P.obj (D j)) := (hx (D j)).2.subsingleton
  have : Subsingleton (P.obj B) := (Compactness.piCoproduct ha i).2.subsingleton
  exact (hx B).1.subsingleton

lemma vanishSusp {U : ConvenientSpectrum.{u}} {j : ℤ} (h : ConnectivitySpec.bouquet S j (L.obj U))
    (i : ℤ) (hi : i ≤ j) : Subsingleton (D i ⟶ L.obj (convenientSuspension U)) := by
  have t := (vanishShift (i-1) _).mp (vanishWedge h (i-1) (by omega))
  rw [sub_add_cancel] at t
  exact ((Iso.refl (D i)).homCongr (suspensionToStableShift.app U)).subsingleton_congr.mpr t

def Good {A X : H.{u}} (q : A ⟶ X) (j : ℤ) : Prop :=
  Function.Surjective (fun f : D j ⟶ A => f ≫ q) ∧
  ∀ i < j, Function.Bijective (fun f : D i ⟶ A => f ≫ q)

lemma generators (X : H.{u}) (j : ℤ) :
    ∃ (A : H.{u}) (q : A ⟶ X), ConnectivitySpec.bouquet S j A ∧
      Function.Surjective (fun f : D j ⟶ A => f ≫ q) := by
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} j
  let e := Equiv.ofBijective _ (hx X)
  obtain ⟨A,a,⟨ha⟩⟩ := wedge j ((Triangles.P j).obj X)
  refine ⟨A,Cofan.IsColimit.desc ha e.symm,⟨_,a,⟨ha⟩⟩,fun f => ⟨a (e f),?_⟩⟩
  exact (Cofan.IsColimit.fac ha e.symm (e f)).trans (e.symm_apply_apply f)

section
variable [p : Preadditive H.{u}]

lemma relations {A X : H.{u}} (q : A ⟶ X) (j : ℤ) :
    ∃ (B : H.{u}) (r : B ⟶ A), ConnectivitySpec.bouquet S j B ∧ r ≫ q = 0 ∧
      ∀ g : D j ⟶ A, g ≫ q = 0 → ∃ h : D j ⟶ B, h ≫ r = g := by
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} j
  let e := Equiv.ofBijective _ (hx A)
  let J := {z : (Triangles.P j).obj A // e.symm z ≫ q = 0}
  obtain ⟨B,a,⟨ha⟩⟩ := wedge j J
  let b : J → (D j ⟶ A) := fun z => e.symm z.val
  refine ⟨B,Cofan.IsColimit.desc ha b,⟨_,a,⟨ha⟩⟩,?_,?_⟩
  · apply Cofan.IsColimit.hom_ext ha
    intro k
    rw [← Category.assoc,Cofan.IsColimit.fac,comp_zero]
    exact k.property
  · intro g hg
    let k : J := ⟨e g, by rw [e.symm_apply_apply,hg]⟩
    exact ⟨a k,(Cofan.IsColimit.fac ha b k).trans (e.symm_apply_apply g)⟩

/-- Exactness extends the stage map over the cone on all degree-j relations. -/
lemma kill {A X : H.{u}} {q : A ⟶ X} {j : ℤ} (h : Good q j) :
    ∃ (U V : ConvenientSpectrum.{u}) (f : U ⟶ V) (t : A ≅ L.obj V)
      (w : L.obj (convenientMappingCofiber f) ⟶ X),
      ConnectivitySpec.bouquet S j (L.obj U) ∧ t.hom ≫ L.map (convenientCofiberInclusion f) ≫ w = q ∧
      ∀ i ≤ j, Function.Bijective (fun g : D i ⟶ _ => g ≫ w) := by
  obtain ⟨B,r,hr,zero,all⟩ := relations q j
  obtain ⟨U,V,f,s,t,eq⟩ := Triangles.strictRepresentative r
  have hu := transport hr s.symm
  let a := L.map (convenientCofiberInclusion f)
  have z : L.map f ≫ t.inv ≫ q = 0 := by simp [eq,zero]
  obtain ⟨w,hw⟩ := ((Triangles.exactness p f).1 X).1 _ |>.mp z
  change a ≫ w = t.inv ≫ q at hw
  have comm : t.hom ≫ a ≫ w = q := by rw [hw,Iso.hom_inv_id_assoc]
  refine ⟨U,V,f,t,w,hu,comm,fun i hi => ?_⟩
  have lift (g : D i ⟶ L.obj (convenientMappingCofiber f)) :
      ∃ y : D i ⟶ A, y ≫ t.hom ≫ a = g := by
    have := vanishSusp hu i hi
    obtain ⟨b,hb⟩ := ((Triangles.exactness p f).2.1 (D i)).2 g |>.mp (Subsingleton.elim _ _)
    exact ⟨b ≫ t.inv,by rw [Category.assoc,Iso.inv_hom_id_assoc]; exact hb⟩
  constructor
  · intro g k eg
    obtain ⟨y,eyg⟩ := lift (g-k)
    have hy : y ≫ q = 0 := by
      rw [← comm,← Category.assoc,← Category.assoc,Category.assoc y t.hom a,eyg]
      simp only [Preadditive.sub_comp,sub_eq_zero.mpr eg]
    apply sub_eq_zero.mp
    rw [← eyg]
    rcases hi.eq_or_lt with rfl|lt
    · obtain ⟨b,rfl⟩ := all y hy
      have hz : L.map f ≫ a = 0 :=
        by simpa only [Category.comp_id] using ((Triangles.exactness p f).1 _).1.apply_apply_eq_zero (𝟙 _)
      have e : r ≫ t.hom = s.inv ≫ L.map f := by simp [eq]
      rw [Category.assoc,← Category.assoc r,e,Category.assoc,hz,comp_zero,comp_zero]
    · have ey : y = 0 := (h.2 i lt).1 (hy.trans zero_comp.symm)
      rw [ey,zero_comp]
  · intro g
    have sur : Function.Surjective (fun y : D i ⟶ A => y ≫ q) := by
      rcases hi.eq_or_lt with rfl|lt
      · exact h.1
      · exact (h.2 i lt).2
    obtain ⟨y,rfl⟩ := sur g
    exact ⟨y ≫ t.hom ≫ a,by simp only [Category.assoc,comm]⟩

include p in
lemma advance {A X : H.{u}} {q : A ⟶ X} {j : ℤ} (h : Good q j) :
    ∃ (B : H.{u}) (v : B ⟶ X) (i : A ⟶ B), step S j i ∧ i ≫ v = q ∧ Good v (j+1) := by
  let : HasFiniteBiproducts H.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  let : HasBinaryBiproducts H.{u} := hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨U,V,f,t,w,hu,hw,hb⟩ := kill (p := p) h
  obtain ⟨G,r,hg,hr⟩ := generators X (j+1)
  let C := L.obj (convenientMappingCofiber f)
  let a := L.map (convenientCofiberInclusion f)
  refine ⟨C ⊞ G,biprod.desc w r,t.hom ≫ a ≫ biprod.inl,
    ⟨U,V,f,t,G,biprod.inl,biprod.inr,hu,hg,⟨BinaryBiproduct.isColimit C G⟩,rfl⟩,
    ?_,?_,?_⟩
  · simp only [Category.assoc,biprod.inl_desc]
    exact hw
  · intro g
    obtain ⟨y,rfl⟩ := hr g
    exact ⟨y ≫ biprod.inr,by simp⟩
  · intro k hk
    have := vanishWedge hg k hk
    have fac (g : D k ⟶ C ⊞ G) : g = (g ≫ biprod.fst) ≫ biprod.inl := by
      apply biprod.hom_ext
      · simp
      · exact Subsingleton.elim _ _
    constructor
    · intro g l he
      rw [fac g,fac l] at he ⊢
      simp only [Category.assoc,biprod.inl_desc] at he
      exact congrArg (· ≫ biprod.inl) ((hb k (by omega)).1 (by simpa only [Category.assoc] using he))
    · intro g
      obtain ⟨y,rfl⟩ := (hb k (by omega)).2 g
      exact ⟨y ≫ biprod.inl,by simp⟩
end

structure Stage (X : H.{u}) (j : ℤ) where
  A : H.{u}
  q : A ⟶ X
  good : Good q j

theorem cellular : ConnectivitySpec.cellular.{u} := by
  intro T X ht c hc
  have eq : T = S := by cases T; congr
  subst T
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  obtain ⟨A,q,b,s⟩ := generators (L.obj X) c
  have initial : Good q c := by
    refine ⟨s,fun i hi => ?_⟩
    have := vanishWedge b i hi
    obtain ⟨x,hx⟩ := Triangles.repAll.{u} i
    have : Subsingleton (D i ⟶ L.obj X) :=
      ((Equiv.ofBijective _ (hx (L.obj X))).trans
        ((Triangles.πfac i).app X).addCommGroupIsoToAddEquiv.toEquiv).subsingleton_congr.mpr (hc i hi)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  let F (n : ℕ) := Stage (L.obj X) (c+n)
  have next (n : ℕ) (a : F n) :
      ∃ d : F (n+1), ∃ i : a.A ⟶ d.A, step S (c+n) i ∧ i ≫ d.q = a.q := by
    obtain ⟨B,v,i,hi,hv,g⟩ := advance (p := p) a.good
    exact ⟨⟨B,v,by simpa only [Nat.cast_add,Nat.cast_one,← add_assoc] using g⟩,i,hi,hv⟩
  let start : F 0 := ⟨A,q,by simpa using initial⟩
  let d : ∀ n, F n := Nat.rec (motive := F) start (fun n a => (next n a).choose)
  choose i hi hq using fun n => (next n (d n)).choose_spec
  exact ⟨fun n => (d n).A,i,fun n => (d n).q,b,fun n =>
    ⟨hi n,hq n,(d n).good⟩⟩

end IndexGeometry.TOP05.Connectivity

namespace IndexGeometry.TOP05.Connectivity
open ConnectivitySpec TriangleSpec
open private shiftedTargetIso suspensionToStableShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
set_option maxHeartbeats 1000000

def Tests {X Y : H.{u}} (f : X ⟶ Y) : Prop :=
  ∀ j, Function.Bijective (fun a : D j ⟶ X => a ≫ f)

lemma detect {X Y : H.{u}} (f : X ⟶ Y) (h : Tests f) : IsIso f := by
  obtain ⟨U,V,g,s,t,w⟩ := Triangles.strictRepresentative f
  have hg : convenientStableEquivalence g := by
    intro j
    obtain ⟨x,hx⟩ := Triangles.repAll.{u} j
    let P := Triangles.P.{u} j
    let e (A : ConvenientSpectrum.{u}) := (Equiv.ofBijective _ (hx (L.obj A))).trans
      ((Triangles.πfac j).app A).addCommGroupIsoToAddEquiv.toEquiv
    have hb : Function.Bijective (fun a : D j ⟶ L.obj U => a ≫ L.map g) := by
      rw [w]
      simpa only [Function.comp_def,Iso.homCongr_apply,Iso.refl_inv,Category.id_comp,
        Category.assoc] using ((Iso.refl (D j)).homCongr t).bijective.comp
          ((h j).comp ((Iso.refl (D j)).homCongr s).bijective)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    apply ((e U).bijective.of_comp_iff _).mp
    convert! (e V).bijective.comp hb using 1
    funext a
    change (Sequential.stableGroupFunctor j).map g
      ((Triangles.πfac j).hom.app U (P.map a x)) =
      (Triangles.πfac j).hom.app V (P.map (a ≫ L.map g) x)
    rw [P.map_comp,ConcreteCategory.comp_apply]
    exact (ConcreteCategory.congr_hom ((Triangles.πfac j).hom.naturality g) _).symm
  have : IsIso (L.map g) := convenientStableEquivalence.Q_inverts _ hg
  have e : f = s.inv ≫ L.map g ≫ t.inv := by simp [w]
  rw [e]
  infer_instance

section
variable [p : Preadditive H.{u}]

lemma monoSusp {U V : ConvenientSpectrum.{u}} (g : U ⟶ V)
    (h : ∀ j (a : D j ⟶ L.obj U), a ≫ L.map g = 0 → a = 0)
    (j : ℤ) (a : D j ⟶ L.obj (convenientSuspension U))
    (ha : a ≫ L.map (convenientSuspendedMap g) = 0) : a = 0 := by
  let s := (shiftedTargetIso S (j-1)) ≪≫ eqToIso (show
    D (j-1+1) = D j by rw [sub_add_cancel])
  let t := suspensionToStableShift.{u}
  obtain ⟨b,hb⟩ := E.fullyFaithfulFunctor.homEquiv.surjective
    (s.hom ≫ a ≫ t.hom.app U)
  change E.functor.map b = _ at hb
  have e : t.hom.app U ≫ E.functor.map (L.map g) =
      L.map (convenientSuspendedMap g) ≫ t.hom.app V := (t.hom.naturality g).symm
  have h0 : b ≫ L.map g = 0 := by
    apply E.functor.map_injective
    rw [Functor.map_comp,hb]
    erw [Category.assoc s.hom,Category.assoc a,e,← Category.assoc a,ha]
    simp
    exact zero_comp
  rw [h _ b h0,Functor.map_zero] at hb
  exact (cancel_epi s.hom).mp ((cancel_mono (t.hom.app U)).mp (by erw [Category.assoc,← hb,comp_zero,zero_comp]))

variable {A : ℕ → H.{u}} (i : ∀ n, A n ⟶ A (n+1))
  {B : H.{u}} (b : ∀ n, A n ⟶ B) (hb : IsColimit (Cofan.mk B b))
omit p in
include hb in
lemma bounded (j : ℤ) (a : D j ⟶ B) :
    ∃ N : ℕ, ∀ {Z : H.{u}} (g h : B ⟶ Z), (∀ n ≤ N, b n ≫ g = b n ≫ h) →
      a ≫ g = a ≫ h := by
  let c := Cofan.mk (f := fun n : ULift.{u} ℕ => A n.down) B (fun n => b n.down)
  have hc : IsColimit c := by
    refine Cofan.IsColimit.mk _ (fun t => Cofan.IsColimit.desc hb (fun n => t.inj ⟨n⟩)) ?_ ?_
    · intro t k
      exact Cofan.IsColimit.fac hb _ k.down
    · intro t m hm
      apply Cofan.IsColimit.hom_ext hb
      intro n
      exact (hm ⟨n⟩).trans (Cofan.IsColimit.fac hb (fun n => t.inj ⟨n⟩) n).symm
  obtain ⟨s,hs⟩ := Compactness.sphereCompact (A := D j)
    ⟨S,j,rfl,⟨Iso.refl _⟩⟩ c hc a
  exact ⟨s.sup ULift.down,fun g h w => hs g h (fun n hn => w n.down (Finset.le_sup (f := ULift.down) hn))⟩

include hb i in
lemma telescopeMono (d : B ⟶ B) (hd : ∀ n, b n ≫ d = b n - i n ≫ b (n+1))
    (j : ℤ) (a : D j ⟶ B) (ha : a ≫ d = 0) : a = 0 := by
  obtain ⟨N,hN⟩ := bounded b hb j a
  let r : ℕ → ∀ n, A n ⟶ B := Nat.rec (motive := fun _ => ∀ n, A n ⟶ B) (fun _ => 0) (fun _ r n => b n + i n ≫ r (n+1))
  let l := fun n => r (N+1-n) n
  let v := Cofan.IsColimit.desc hb l
  have hv (n) : b n ≫ v = l n := Cofan.IsColimit.fac hb l n
  have h := hN (𝟙 B) (d ≫ v) (by
    intro n hn
    have e : l n = b n + i n ≫ l (n+1) := by
      unfold l
      rw [show N+1-n = N+1-(n+1)+1 by omega]
    rw [Category.comp_id,← Category.assoc,hd,Preadditive.sub_comp,Category.assoc,hv,hv,e,
      add_sub_cancel_right])
  simpa only [Category.comp_id,← Category.assoc,ha,zero_comp] using h

include hb i in
lemma stageFactor {Z : H.{u}} (v : B ⟶ Z)
    (hv : ∀ n, b n ≫ v = i n ≫ b (n+1) ≫ v)
    (j : ℤ) (a : D j ⟶ B) (m : ℕ) :
    ∃ N ≥ m, ∃ g : D j ⟶ A N, a ≫ v = g ≫ b N ≫ v := by
  obtain ⟨k,hk⟩ := bounded b hb j a
  let N := k+m
  have lifts (n : ℕ) (hn : n ≤ N) : ∃ l : A n ⟶ A N, b n ≫ v = l ≫ b N ≫ v := by
    induction hn using Nat.decreasingInduction with
    | self => exact ⟨𝟙 _,by simp⟩
    | of_succ n h ih =>
      obtain ⟨l,hl⟩ := ih
      exact ⟨i n ≫ l,by rw [hv n,hl,Category.assoc]⟩
  classical
  let r := fun n => if h : n ≤ N then (lifts n h).choose else 0
  let w := Cofan.IsColimit.desc hb r
  refine ⟨N,by omega,a ≫ w,?_⟩
  rw [Category.assoc]
  apply hk
  intro n hn
  have hw : b n ≫ w = r n := Cofan.IsColimit.fac hb r n
  rw [← Category.assoc,hw]
  simpa only [r,dite_eq_left (show n ≤ N by omega)] using (lifts n (by omega)).choose_spec

include hb i p in
/-- The cofiber of 1 minus the transition on the wedge realizes the given cocone.
Compact support makes the difference injective on stems and reduces each class to a late stage. -/
theorem telescope {X : H.{u}} (q : ∀ n, A n ⟶ X) (comm : ∀ n, i n ≫ q (n+1) = q n)
    (eventual : ∀ j, ∃ m : ℕ, ∀ n ≥ m,
      Function.Bijective (fun a : D j ⟶ A n => a ≫ q n)) :
    ∃ (U V : ConvenientSpectrum.{u}) (g : U ⟶ V) (s : L.obj U ≅ B)
      (t : B ≅ L.obj V) (e : L.obj (convenientMappingCofiber g) ≅ X),
      L.map g = s.hom ≫ Cofan.IsColimit.desc hb (fun n => b n - i n ≫ b (n+1)) ≫ t.hom ∧
      ∀ n, b n ≫ t.hom ≫ L.map (convenientCofiberInclusion g) ≫ e.hom = q n := by
  let d := Cofan.IsColimit.desc hb fun n => b n - i n ≫ b (n+1)
  have hd (n) : b n ≫ d = b n - i n ≫ b (n+1) := Cofan.IsColimit.fac hb _ n
  let r := Cofan.IsColimit.desc hb q
  have hr (n) : b n ≫ r = q n := Cofan.IsColimit.fac hb q n
  have dz : d ≫ r = 0 := by
    apply Cofan.IsColimit.hom_ext hb
    intro n
    change b n ≫ d ≫ r = _
    rw [← Category.assoc,hd,Preadditive.sub_comp,hr,Category.assoc,hr,comm,sub_self,comp_zero]
  obtain ⟨U,V,g,s,t,w⟩ := Triangles.strictRepresentative d
  let k := L.map (convenientCofiberInclusion g)
  let v := t.hom ≫ k
  have z : L.map g ≫ t.inv ≫ r = 0 := by simp [w,dz]
  obtain ⟨l,hl⟩ := ((Triangles.exactness p g).1 X).1 _ |>.mp z
  change k ≫ l = t.inv ≫ r at hl
  have vl : v ≫ l = r := by simp [v,hl]
  have dv : d ≫ v = 0 := by
    apply (cancel_epi s.hom).mp
    have hz : L.map g ≫ k = 0 := by
      simpa only [Category.comp_id] using ((Triangles.exactness p g).1 _).1.apply_apply_eq_zero (𝟙 _)
    rw [w,Category.assoc,Category.assoc] at hz
    exact hz.trans comp_zero.symm
  have hv (n) : b n ≫ v = i n ≫ b (n+1) ≫ v := by
    have e := congrArg (b n ≫ ·) dv
    rw [← Category.assoc,hd,Preadditive.sub_comp,Category.assoc,comp_zero] at e
    exact sub_eq_zero.mp e
  have hmono (j) (a : D j ⟶ L.obj U) (ha : a ≫ L.map g = 0) : a = 0 := by
    apply (cancel_mono s.hom).mp
    rw [zero_comp]
    apply telescopeMono i b hb d hd
    apply (cancel_mono t.hom).mp
    simp only [Category.assoc,← w,ha,zero_comp]
  suffices IsIso l by
    refine ⟨U,V,g,s,t,asIso l,w,fun n => ?_⟩
    change b n ≫ t.hom ≫ k ≫ l = q n
    rw [← Category.assoc t.hom,vl,hr]
  apply detect
  intro j
  obtain ⟨m,hm⟩ := eventual j
  constructor
  · intro y y' eq
    apply sub_eq_zero.mp
    let a := y-y'
    have h0 : a ≫ l = 0 := by rw [show a = y-y' from rfl,Preadditive.sub_comp,sub_eq_zero.mpr eq]
    have bd := ((Triangles.exactness p g).2.2 _).2.apply_apply_eq_zero a
    obtain ⟨u,hu⟩ := ((Triangles.exactness p g).2.1 _).2 a |>.mp (monoSusp g hmono j _ bd)
    have ua : (u ≫ t.inv) ≫ v = a := by simp only [v,Category.assoc,Iso.inv_hom_id_assoc]; exact hu
    obtain ⟨N,hN,x,hx⟩ := stageFactor i b hb v hv j (u ≫ t.inv) m
    rw [ua] at hx
    rw [hx,Category.assoc,Category.assoc,vl,hr] at h0
    have ex : x = 0 := (hm N hN).1 (h0.trans zero_comp.symm)
    exact hx.trans (by rw [ex,zero_comp])
  · intro y
    obtain ⟨x,rfl⟩ := (hm m le_rfl).2 y
    exact ⟨x ≫ b m ≫ v,by simp only [Category.assoc,vl,hr]⟩
end
end IndexGeometry.TOP05.Connectivity

namespace IndexGeometry.TOP05.Connectivity
open ConnectivitySpec TriangleSpec
set_option maxHeartbeats 1000000

open private suspensionToStableShift from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
def Bound (X : H.{u}) (c : ℤ) := ∀ i < c, Subsingleton (D i ⟶ X)

lemma bound_iff (X : ConvenientSpectrum.{u}) (c : ℤ) : Bound (L.obj X) c ↔ lower X c := by
  unfold Bound lower
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} i
  exact ((Equiv.ofBijective _ (hx (L.obj X))).trans
    ((Triangles.πfac i).app X).addCommGroupIsoToAddEquiv.toEquiv).subsingleton_congr

lemma Bound.iso {X Y : H.{u}} {c : ℤ} (h : Bound X c) (e : X ≅ Y) : Bound Y c :=
  fun i hi => ((Iso.refl (D i)).homCongr e).subsingleton_congr.mp (h i hi)

lemma boundShift (X : H.{u}) (c : ℤ) : Bound X c ↔ Bound (E.functor.obj X) (c+1) := by
  constructor
  · intro h i hi
    have t := (vanishShift (i-1) _).mp (h _ (by omega))
    rwa [sub_add_cancel] at t
  · exact fun h i hi => (vanishShift i _).mpr (h _ (by omega))

lemma boundCone {U V : ConvenientSpectrum.{u}} (f : U ⟶ V) {c : ℤ}
    (hu : Bound (L.obj U) c) (hv : Bound (L.obj V) c) :
    Bound (L.obj (convenientMappingCofiber f)) c := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  have h := ((boundShift _ _).mp hu).iso (suspensionToStableShift.app U).symm
  intro i hi
  have : Subsingleton (D i ⟶ L.obj (convenientSuspension U)) := h i (by omega)
  have := hv i hi
  have z (a : D i ⟶ L.obj (convenientMappingCofiber f)) : a = 0 := by
    obtain ⟨b,hb⟩ := ((Triangles.exactness p f).2.1 _).2 a |>.mp (Subsingleton.elim _ _)
    rw [← hb,Subsingleton.elim b 0]; exact zero_comp
  exact ⟨fun a b => (z a).trans (z b).symm⟩

lemma boundWedge {J : Type u} {A : J → H.{u}} {B : H.{u}} (b : ∀ j, A j ⟶ B)
    (hb : IsColimit (Cofan.mk B b)) {c : ℤ} (h : ∀ j, Bound (A j) c) : Bound B c := by
  classical
  intro i hi
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} i
  have : ∀ j, Subsingleton ((Triangles.P i).obj (A j)) := fun j =>
    (Equiv.ofBijective _ (hx (A j))).subsingleton_congr.mp (h j i hi)
  have : Subsingleton ((Triangles.P i).obj B) := (Compactness.piCoproduct hb i).2.subsingleton
  exact (hx B).1.subsingleton

lemma boundPair {A B C : H.{u}} (a : A ⟶ C) (b : B ⟶ C)
    (h : IsColimit (BinaryCofan.mk a b)) {c : ℤ} (ha : Bound A c) (hb : Bound B c) :
    Bound C c := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  let l := BinaryCofan.IsColimit.desc h (𝟙 A) 0
  let r := BinaryCofan.IsColimit.desc h 0 (𝟙 B)
  have e : l ≫ a + r ≫ b = 𝟙 C := by
    apply BinaryCofan.IsColimit.hom_ext h <;>
      simp only [l,r,Preadditive.comp_add,← Category.assoc,BinaryCofan.IsColimit.inl_desc,
        BinaryCofan.IsColimit.inr_desc,Category.id_comp,zero_comp,add_zero,zero_add] <;> exact (Category.comp_id _).symm
  intro i hi
  have z (f : D i ⟶ C) : f = 0 := by
    have h1 : f ≫ l = 0 := (ha i hi).elim _ _
    have h2 : f ≫ r = 0 := (hb i hi).elim _ _
    rw [← Category.comp_id f,← e,Preadditive.comp_add,← Category.assoc,← Category.assoc,h1,h2,
      zero_comp,zero_comp,add_zero]
  exact ⟨fun a b => (z a).trans (z b).symm⟩

def ConePreserving (F : H.{u} ⥤ H.{u}) : Prop :=
  ∀ {U V : ConvenientSpectrum.{u}} (f : U ⟶ V),
    ∃ (M N : ConvenientSpectrum.{u}) (g : M ⟶ N),
      Nonempty (F.obj (L.obj U) ≅ L.obj M) ∧ Nonempty (F.obj (L.obj V) ≅ L.obj N) ∧
      Nonempty (F.obj (L.obj (convenientMappingCofiber f)) ≅ L.obj (convenientMappingCofiber g))

/-- For a left adjoint preserving cofiber objects, it suffices to test a lower bound on cells. -/
theorem cellularInduction (F : H.{u} ⥤ H.{u}) [F.IsLeftAdjoint] (hf : ConePreserving F)
    (X : ConvenientSpectrum.{u}) (c d : ℤ) (hx : lower X c)
    (hs : ∀ j ≥ c, Bound (F.obj (D j)) d) : Bound (F.obj (L.obj X)) d := by
  have cone {U V : ConvenientSpectrum.{u}} (f : U ⟶ V)
      (a : Bound (F.obj (L.obj U)) d) (b : Bound (F.obj (L.obj V)) d) :
      Bound (F.obj (L.obj (convenientMappingCofiber f))) d := by
    obtain ⟨_,_,g,⟨u⟩,⟨v⟩,⟨e⟩⟩ := hf f
    exact (boundCone g (a.iso u) (b.iso v)).iso e.symm
  have wedge' {J : Type u} {A : J → H.{u}} {B : H.{u}} (b : ∀ j, A j ⟶ B)
      (hb : IsColimit (Cofan.mk B b)) (h : ∀ j, Bound (F.obj (A j)) d) :
      Bound (F.obj B) d :=
    boundWedge (fun j => F.map (b j))
      ((isColimitMapCoconeCofanMkEquiv F A b) (isColimitOfPreserves F hb)) h
  have spheres {B : H.{u}} {j : ℤ} (h : ConnectivitySpec.bouquet S j B) (hj : c ≤ j) :
      Bound (F.obj B) d := by
    obtain ⟨J,a,⟨ha⟩⟩ := h
    exact wedge' a ha (fun _ => hs j hj)
  obtain ⟨A,i,q,b,h⟩ := cellular S X rfl c hx
  have stages (n : ℕ) : Bound (F.obj (A n)) d := by
    induction n with
    | zero => exact spheres b le_rfl
    | succ n ih =>
      obtain ⟨U,V,f,t,G,l,r,hu,hg,⟨hw⟩,_⟩ := (h n).1
      exact boundPair (F.map l) (F.map r)
        ((isColimitMapCoconeBinaryCofanEquiv F l r) (isColimitOfPreserves F hw))
        (cone f (spheres hu (by omega)) (ih.iso (F.mapIso t))) (spheres hg (by omega))
  choose Y hy using fun n : ULift.{u} ℕ =>
    (Localization.Construction.objEquiv convenientStableEquivalence).surjective (A n.down)
  obtain ⟨C,_,_,_,a,_,⟨ha⟩⟩ := Compactness.derivedWedge Y
  let B := L.obj (convenientWedge C)
  let e (n) : L.obj (Y n) ≅ A n.down := eqToIso (hy n)
  let l (n) := (e n).inv ≫ a n
  have hl : IsColimit (Cofan.mk B l) := by
    refine Cofan.IsColimit.mk _ (fun t => Cofan.IsColimit.desc ha (fun n => (e n).hom ≫ t.inj n)) ?_ ?_
    · intro t n
      change ((e n).inv ≫ a n) ≫ _ = _
      rw [Category.assoc,show a n ≫ Cofan.IsColimit.desc ha (fun n => (e n).hom ≫ t.inj n) = _ from Cofan.IsColimit.fac ha (fun n => (e n).hom ≫ t.inj n) n,Iso.inv_hom_id_assoc]
    · intro t m hm
      apply Cofan.IsColimit.hom_ext ha
      intro n
      rw [Cofan.IsColimit.fac,← hm n]
      change a n ≫ m = (e n).hom ≫ ((e n).inv ≫ a n) ≫ m
      simp
  have hB := wedge' l hl (fun n => stages n.down)
  have hw : IsColimit (Cofan.mk B (fun n : ℕ => l ⟨n⟩)) := by
    refine Cofan.IsColimit.mk _ (fun t => Cofan.IsColimit.desc hl (fun n => t.inj n.down)) ?_ ?_
    · intro t n
      exact Cofan.IsColimit.fac hl _ ⟨n⟩
    · intro t m hm
      apply Cofan.IsColimit.hom_ext hl
      intro n
      exact (hm n.down).trans (Cofan.IsColimit.fac hl (fun k => t.inj k.down) n).symm
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  obtain ⟨_,_,g,s,t,v,_⟩ := telescope (p := p) i _ hw q (fun n => (h n).2.1)
    (fun j => ⟨(j-c).toNat+1,fun n hn => (h n).2.2.2 j (by omega)⟩)
  exact (cone g (hB.iso (F.mapIso s.symm)) (hB.iso (F.mapIso t))).iso (F.mapIso v)
end IndexGeometry.TOP05.Connectivity
namespace IndexGeometry.TOP05.Connectivity
open ConnectivitySpec TriangleSpec OrthogonalSpec ConvolutionSpec LevelSpec StableModelSpec
open OrthogonalComparison LevelModel Enriched HomotopicalAlgebra MonoidalCategory
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev R (X : Sp.{u}) := L.obj (restriction.obj X)
abbrev C {U V : ConvenientSpectrum.{u}} (f : U ⟶ V) := L.obj (convenientMappingCofiber f)

lemma coneCompare {A B X Y : ConvenientSpectrum.{u}} {f : A ⟶ B} {g : X ⟶ Y}
    (a : A ⟶ X) (b : B ⟶ Y) (w : f ≫ b = a ≫ g)
    (ha : convenientStableEquivalence a) (hb : convenientStableEquivalence b) :
    Nonempty (C f ≅ C g) := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  obtain ⟨c,h,_⟩ := Triangles.coneMapExists a b w
  have : IsIso (L.map c) := convenientStableEquivalence.Q_inverts _ (h ha hb)
  exact ⟨asIso (L.map c)⟩

lemma orthCone {A B X Y : Sp.{u}} {i : A ⟶ B} {j : X ⟶ Y}
    {f : A ⟶ X} {g : B ⟶ Y} (sq : IsPushout i f g j) (hi : cof orth i) :
    Nonempty (C (restriction.map i) ≅ C (restriction.map j)) := by
  have := orthLimits.{u}
  let u := StableModel.orthSquare sq.w
  obtain ⟨a,ha,h₀,hh⟩ := StableModel.liftTrack (U := restriction) orthConcrete orthPowers orthFree
    StableModel.orthGenerators.some hi u.s
  have hw := StableModel.coneWeak orthConcrete orthPowers sq u a ha h₀ hh
  have w : (restriction.map i).hom ≫ (restriction.map g).hom =
      (restriction.map f).hom ≫ (restriction.map j).hom :=
    congrArg (fun r => r.hom) (show restriction.map i ≫ restriction.map g =
      restriction.map f ≫ restriction.map j by rw [← Functor.map_comp,← Functor.map_comp,sq.w])
  let k : Triangles.raw (restriction.map i) ⟶ Triangles.raw (restriction.map j) :=
    ⟨JointGeometry.StableExcision.Specs.cofiberMap _ _ w⟩
  have hk : convenientStableEquivalence k :=
    JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence _ hw
  have : IsIso (L.map k) := convenientStableEquivalence.Q_inverts _ hk
  exact ⟨(L.mapIso (Triangles.reflCone _)).symm ≪≫ asIso (L.map k) ≪≫
    L.mapIso (Triangles.reflCone _)⟩

lemma zeroR {Z : Sp.{u}} (h : IsInitial Z) : IsZero (R Z) := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  apply IsZero.of_epi_eq_zero (𝟙 (R Z))
  obtain ⟨z,hz⟩ := orthConcrete.zero Z Z
  have e : restriction.map z = JointGeometry.StableExact.Biproducts.constantConvenientMap
      (restriction.obj Z) (restriction.obj Z) := seqConcrete.ext (fun n x => hz n x)
  change 𝟙 (L.obj (restriction.obj Z)) = 0
  rw [← L.map_id,← restriction.map_id, h.hom_ext (𝟙 Z) z,e]
  exact JointGeometry.StableExact.Biproducts.localizationMap_constant _ _

open private suspensionToStableShift shiftedTargetIso from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

lemma coneZeroSource {U V : ConvenientSpectrum.{u}} (f : U ⟶ V) (h : IsZero (L.obj U)) :
    Nonempty (L.obj V ≅ C f) := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  let k := L.map (convenientCofiberInclusion f)
  have hs : IsZero (L.obj (convenientSuspension U)) :=
    (E.functor.map_isZero h).of_iso (suspensionToStableShift.app U)
  have : IsIso k := by
    apply isIso_of_yoneda_map_bijective
    intro T
    constructor
    · intro x y e
      obtain ⟨a,ha⟩ := ((Triangles.exactness p f).1 T).2 (x-y) |>.mp
        (by simp only [Preadditive.sub_comp]; exact sub_eq_zero.mpr e)
      apply sub_eq_zero.mp
      exact ha.symm.trans (by rw [h.eq_of_tgt a 0]; exact zero_comp)
    · intro x
      exact ((Triangles.exactness p f).2.1 T).2 x |>.mp (hs.eq_of_tgt _ _)
  exact ⟨asIso k⟩

lemma coneZeroTarget {U V : ConvenientSpectrum.{u}} (f : U ⟶ V) (h : IsZero (L.obj V)) :
    Nonempty (C f ≅ E.functor.obj (L.obj U)) := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  let k := L.map (convenientBoundary f)
  have hs : IsZero (L.obj (convenientSuspension V)) :=
    (E.functor.map_isZero h).of_iso (suspensionToStableShift.app V)
  have : IsIso k := by
    apply isIso_of_yoneda_map_bijective
    intro T
    constructor
    · intro x y e
      obtain ⟨a,ha⟩ := ((Triangles.exactness p f).2.1 T).2 (x-y) |>.mp
        (by simp only [Preadditive.sub_comp]; exact sub_eq_zero.mpr e)
      apply sub_eq_zero.mp
      exact ha.symm.trans (by rw [h.eq_of_tgt a 0]; exact zero_comp)
    · intro x
      exact ((Triangles.exactness p f).2.2 T).2 x |>.mp (hs.eq_of_tgt _ _)
  exact ⟨asIso k ≪≫ suspensionToStableShift.app U⟩

/-- Resolve a sequential map and prolong the cofibration. Compare both cones by the unit. -/
lemma realize {U V : ConvenientSpectrum.{u}} (f : U ⟶ V) :
    ∃ (A B : Sp.{u}) (i : A ⟶ B), cofObj A ∧ cofObj B ∧ cof orth i ∧
      Nonempty (L.obj U ≅ R A) ∧ Nonempty (L.obj V ≅ R B) ∧
      Nonempty (C f ≅ C (restriction.map i)) := by
  obtain ⟨T,j,r,hj,ht,hr,w⟩ := legResolution (projection.app U ≫ f) (replaced U).1
  let a := kanAdjunction.unit.app (replacement.obj U)
  let b := kanAdjunction.unit.app T
  have ha := Quillen.unitStable _ (replaced U).1
  have hb := Quillen.unitStable _ ht
  have co (Y : Seq.{u}) (h : QuillenSpec.cofibrant Y) : cofObj (prolongFunctor.obj Y) := by
    obtain ⟨Z,⟨hz⟩,k,hk⟩ := models.1 Y h
    exact ⟨Z,hz,k,hk⟩
  obtain ⟨s⟩ := coneCompare (projection.app U) r w (replaced U).2 hr
  obtain ⟨t⟩ := coneCompare (f := j) (g := restriction.map (prolongFunctor.map j)) a b
    (kanAdjunction.unit.naturality j) ha hb
  have iso {X Y : Seq.{u}} {k : X ⟶ Y} (h : convenientStableEquivalence k) :
      IsIso (L.map k) := convenientStableEquivalence.Q_inverts _ h
  have := iso (replaced U).2
  have := iso hr
  have := iso ha
  have := iso hb
  exact ⟨_,_,prolongFunctor.map j,co _ (replaced U).1,co _ ht,models.2.1 j hj,
    ⟨(asIso (L.map (projection.app U))).symm ≪≫ asIso (L.map a)⟩,
    ⟨(asIso (L.map r)).symm ≪≫ asIso (L.map b)⟩,⟨s.symm ≪≫ t⟩⟩

section
variable [ModelCategory Sp.{u}]
  (hc : cofibrations Sp.{u} = cof orth)
include hc

lemma cofib {A : Sp.{u}} (h : cofObj A) : IsCofibrant A := by
  obtain ⟨Z,hz,f,hf⟩ := h
  rw [isCofibrant_iff_of_isInitial f hz,cofibration_iff,hc]
  exact hf

/-- Compute the cone by pushing a cofibration out to zero, before and after applying G. -/
lemma preserve (F : H.{u} ⥤ H.{u}) (G : Sp.{u} ⥤ Sp.{u}) [G.IsLeftAdjoint]
    (hg : DerivedSmash.leftGood G)
    (he : ∀ A, IsCofibrant A → Nonempty (F.obj (R A) ≅ R (G.obj A))) :
    ConePreserving F := by
  intro U V f
  obtain ⟨A,B,i,ha,hb,hi,⟨sa⟩,⟨sb⟩,⟨sc⟩⟩ := realize f
  have ca := cofib hc ha
  have cb := cofib hc hb
  have ci : Cofibration i := by rwa [cofibration_iff,hc]
  obtain ⟨z,_⟩ := orthConcrete.zero A (⊥_ Sp)
  let j := pushout.inr i z
  let W := pushout i z
  have hj : Cofibration j := (cofibration_iff _).mpr
    ((cofibrations Sp).of_isPushout (IsPushout.of_hasPushout i z).flip ((cofibration_iff i).mp ci))
  have cw : IsCofibrant W := by
    rw [isCofibrant_iff]
    have e : initial.to W = j := initialIsInitial.hom_ext _ _
    rwa [e]
  obtain ⟨u⟩ := orthCone (IsPushout.of_hasPushout i z) hi
  obtain ⟨v⟩ := coneZeroSource (restriction.map j) (zeroR initialIsInitial)
  have gi : cof orth (G.map i) := by
    rw [← hc,← cofibration_iff]
    exact (hg i ci).1
  obtain ⟨u'⟩ := orthCone ((IsPushout.of_hasPushout i z).map G) gi
  obtain ⟨v'⟩ := coneZeroSource (restriction.map (G.map j))
    (zeroR (IsInitial.isInitialObj G _ initialIsInitial))
  exact ⟨_,_,restriction.map (G.map i),⟨F.mapIso sa ≪≫ (he A ca).some⟩,
    ⟨F.mapIso sb ≪≫ (he B cb).some⟩,
    ⟨F.mapIso (sc ≪≫ u ≪≫ v.symm) ≪≫ (he W cw).some ≪≫ v' ≪≫ u'.symm⟩⟩
end

open JointGeometry.StableExact.Biproducts
open JointGeometry.StableExact.Biproducts.Specs (pointSpectrum)
lemma shiftComm (F : H.{u} ⥤ H.{u}) [F.IsLeftAdjoint] (hf : ConePreserving F)
    (j : ℤ) : Nonempty (F.obj (D (j+1)) ≅ E.functor.obj (F.obj (D j))) := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  let f := constantConvenientMap (convenientShift j S) pointSpectrum
  obtain ⟨M,N,g,⟨s⟩,⟨t⟩,⟨u⟩⟩ := hf f
  obtain ⟨a⟩ := coneZeroTarget f localizedPointIsZero
  have hz := IsInitial.isInitialObj F _ localizedPointIsZero.isInitial
  have iz : IsZero (F.obj (L.obj pointSpectrum)) := IsZero.of_epi_eq_zero (𝟙 _) (hz.hom_ext _ _)
  obtain ⟨b⟩ := coneZeroTarget g (iz.of_iso t.symm)
  exact ⟨F.mapIso ((shiftedTargetIso S j).symm ≪≫ a.symm) ≪≫ u ≪≫ b ≪≫
    E.functor.mapIso s.symm⟩

lemma inductionSmash (F : H.{u} ⥤ H.{u}) [F.IsLeftAdjoint] (hf : ConePreserving F)
    (X : ConvenientSpectrum.{u}) (c d : ℤ) (hx : lower X c)
    (hs : Bound (F.obj (D 0)) d) : Bound (F.obj (L.obj X)) (d+c) := by
  have h (j : ℤ) : Bound (F.obj (D j)) (d+j) := by
    induction j using Int.induction_on with
    | zero => simpa using hs
    | succ n ih =>
      rw [← add_assoc]
      exact ((boundShift _ _).mp ih).iso (shiftComm F hf _).some.symm
    | pred n ih =>
      apply (boundShift _ _).mpr
      rw [add_assoc,sub_add_cancel]
      have e := (shiftComm F hf (-↑n-1)).some
      rw [sub_add_cancel] at e
      exact ih.iso e
  exact cellularInduction F hf X c _ hx (fun j hj i hi => h j i (by omega))

open IndexGeometry.TOP05.Convolution (pairing liftPair liftP extP)

def dayIso {A B X Y : Sp.{u}} (d : Day A B X) (e : Day A B Y) : X ≅ Y where
  hom := liftPair d (pairing e)
  inv := liftPair e (pairing d)
  hom_inv_id := by
    apply extP d
    intro a b x y
    change (liftPair e (pairing d)).level _ ((liftPair d (pairing e)).level _ _) = _
    rw [liftP]
    exact liftP e (pairing d) a b x y
  inv_hom_id := by
    apply extP e
    intro a b x y
    change (liftPair d (pairing e)).level _ ((liftPair e (pairing d)).level _ _) = _
    rw [liftP]
    exact liftP d (pairing e) a b x y

abbrev K : Spaces.Objects.{u} := ⟨S.obj.stage 0,S.property 0⟩

open scoped OnePoint
/-- Identify the restricted representable at zero with the sequential sphere via the free spectrum on S⁰. -/
lemma sphereModel : Nonempty (D.{u} 0 ≅ R Convolution.sphere) := by
  let a : BasedMap K.{u}.val (Convolution.sphere.val.level 0) :=
    ⟨⟨fun x => if (show ULift Bool from x).down then Convolution.tip else ⟨∞⟩,
      @continuous_of_discreteTopology (ULift.{u} Bool) _ _ _ _ _⟩, rfl⟩
  let g : Map (Enriched.F K 0) Convolution.sphere := freeLift (K := K) (a := 0) a
  let f : Map Convolution.sphere (Enriched.F K.{u} 0) := {
    level := fun n => ⟨⟨fun x => cell K x.down ⟨true⟩,
      (cellQ K).continuous.comp (Homeomorph.ulift.continuous.prodMk continuous_const)⟩,
      cellBase K _ _ (.inl rfl)⟩
    natural := fun _ _ => rfl }
  have gf : (show Enriched.F K 0 ⟶ _ from g) ≫ f = 𝟙 _ := by
    apply orthConcrete.ext
    intro n z
    obtain ⟨⟨j,x⟩,rfl⟩ := (cellQ K).surjective z
    change ULift Bool at x
    rcases x with ⟨_|_⟩
    · change cell K (compose j ∞) ⟨true⟩ = cell K j ⟨false⟩
      rw [compose_infty,cellBase K _ _ (.inl rfl)]
      exact (cellBase K j _ (.inr rfl)).symm
    · change cell K (compose j (unit 0)) ⟨true⟩ = cell K j ⟨true⟩
      rw [compose_unit]
  have fg : (show Convolution.sphere ⟶ _ from f) ≫ g = 𝟙 _ := by
    apply orthConcrete.ext
    intro n z
    exact congrArg ULift.up (compose_unit z.down)
  let e : Enriched.F K 0 ≅ Convolution.sphere := ⟨g,f,gf,fg⟩
  exact ⟨L.mapIso ((suspensionIso K).some ≪≫ restriction.mapIso e)⟩

abbrev O := orthWeak.{u}.Localization
abbrev T := stableComparison.{u}
def back (X : Sp.{u}) : T.inverse.obj (orthQ.obj X) ≅ R X :=
  (Localization.fac _ invertRestriction orthQ).app X

def front (X : Sp.{u}) : T.functor.obj (R X) ≅ orthQ.obj X :=
  T.functor.mapIso (back X).symm ≪≫ T.counitIso.app _

section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
  [(cofibrantObjects Sp.{u}).IsMonoidal] [MonoidalCategory O.{u}]
  [(CofibrantObject.ι ⋙ orthQ.{u}).Monoidal]

def smashFunctor (X : Sp.{u}) : H.{u} ⥤ H.{u} :=
  T.functor ⋙ tensorLeft (orthQ.obj X) ⋙ T.inverse

lemma evaluateSmash (X A : Sp.{u}) (hx : IsCofibrant X) (ha : IsCofibrant A) :
    Nonempty ((smashFunctor X).obj (R A) ≅ R (X ⊗ A)) := by
  let e := Functor.Monoidal.μIso (CofibrantObject.ι ⋙ orthQ)
    (CofibrantObject.mk X) (CofibrantObject.mk A)
  exact ⟨T.inverse.mapIso ((tensorLeft (orthQ.obj X)).mapIso (front A) ≪≫ e) ≪≫ back _⟩
end

theorem smash : ConnectivitySpec.smash.{u} := by
  intro X Y Z hX hY z c d hx hy
  obtain ⟨M,m,s,cl,cm,day,_,_,_,maps,hw,hc,_,_,m',s',br,W,adj,_⟩ :=
    DerivedSmash.result.{u}
  have cx := cofib hc hX
  have cy := cofib hc hY
  have cs : IsCofibrant Convolution.sphere.{u} := by
    rw [isCofibrant_iff,cofibration_iff,hc]
    exact PushoutProduct.sphereCofibrant _ (fun _ => Homeomorph.refl _) (fun _ => rfl)
      (fun _ _ _ _ => rfl) _ initialIsInitial _
  have h : DerivedSmash.BoxLaw Sp.{u} := DerivedSmash.boxOfDay hw hc day maps
  have left : (tensorLeft (orthQ.obj X)).IsLeftAdjoint :=
    (adj (CofibrantObject.mk X)).isLeftAdjoint
  have leftF : (smashFunctor X).IsLeftAdjoint := by
    unfold smashFunctor
    infer_instance
  have hf : ConePreserving (smashFunctor X) :=
    preserve hc _ (tensorLeft X) (DerivedSmash.leftTensor h X cx)
      (fun A ha => evaluateSmash X A cx ha)
  let u : X ⊗ Convolution.sphere ≅ X :=
    dayIso (day _ _) (Convolution.canonical _ _) ≪≫ Convolution.rightIso _
  have hs : Bound ((smashFunctor X).obj (D 0)) c :=
    ((bound_iff _ _).mpr hx).iso
      ((smashFunctor X).mapIso sphereModel.some ≪≫
        (evaluateSmash X Convolution.sphere cx cs).some ≪≫ L.mapIso (restriction.mapIso u)).symm
  have b := inductionSmash _ hf (restriction.obj Y) d c hy hs
  exact (bound_iff _ _).mp (b.iso ((evaluateSmash X Y cx cy).some ≪≫
    L.mapIso (restriction.mapIso (dayIso (day X Y) z))))

end IndexGeometry.TOP05.Connectivity

