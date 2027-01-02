import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesMooreDetection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Connectivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesMooreDetection
open ConnectivitySpec TriangleSpec Connectivity
open private shiftedTargetIso suspensionToStableShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
set_option maxHeartbeats 1200000

structure Cyc {A : Type*} [AddCommGroup A] (x : A) (n : ℕ) : Prop where
  gen : ∀ a : A, ∃ m : ℤ, m • x = a
  ann : ∀ m : ℤ, m • x = 0 ↔ (n : ℤ) ∣ m

variable {A : Type*} [AddCommGroup A] {n : ℕ} {x : A}

lemma Cyc.equiv (h : Cyc x n) : Nonempty (A ≃+ ZMod n) := by
  let f : ℤ →+ A := AddMonoidHom.mk' (fun m : ℤ => m • x) (fun a b => add_smul a b x)
  let g : {f : ℤ →+ A // f n = 0} := ⟨f,(h.ann _).mpr dvd_rfl⟩
  refine ⟨(AddEquiv.ofBijective (ZMod.lift n g) ⟨(ZMod.lift_injective n (f := g)).mpr ?_,?_⟩).symm⟩
  · exact fun m hm => (ZMod.intCast_zmod_eq_zero_iff_dvd m n).mpr ((h.ann m).mp hm)
  · intro a
    obtain ⟨m,rfl⟩ := h.gen a
    exact ⟨m,ZMod.lift_coe n g m⟩

lemma cyclic (e : A ≃+ ZMod n) : Cyc (e.symm 1) n := by
  have eq (m : ℤ) : e (m • e.symm 1) = m := by simp [zsmul_eq_mul]
  constructor
  · intro a
    obtain ⟨m,hm⟩ := ZMod.intCast_surjective (e a)
    exact ⟨m,e.injective ((eq m).trans hm)⟩
  · intro m
    rw [← e.injective.eq_iff,eq,map_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]

variable [P : Preadditive H.{0}]
variable (add : ∀ e : H.{0} ≌ H.{0}, e.functor.Additive)
include add in
lemma endZ (j : ℤ) : Nonempty ((D.{0} j ⟶ D j) ≃+ ℤ) := by
  have := add E
  have next (i : ℤ) : (D.{0} i ⟶ D i) ≃+ (D (i+1) ⟶ D (i+1)) := by
    let t := shiftedTargetIso S.{0} i
    refine { toEquiv := E.fullyFaithfulFunctor.homEquiv.trans (t.homCongr t)
             map_add' := ?_ }
    intro a b
    change t.inv ≫ E.functor.map (a+b) ≫ t.hom = (t.inv ≫ E.functor.map a ≫ t.hom) +
      (t.inv ≫ E.functor.map b ≫ t.hom)
    rw [Functor.map_add,Preadditive.add_comp,Preadditive.comp_add]
  induction j using Int.induction_on with
  | zero =>
    let : HasFiniteBiproducts H.{0} :=
      JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
    let : HasBinaryBiproducts H.{0} := hasBinaryBiproducts_of_finite_biproducts _
    obtain ⟨x,hx⟩ := Triangles.repAll.{0} 0
    let e : (D.{0} 0 ⟶ L.obj S) ≃+ (Triangles.P 0).obj (L.obj S) :=
      { toEquiv := Equiv.ofBijective _ (hx _)
        map_add' := Triangles.addEval _ _ x hx _ }
    obtain ⟨d,_⟩ := sphereDegree.{0}.2
    exact ⟨(e.trans ((Triangles.πfac 0).app S).addCommGroupIsoToAddEquiv).trans d⟩
  | succ n ih => exact ⟨(next n).symm.trans ih.some⟩
  | pred n ih =>
    have t := next (-(n : ℤ)-1)
    rw [sub_add_cancel] at t
    exact ⟨t.trans ih.some⟩

include add in
/-- In the cyclic endomorphism group the identity generates, since multiplying
any generator by the identity returns the generator. -/
lemma identityCyc (j : ℤ) : Cyc (𝟙 (D.{0} j)) 0 := by
  obtain ⟨e⟩ := endZ add j
  let u := e.symm 1
  have gen (a : D.{0} j ⟶ D j) : e a • u = a := by
    apply e.injective
    simp [u]
  have hu : e (𝟙 _) * e (u ≫ u) = 1 := by
    have w := congrArg e (congrArg (fun a => a ≫ u) (gen (𝟙 _)))
    simp only [Preadditive.zsmul_comp,Category.id_comp,map_zsmul,zsmul_eq_mul,Int.cast_id] at w
    exact w.trans (e.apply_symm_apply 1)
  constructor
  · intro a
    refine ⟨e a * e (u ≫ u),e.injective ?_⟩
    rw [map_zsmul,zsmul_eq_mul,Int.cast_id,mul_assoc,mul_comm (e (u ≫ u)),hu,mul_one]
  · intro m
    have hn : e (𝟙 _) ≠ 0 := left_ne_zero_of_mul_eq_one hu
    rw [← e.injective.eq_iff,map_zero,map_zsmul,zsmul_eq_mul,Int.cast_id]
    simp [hn]

variable {X Y Z W : H.{0}} {j : ℤ}

lemma extendStep {i : W ⟶ Y} {q : W ⟶ X} {v : Y ⟶ X}
    (hi : step S j i) (hv : i ≫ v = q) (a : W ⟶ Z)
    (kill : ∀ b : D j ⟶ W, b ≫ q = 0 → b ≫ a = 0) :
    ∃ b : Y ⟶ Z, i ≫ b = a := by
  obtain ⟨U,V,f,t,G,l,r,⟨J,u,⟨hu⟩⟩,_,⟨h⟩,rfl⟩ := hi
  have z : L.map f ≫ t.inv ≫ a = 0 := by
    apply Cofan.IsColimit.hom_ext hu
    intro k
    rw [comp_zero,← Category.assoc,← Category.assoc]
    apply kill
    have dz : L.map f ≫ L.map (convenientCofiberInclusion f) = 0 :=
      ((Triangles.exactness P f).1 _).1 _ |>.mpr ⟨𝟙 _,Category.comp_id _⟩
    rw [← hv]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc (L.map f),dz,zero_comp,comp_zero]
  obtain ⟨w,hw⟩ := ((Triangles.exactness P f).1 Z).1 _ |>.mp z
  refine ⟨BinaryCofan.IsColimit.desc h w 0,?_⟩
  have hl : l ≫ BinaryCofan.IsColimit.desc h w 0 = w := BinaryCofan.IsColimit.inl_desc h w 0
  dsimp only at hw
  rw [Category.assoc,Category.assoc,hl,hw,Iso.hom_inv_id_assoc]

/-- Descend a compatible family along the cofiber of the telescope difference map. -/
lemma realize (A : ℕ → H.{0}) (i : ∀ k, A k ⟶ A (k+1))
    (q : ∀ k, A k ⟶ X) (a : ∀ k, A k ⟶ Z)
    (hq : ∀ k, i k ≫ q (k+1) = q k) (ha : ∀ k, i k ≫ a (k+1) = a k)
    (hg : ∀ k : ℕ, Good (q k) (j+k)) :
    ∃ r : X ⟶ Z, q 0 ≫ r = a 0 := by
  choose T ht using fun k => (Localization.Construction.objEquiv
    convenientStableEquivalence).surjective (A k)
  obtain ⟨C,_,_,_,u,_,⟨hu⟩⟩ := Compactness.derivedWedge T
  let B := L.obj (convenientWedge C)
  have hw : ∃ b : ∀ k, A k ⟶ B, Nonempty (IsColimit (Cofan.mk B b)) := by
    rw [← show (fun k => L.obj (T k)) = A from funext ht]
    exact ⟨u,⟨hu⟩⟩
  obtain ⟨b,⟨hb⟩⟩ := hw
  obtain ⟨U,V,f,s,t,e,hf,he⟩ := telescope (p := P) i b hb q hq
    (fun l => ⟨(l-j).toNat+1,fun k hk => (hg k).2 l (by omega)⟩)
  let d := Cofan.IsColimit.desc hb fun k => b k - i k ≫ b (k+1)
  let y := Cofan.IsColimit.desc hb a
  have z : d ≫ y = 0 := by
    apply Cofan.IsColimit.hom_ext hb
    intro k
    have hd : b k ≫ d = b k - i k ≫ b (k+1) := Cofan.IsColimit.fac hb _ k
    have hy (m) : b m ≫ y = a m := Cofan.IsColimit.fac hb _ m
    change b k ≫ d ≫ y = _
    rw [← Category.assoc,hd,Preadditive.sub_comp,hy,Category.assoc,hy,ha,sub_self,comp_zero]
  have zz : L.map f ≫ t.inv ≫ y = 0 := by
    change L.map f = s.hom ≫ d ≫ t.hom at hf
    simp [hf,z]
  obtain ⟨w,hw⟩ := ((Triangles.exactness P f).1 Z).1 _ |>.mp zz
  refine ⟨e.inv ≫ w,?_⟩
  dsimp only at hw
  rw [← he 0,Category.assoc,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,hw,
    Iso.hom_inv_id_assoc]
  exact Cofan.IsColimit.fac hb a 0

include add in
/-- Start the cellular tower with one sphere. Equal annihilators allow the first
extension, and all later attaching maps have zero composite by degree. -/
lemma detectBottom {x : D j ⟶ X} {z : D j ⟶ Z} (hx : Cyc x n) (hz : Cyc z n)
    (low : ∀ k < j, Subsingleton (D k ⟶ X))
    (high : ∀ k > j, Subsingleton (D k ⟶ Z)) :
    ∃ r : X ⟶ Z, Function.Injective (fun b : D j ⟶ X => b ≫ r) := by
  have good : Good x j := by
    constructor
    · intro a
      obtain ⟨m,rfl⟩ := hx.gen a
      exact ⟨m • 𝟙 _,by dsimp only; rw [Preadditive.zsmul_comp,Category.id_comp]⟩
    · intro k hk
      have := low k hk
      have := vanishSphere.{0} j k hk
      exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  let G (k : ℕ) := Σ d : Stage X (j+k), {a : d.A ⟶ Z //
    ∀ b : D (j+k) ⟶ d.A, b ≫ d.q = 0 → b ≫ a = 0}
  have startKill (b : D j ⟶ D j) (h : b ≫ x = 0) : b ≫ z = 0 := by
    obtain ⟨m,rfl⟩ := (identityCyc add j).gen b
    rw [Preadditive.zsmul_comp,Category.id_comp] at h ⊢
    exact (hz.ann m).mpr ((hx.ann m).mp h)
  let start : G 0 := ⟨⟨D j,x,by simpa using good⟩,z,by
    have h (l : ℤ) (e : l = j) : ∀ b : D l ⟶ D j, b ≫ x = 0 → b ≫ z = 0 := by
      subst l
      exact startKill
    exact h _ (by omega)⟩
  have next (k : ℕ) (d : G k) : ∃ e : G (k+1), ∃ i : d.1.A ⟶ e.1.A,
      i ≫ e.1.q = d.1.q ∧ i ≫ e.2.val = d.2.val := by
    obtain ⟨B,v,i,hi,hv,g⟩ := advance (p := P) d.1.good
    obtain ⟨b,hb⟩ := extendStep hi hv d.2.val d.2.property
    refine ⟨⟨⟨B,v,by simpa only [Nat.cast_add,Nat.cast_one,← add_assoc] using g⟩,
      b,?_⟩,i,hv,hb⟩
    intro a _
    have := high (j+↑(k+1)) (by omega)
    exact Subsingleton.elim _ _
  let d : ∀ k, G k := Nat.rec (motive := G) start (fun k a => (next k a).choose)
  choose i hi ha using fun k => (next k (d k)).choose_spec
  obtain ⟨r,hr⟩ := realize (fun k => (d k).1.A) i (fun k => (d k).1.q)
    (fun k => (d k).2.val) hi ha (fun k => (d k).1.good)
  change x ≫ r = z at hr
  refine ⟨r,fun a b h => sub_eq_zero.mp ?_⟩
  obtain ⟨m,hm⟩ := hx.gen (a-b)
  have eq : (a-b) ≫ r = 0 := by rw [Preadditive.sub_comp,sub_eq_zero.mpr h]
  rw [← hm,Preadditive.zsmul_comp,hr] at eq
  exact hm.symm.trans ((hx.ann m).mpr ((hz.ann m).mp eq))

lemma Cyc.post {a : D j ⟶ X} (h : Cyc a n) (e : X ≅ Y) : Cyc (a ≫ e.hom) n := by
  constructor
  · intro b
    obtain ⟨m,hm⟩ := h.gen (b ≫ e.inv)
    exact ⟨m,by rw [← Preadditive.zsmul_comp,hm,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩
  · intro m
    rw [← Preadditive.zsmul_comp,← h.ann m]
    exact ⟨fun w => (cancel_mono e.hom).mp (w.trans zero_comp.symm),fun w => by rw [w,zero_comp]⟩

lemma coneSurj {U V : ConvenientSpectrum.{0}} (f : U ⟶ V) (h : Bound (L.obj U) j) :
    Function.Surjective (fun a : D j ⟶ L.obj V => a ≫ L.map (convenientCofiberInclusion f)) := by
  have : Subsingleton (D j ⟶ L.obj (convenientSuspension U)) := (((boundShift _ _).mp h).iso (suspensionToStableShift.app U).symm) j (by omega)
  exact fun a => ((Triangles.exactness P f).2.1 _).2 a |>.mp (Subsingleton.elim _ _)

include add in
/-- The cofiber of multiplication by n carries a lift of every n-torsion class. -/
lemma moore {y : D j ⟶ Y} (hy : (n : ℤ) • y = 0) :
    ∃ (M : H.{0}) (b : D j ⟶ M) (v : M ⟶ Y), Bound M j ∧ Cyc b n ∧ b ≫ v = y := by
  obtain ⟨U,V,f,s,t,hf⟩ := Triangles.strictRepresentative ((n : ℤ) • 𝟙 (D.{0} j))
  let i := L.map (convenientCofiberInclusion f)
  have hz : L.map f ≫ t.inv ≫ y = 0 := by
    simp only [hf,Category.assoc,Iso.hom_inv_id_assoc,Preadditive.zsmul_comp,Category.id_comp,hy,comp_zero]
  obtain ⟨v,hv⟩ := ((Triangles.exactness P f).1 Y).1 _ |>.mp hz
  change i ≫ v = t.inv ≫ y at hv
  have h : Bound (D.{0} j) j := vanishSphere j
  have hu := h.iso s.symm
  have hid := identityCyc add j
  refine ⟨_,t.hom ≫ i,v,boundCone f hu (h.iso t),⟨?_,?_⟩,by rw [Category.assoc,hv,Iso.hom_inv_id_assoc]⟩
  · intro a
    obtain ⟨c,rfl⟩ := coneSurj f hu a
    obtain ⟨m,hm⟩ := hid.gen (c ≫ t.inv)
    refine ⟨m,?_⟩
    change m • (t.hom ≫ i) = c ≫ i
    rw [← Category.id_comp (t.hom ≫ i),← Preadditive.zsmul_comp,hm,Category.assoc,Iso.inv_hom_id_assoc]
  · intro m
    rw [← Category.id_comp (t.hom ≫ i),← Preadditive.zsmul_comp,← Category.assoc]
    change ((m • 𝟙 _) ≫ t.hom) ≫ i = 0 ↔ _
    rw [show ∀ a : D j ⟶ L.obj V, a ≫ i = 0 ↔ ∃ c, c ≫ L.map f = a from
      ((Triangles.exactness P f).1 _).2]
    constructor
    · rintro ⟨c,hc⟩
      obtain ⟨k,hk⟩ := hid.gen (c ≫ s.hom)
      rw [hf,← Category.assoc,← hk,← Category.assoc] at hc
      have he := (cancel_mono t.hom).mp hc
      rw [Preadditive.zsmul_comp,Category.id_comp,smul_smul] at he
      have hd := (hid.ann (k*n-m)).mp (by rw [sub_smul,he,sub_self])
      simp only [Nat.cast_zero,zero_dvd_iff,sub_eq_zero] at hd
      exact ⟨k,hd.symm.trans (mul_comm _ _)⟩
    · rintro ⟨k,rfl⟩
      refine ⟨k • s.inv,?_⟩
      rw [hf,Preadditive.zsmul_comp,Iso.inv_hom_id_assoc,← Preadditive.zsmul_comp,
        smul_smul,mul_comm]

def suspEquiv (j : ℤ) (U : ConvenientSpectrum.{0}) (ad : E.{0}.functor.Additive) :
    (D j ⟶ L.obj U) ≃+ (D (j+1) ⟶ L.obj (convenientSuspension U)) := by
  let t := shiftedTargetIso S.{0} j
  let s := (suspensionToStableShift.app U).symm
  refine { toEquiv := E.fullyFaithfulFunctor.homEquiv.trans (t.homCongr s)
           map_add' := ?_ }
  intro a b
  change t.inv ≫ E.functor.map (a+b) ≫ s.hom = (t.inv ≫ E.functor.map a ≫ s.hom) +
    (t.inv ≫ E.functor.map b ≫ s.hom)
  rw [Functor.map_add,Preadditive.add_comp,Preadditive.comp_add]

lemma suspNat {U V : ConvenientSpectrum.{0}} (f : U ⟶ V) (a : D j ⟶ L.obj U)
    (ad : E.{0}.functor.Additive) :
    suspEquiv j U ad a ≫ L.map (convenientSuspendedMap f) =
      suspEquiv j V ad (a ≫ L.map f) := by
  let s := suspensionToStableShift.{0}
  let t := shiftedTargetIso S.{0} j
  change (t.inv ≫ E.functor.map a ≫ s.inv.app U) ≫ (JointGeometry.StableModels.SuspensionGeometry.Specs.suspensionFunctor ⋙ L).map f =
    t.inv ≫ E.functor.map (a ≫ L.map f) ≫ s.inv.app V
  rw [Category.assoc,Category.assoc,← s.inv.naturality f,Functor.map_comp E.functor,
    Category.assoc]
  rfl

omit P in
lemma Cyc.map {B : Type*} [AddCommGroup B] (h : Cyc x n) (e : A ≃+ B) : Cyc (e x) n := by
  constructor
  · intro b
    obtain ⟨m,hm⟩ := h.gen (e.symm b)
    exact ⟨m,by rw [← map_zsmul,hm,e.apply_symm_apply]⟩
  · intro m
    rw [← map_zsmul, ← h.ann m, map_eq_zero_iff e e.injective]

omit P in
lemma kernelGenerator {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    {p : ℕ} (hp : p.Prime) (d : A →+ B) (f : B →+ C)
    (hd : Function.Injective d) (he : Function.Exact d f)
    {b : B} (hb : Cyc b (p^2)) (hc : Cyc (f b) p) :
    ∃ a : A, Cyc a p := by
  obtain ⟨a,ha⟩ := (he ((p : ℤ) • b)).mp (by rw [map_zsmul]; exact (hc.ann _).mpr dvd_rfl)
  refine ⟨a,⟨?_,?_⟩⟩
  · intro y
    obtain ⟨m,hm⟩ := hb.gen (d y)
    have h : m • f b = 0 := by rw [← map_zsmul,hm,he.apply_apply_eq_zero]
    obtain ⟨k,rfl⟩ := (hc.ann _).mp h
    exact ⟨k,hd (by rw [map_zsmul,ha,smul_smul,mul_comm,hm])⟩
  · intro m
    rw [← hd.eq_iff,map_zsmul,map_zero,ha,smul_smul,hb.ann,Nat.cast_pow,pow_two]
    exact mul_dvd_mul_iff_right (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)

include add in
/-- The boundary identifies this stem with the order-p kernel of reduction. -/
lemma coneBottom {B C : ConvenientSpectrum.{0}} (q : B ⟶ C)
    {p : ℕ} (hp : p.Prime) {b : D j ⟶ L.obj B} (hb : Cyc b (p^2))
    (hc : Cyc (b ≫ L.map q) p) (van : Subsingleton (D (j+1) ⟶ L.obj C)) :
    ∃ x : D (j+1) ⟶ L.obj (convenientMappingCofiber q), Cyc x p := by
  let d := L.map (convenientBoundary q)
  let f := L.map (convenientSuspendedMap q)
  have hd : Function.Injective (fun a : D (j+1) ⟶ _ => a ≫ d) := by
    intro a a' h
    have z : (a-a') ≫ d = 0 := by rw [Preadditive.sub_comp,sub_eq_zero.mpr h]
    obtain ⟨c,hc'⟩ := ((Triangles.exactness P q).2.1 _).2 _ |>.mp z
    apply sub_eq_zero.mp
    dsimp only at hc'
    rw [← hc',Subsingleton.elim c 0,zero_comp]
  refine kernelGenerator hp (Preadditive.rightComp (D (j+1)) d)
    (Preadditive.rightComp _ f) hd ((Triangles.exactness P q).2.2 _).2
    (hb.map (suspEquiv j B (add E))) ?_
  change Cyc (suspEquiv j B (add E) b ≫ L.map (convenientSuspendedMap q)) p
  rw [suspNat]
  exact hc.map _

lemma coneBound {B C : ConvenientSpectrum.{0}} (q : B ⟶ C)
    (h : Bound (L.obj B) j) (k : Bound (L.obj C) j)
    (sur : Function.Surjective (fun a : D j ⟶ L.obj B => a ≫ L.map q)) :
    Bound (L.obj (convenientMappingCofiber q)) (j+1) := by
  intro l hl
  by_cases hj : l = j
  · subst l
    have z (a : D j ⟶ L.obj (convenientMappingCofiber q)) : a = 0 := by
      obtain ⟨c,rfl⟩ := coneSurj q h a
      obtain ⟨b,rfl⟩ := sur c
      exact ((Triangles.exactness P q).1 _).2.apply_apply_eq_zero b
    exact ⟨fun a b => (z a).trans (z b).symm⟩
  exact boundCone q h k l (by omega)

omit P in
theorem result : detection := by
  intro P
  let := P
  intro ad p hp R hR l Y Z ey ez low high
  have eq : R = S := by cases R; congr
  subst R
  obtain ⟨e⟩ := ey
  obtain ⟨g⟩ := ez
  have hy := cyclic e
  obtain ⟨M,b,v,hm,hb,hv⟩ := moore ad (n := p^2) (j := l) (y := e.symm 1)
    ((hy.ann _).mpr (by rw [Nat.cast_pow,pow_two]; exact dvd_mul_right _ _))
  obtain ⟨B,C,q,s,t,hq⟩ := Triangles.strictRepresentative v
  have hB := hb.post s.symm
  have hC : Cyc ((b ≫ s.inv) ≫ L.map q) p := by
    rw [hq,Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,hv]
    exact hy.post t
  have sur : Function.Surjective (fun a : D l ⟶ L.obj B => a ≫ L.map q) := by
    intro a
    obtain ⟨m,rfl⟩ := hC.gen a
    exact ⟨m • (b ≫ s.inv),Preadditive.zsmul_comp _ _ _⟩
  have van : Subsingleton (D (l+1) ⟶ L.obj C) :=
    ((Iso.refl (D (l+1))).homCongr t).subsingleton_congr.mp (low _ (by omega))
  obtain ⟨x,hx⟩ := coneBottom ad q hp hB hC van
  have k : Bound Y l := fun i hi => low i (by omega)
  have bound := coneBound q (hm.iso s.symm) (k.iso t) sur
  obtain ⟨r,hr⟩ := detectBottom ad hx (cyclic g) bound (fun i hi => high i (by omega))
  exact ⟨B,C,q,t.symm,r,hB.equiv,sur,hr⟩

end IndexGeometry.TOP05.JamesPowerOperations.JamesMooreDetection
