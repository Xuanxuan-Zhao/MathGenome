import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrientationSignSystem
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.LocalSystems
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LocalOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringLifting
import Mathlib.Algebra.Algebra.Bilinear

/-! Integral orientation transport and its canonical pairing. -/

open CategoryTheory
open scoped unitInterval TensorProduct

universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Top03.OrientationSignSystem

open P202Specs.LocalOrientation P202Specs.Topology
open P202.LocalOrientation (generatorEquiv generatorEquiv_apply generator_change exists_generator basicSheet_open)
open Top03Specs.OrientationSignSystem (Lifts Realizes MapLaws systemOfMaps
  IsPairingMorphism tensorSquare)

abbrev fiber : Top03Specs.OrientationSignSystem.FiberType.{u} := @Top03Specs.OrientationSignSystem.fiber
abbrev projection : Top03Specs.OrientationSignSystem.ProjectionType.{u} := @Top03Specs.OrientationSignSystem.projection
abbrev negGenerator : Top03Specs.OrientationSignSystem.NegGeneratorType.{u} := @Top03Specs.OrientationSignSystem.negGenerator
abbrev sheetSwap : Top03Specs.OrientationSignSystem.SheetSwapType.{u} := @Top03Specs.OrientationSignSystem.sheetSwap
abbrev classMap : Top03Specs.OrientationSignSystem.ClassMapType.{u} := @Top03Specs.OrientationSignSystem.classMap
abbrev system : Top03Specs.OrientationSignSystem.SystemType.{u} := @Top03Specs.OrientationSignSystem.system
abbrev fiberIso : Top03Specs.OrientationSignSystem.FiberIsoType.{u} := @Top03Specs.OrientationSignSystem.fiberIso
abbrev bilinear : Top03Specs.OrientationSignSystem.BilinearType.{u} := @Top03Specs.OrientationSignSystem.bilinear
abbrev pairing : Top03Specs.OrientationSignSystem.PairingType.{u} := @Top03Specs.OrientationSignSystem.pairing
abbrev pairingMorphism : Top03Specs.OrientationSignSystem.PairingMorphismType.{u} := @Top03Specs.OrientationSignSystem.pairingMorphism

theorem rankOne : Top03Specs.OrientationSignSystem.rankOne.{u} :=
  fun {n M} [_] A x => (P202.LocalOrientation.localHomology ℤ n M A x n).1 rfl

theorem doubleCover : Top03Specs.OrientationSignSystem.doubleCover.{u} :=
  fun {n M} [_] A => P202.LocalOrientation.orientationCover n M A

private theorem generator_eq_or_neg {V : Type u} [AddCommGroup V] [Module ℤ V]
    (g w : Generators ℤ V) : w = g ∨ w = negGenerator g := by
  obtain ⟨a, ha, _⟩ := generator_change ℤ w.val g.val w.property g.property
  rcases Int.units_eq_one_or a with rfl | rfl
  · exact Or.inl (Subtype.ext (by simpa using ha.symm))
  · exact Or.inr (Subtype.ext (show w.val = -g.val by simpa using ha.symm))

private theorem negGenerator_ne {V : Type u} [AddCommGroup V] [Module ℤ V]
    (g : Generators ℤ V) : negGenerator g ≠ g := by
  intro h
  apply (by decide : (-1 : ℤ) ≠ 1)
  apply g.property.1
  have hv : -g.val = g.val := congrArg Subtype.val h
  exact (int_smul_eq_zsmul (inferInstance : Module ℤ V) (-1) g.val).trans
    ((neg_one_zsmul _).trans (hv.trans
      ((one_zsmul g.val).symm.trans
        (int_smul_eq_zsmul (inferInstance : Module ℤ V) 1 g.val).symm)))

variable {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)

private theorem sheetSwap_continuous : Continuous (sheetSwap A) := by
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨B, g, hg, rfl⟩
  have he : sheetSwap A ⁻¹' basicSheet B g = basicSheet B (-(g : SupportedGroup ℤ M B.closed n)) := by
    ext z
    change (∃ hx : z.1 ∈ B.interior,
        -z.2.val = restrictPoint ℤ (B.interior_subset_closed hx) n g) ↔
      ∃ hx : z.1 ∈ B.interior,
        z.2.val = restrictPoint ℤ (B.interior_subset_closed hx) n (-g)
    simp only [map_neg, neg_eq_iff_eq_neg]
  rw [he]
  exact basicSheet_open B _ (negGenerator ⟨g, hg⟩).property

theorem swapsSheets : Top03Specs.OrientationSignSystem.swapsSheets.{u} := by
  intro n M _ A
  refine ⟨sheetSwap_continuous A, ?_, ?_⟩
  · rintro ⟨x, g⟩
    have hg : negGenerator (negGenerator g) = g := Subtype.ext (neg_neg _)
    exact congrArg (fun g' => (⟨x, g'⟩ : IntegralCover A)) hg
  · rintro ⟨x, g⟩
    refine ⟨rfl, ?_, ?_⟩
    · intro h
      exact negGenerator_ne g (eq_of_heq (Sigma.mk.inj h).2)
    · rintro ⟨y, w⟩ (h : y = x)
      subst y
      rcases generator_eq_or_neg g w with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h]; rfl)

theorem liftsUniquely : Top03Specs.OrientationSignSystem.liftsUniquely.{u} := by
  intro n M _ A x y p g
  exact P202.Topology.pathLifting (IntegralCover A) M (projection A)
    (doubleCover A).1 p.toContinuousMap ⟨x, g⟩ p.source.symm

private theorem lift_end {x y : M} {p : Path x y} {g : IntegralFiber A x}
    {L : C(unitInterval, IntegralCover A)} (hL : Lifts A p g L) :
    ∃ w : IntegralFiber A y, L 1 = ⟨y, w⟩ := by
  have hy := (hL.1 1).trans p.target
  generalize h : L 1 = z at hy ⊢
  rcases z with ⟨z, w⟩
  change z = y at hy
  subst z
  exact ⟨w, rfl⟩

private theorem gen_exists (x : M) : Nonempty (IntegralFiber A x) := by
  obtain ⟨e⟩ := rankOne A x
  obtain ⟨g, hg⟩ := exists_generator ℤ e
  exact ⟨⟨g, hg⟩⟩

private theorem linearMap_eq_on_generator {V W : Type u} [AddCommGroup V] [Module ℤ V]
    [AddCommGroup W] [Module ℤ W] (g : Generators ℤ V) {f k : V →ₗ[ℤ] W}
    (h : f g.val = k g.val) : f = k := by
  ext a
  obtain ⟨z, rfl⟩ := g.property.2 a
  rw [LinearMap.map_smul, LinearMap.map_smul, h]

private theorem lift_swap {x y : M} {p : Path x y} {g : IntegralFiber A x}
    {L : C(unitInterval, IntegralCover A)} (hL : Lifts A p g L) :
    Lifts A p (negGenerator g) ((⟨sheetSwap A, sheetSwap_continuous A⟩ :
      C(IntegralCover A, IntegralCover A)).comp L) := by
  refine ⟨hL.1, ?_⟩
  exact congrArg (sheetSwap A) hL.2

private theorem sigma_generator_eq {x : M} {g w : IntegralFiber A x}
    (h : (⟨x, g⟩ : IntegralCover A) = ⟨x, w⟩) : g = w :=
  eq_of_heq (Sigma.mk.inj h).2

private theorem realizes_exists {x y : M} (γ : Path.Homotopic.Quotient x y) :
    ∃ T, Realizes A γ T := by
  refine Quotient.inductionOn γ ?_
  intro p
  obtain ⟨g⟩ := gen_exists A x
  obtain ⟨L, hL, _⟩ := liftsUniquely A p g
  obtain ⟨w, hw⟩ := lift_end A hL
  let e := (generatorEquiv ℤ g.val g.property).symm.trans (generatorEquiv ℤ w.val w.property)
  have he : e g.val = w.val := by
    have h : (generatorEquiv ℤ g.val g.property) 1 = g.val := by simp
    change (generatorEquiv ℤ w.val w.property)
      ((generatorEquiv ℤ g.val g.property).symm g.val) = w.val
    have hg := congrArg (generatorEquiv ℤ g.val g.property).symm h
    rw [LinearEquiv.symm_apply_apply] at hg
    rw [← hg]
    simp
  refine ⟨e.toLinearMap, ?_⟩
  intro q hq v K hK
  have hh : q.Homotopic p := Quotient.exact hq
  have hend : ∀ {g' : IntegralFiber A x} {L' : C(unitInterval, IntegralCover A)},
      Lifts A q g' K → Lifts A p g' L' → K 1 = L' 1 :=
    fun hK' hL' => P202.Topology.homotopicLiftEndpoints (IntegralCover A) M
      (projection A) (doubleCover A).1 x y q p hh K _ hK'.1 hL'.1
      (hK'.2.trans hL'.2.symm)
  rcases generator_eq_or_neg g v with rfl | rfl
  · exact ⟨w, (hend hK hL).trans hw, he⟩
  · refine ⟨negGenerator w, (hend hK (lift_swap A hL)).trans (congrArg (sheetSwap A) hw), ?_⟩
    change e (-g.val) = -w.val
    rw [map_neg, he]

theorem transportUnique : Top03Specs.OrientationSignSystem.transportUnique.{u} := by
  classical
  intro n M _ A x y γ
  have hex := realizes_exists A γ
  have hre : Realizes A γ (classMap A γ) := by
    change Realizes A γ (Top03Specs.OrientationSignSystem.classMap A γ)
    unfold Top03Specs.OrientationSignSystem.classMap
    rw [dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨hre, ?_⟩
  intro T hT
  obtain ⟨p, hp⟩ := Quotient.exists_rep γ
  obtain ⟨g⟩ := gen_exists A x
  obtain ⟨L, hL, _⟩ := liftsUniquely A p g
  obtain ⟨w, hw, hTw⟩ := hT p hp g L hL
  obtain ⟨v, hv, hCv⟩ := hre p hp g L hL
  have h : w = v := sigma_generator_eq A (hw.symm.trans hv)
  exact linearMap_eq_on_generator g (hTw.trans (by simpa only [h] using hCv.symm))

theorem transportFromGenerator : Top03Specs.OrientationSignSystem.transportFromGenerator.{u} := by
  intro n M _ A x y p g L hL
  obtain ⟨v, hv, h⟩ := (transportUnique A (Path.Homotopic.Quotient.mk p)).1 p rfl g L hL
  exact ⟨v, hv, fun T => ⟨fun hT => linearMap_eq_on_generator g (hT.trans h.symm),
    fun hT => hT.symm ▸ h⟩⟩


theorem classMap_refl (x : M) :
    classMap A (Path.Homotopic.Quotient.refl x) = LinearMap.id := by
  obtain ⟨g⟩ := gen_exists A x
  let L : C(unitInterval, IntegralCover A) := ContinuousMap.const _ ⟨x, g⟩
  have hL : Lifts A (Path.refl x) g L := ⟨fun _ => rfl, rfl⟩
  obtain ⟨v, hv, h⟩ := (transportUnique A (Path.Homotopic.Quotient.refl x)).1
    (Path.refl x) rfl g L hL
  have he : g = v := sigma_generator_eq A hv
  exact linearMap_eq_on_generator g (h.trans (congrArg Subtype.val he).symm)

private theorem lift_trans {x y z : M} {p : Path x y} {q : Path y z}
    {a : IntegralFiber A x} {b : IntegralFiber A y} {c : IntegralFiber A z}
    {L K : C(unitInterval, IntegralCover A)}
    (hL : Lifts A p a L) (hK : Lifts A q b K)
    (heL : L 1 = ⟨y, b⟩) (heK : K 1 = ⟨z, c⟩) :
    ∃ J : C(unitInterval, IntegralCover A), Lifts A (p.trans q) a J ∧ J 1 = ⟨z, c⟩ := by
  let l : Path (⟨x, a⟩ : IntegralCover A) ⟨y, b⟩ := ⟨L, hL.2, heL⟩
  let k : Path (⟨y, b⟩ : IntegralCover A) ⟨z, c⟩ := ⟨K, hK.2, heK⟩
  have hp := P202.Topology.coveringContinuous (IntegralCover A) M
    (projection A) (doubleCover A).1
  have hl : l.map hp = p := Path.ext (funext hL.1)
  have hk : k.map hp = q := Path.ext (funext hK.1)
  have hj := (l.map_trans k hp).trans (congrArg₂ Path.trans hl hk)
  exact ⟨(l.trans k).toContinuousMap, ⟨fun t => congrArg (fun r : Path x z => r t) hj,
    (l.trans k).source⟩, (l.trans k).target⟩

theorem classMap_trans {x y z : M}
    (α : Path.Homotopic.Quotient x y) (β : Path.Homotopic.Quotient y z) :
    classMap A (α.trans β) = (classMap A β).comp (classMap A α) := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep α
  obtain ⟨q, rfl⟩ := Quotient.exists_rep β
  obtain ⟨a⟩ := gen_exists A x
  obtain ⟨L, hL, _⟩ := liftsUniquely A p a
  obtain ⟨b, hb, hab⟩ := (transportUnique A (Path.Homotopic.Quotient.mk p)).1 p rfl a L hL
  obtain ⟨K, hK, _⟩ := liftsUniquely A q b
  obtain ⟨c, hc, hbc⟩ := (transportUnique A (Path.Homotopic.Quotient.mk q)).1 q rfl b K hK
  obtain ⟨J, hJ, hJ1⟩ := lift_trans A hL hK hb hc
  obtain ⟨c', hc', hacc'⟩ := (transportUnique A
    ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q))).1
      (p.trans q) rfl a J hJ
  have he : c' = c := sigma_generator_eq A (hc'.symm.trans hJ1)
  apply linearMap_eq_on_generator a
  change classMap A ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q))
    a.val = classMap A (Path.Homotopic.Quotient.mk q)
      (classMap A (Path.Homotopic.Quotient.mk p) a.val)
  change classMap A (Path.Homotopic.Quotient.mk p) a.val = b.val at hab
  change classMap A (Path.Homotopic.Quotient.mk q) b.val = c.val at hbc
  rw [hab, hbc]
  exact hacc'.trans (congrArg Subtype.val he)

private theorem mapLaws : MapLaws A :=
  ⟨classMap_refl A, fun α β => classMap_trans A α β⟩

private theorem system_eq : system A = systemOfMaps A (mapLaws A) := by
  classical
  change Top03Specs.OrientationSignSystem.system A = _
  unfold Top03Specs.OrientationSignSystem.system
  rw [dite_eq_left (mapLaws A)]

theorem system_fiber (x : M) : LocalSystem.fiber (system A) x = fiber n x :=
  congrArg (fun L => LocalSystem.fiber L x) (system_eq A)

theorem systemTransport : Top03Specs.OrientationSignSystem.systemTransport.{u} := by
  intro n M _ A
  change ∃ h : ∀ x, LocalSystem.fiber (system A) x = fiber n x, _
  have hsys := system_eq A
  simp only [Top03Specs.OrientationSignSystem.fiberIso]
  change ∃ h : ∀ x, LocalSystem.fiber (system A) x = fiber n x,
    ∀ {x y} γ a, (eqToIso (h y)).toLinearEquiv
      (LocalSystem.transport (system A) γ a) =
        classMap A γ ((eqToIso (h x)).toLinearEquiv a)
  rw [hsys]
  exact ⟨fun _ => rfl, fun {_ _} _ _ => rfl⟩

/-- Transport on the functor agrees with the linear map on actual local homology. -/
theorem system_transport {x y : M} (γ : Path.Homotopic.Quotient x y)
    (a : LocalSystem.fiber (system A) x) :
    fiberIso A y (system_fiber A y) (LocalSystem.transport (system A) γ a) =
      classMap A γ (fiberIso A x (system_fiber A x) a) := by
  obtain ⟨_, h⟩ := systemTransport A
  exact h γ a

private theorem bilinear_formula (x : M) (g : IntegralFiber A x) (a b : ℤ) :
    bilinear n x (a • g.val) (b • g.val) = a * b := by
  classical
  let e := generatorEquiv ℤ g.val g.property
  let E : fiber n x →ₗ[ℤ] ℤ := e.symm.toLinearMap
  let B : fiber n x →ₗ[ℤ] fiber n x →ₗ[ℤ] ℤ :=
    ((LinearMap.mul ℤ ℤ).compl₂ E).comp E
  have hB (z w : fiber n x) : B z w = E z * E w := rfl
  have hE (m : ℤ) : E (m • g.val) = m := by
    have he := generatorEquiv_apply ℤ g.val g.property m
    have he' : e m = m • g.val := by
      exact he.trans (int_smul_eq_zsmul (inferInstance : Module ℤ (fiber n x)) m g.val)
    exact (congrArg e.symm he').symm.trans (e.symm_apply_apply m)
  have hex : ∃ B : fiber n x →ₗ[ℤ] fiber n x →ₗ[ℤ] ℤ,
      ∀ (g : Generators ℤ (fiber n x)) (a b : ℤ), B (a • g.val) (b • g.val) = a * b := by
    refine ⟨B, fun k c d => ?_⟩
    rcases generator_eq_or_neg g k with rfl | rfl
    · rw [hB, hE, hE]
    · change B (c • -g.val) (d • -g.val) = c * d
      rw [hB, zsmul_neg, zsmul_neg, map_neg, map_neg, hE, hE, neg_mul_neg]
  change Top03Specs.OrientationSignSystem.bilinear n x _ _ = _
  unfold Top03Specs.OrientationSignSystem.bilinear
  rw [dite_eq_left hex]
  exact hex.choose_spec g a b

theorem pairingFormula : Top03Specs.OrientationSignSystem.pairingFormula.{u} :=
  fun {_ _} [_] A x g a b => bilinear_formula A x g a b

private theorem zsmul_generator_surjective {V : Type u} [AddCommGroup V] [Module ℤ V]
    (g : Generators ℤ V) : Function.Surjective (fun r : ℤ => r • g.val) := by
  intro v
  obtain ⟨c, hc⟩ := g.property.2 v
  exact ⟨c, (int_smul_eq_zsmul (inferInstance : Module ℤ V) c g.val).symm.trans hc⟩

theorem pairingPerfect : Top03Specs.OrientationSignSystem.pairingPerfect.{u} := by
  intro n M _ A x
  obtain ⟨g⟩ := gen_exists A x
  have h (a b : ℤ) := bilinear_formula A x g a b
  constructor
  · intro v w hvw
    obtain ⟨a, rfl⟩ := zsmul_generator_surjective g v
    obtain ⟨b, rfl⟩ := zsmul_generator_surjective g w
    have he := DFunLike.congr_fun hvw ((1 : ℤ) • g.val)
    rw [h, h, mul_one, mul_one] at he
    rw [he]
  · intro f
    refine ⟨f g.val • g.val, ?_⟩
    apply LinearMap.ext
    intro v
    obtain ⟨a, rfl⟩ := zsmul_generator_surjective g v
    rw [h, map_zsmul]
    exact Int.mul_comm _ _

theorem pairingInvariant : Top03Specs.OrientationSignSystem.pairingInvariant.{u} := by
  intro n M _ A x y γ a b
  obtain ⟨p, hp⟩ := Quotient.exists_rep γ
  obtain ⟨g⟩ := gen_exists A x
  obtain ⟨L, hL, _⟩ := liftsUniquely A p g
  obtain ⟨w, _, hw⟩ := (transportUnique A γ).1 p hp g L hL
  obtain ⟨r, rfl⟩ := zsmul_generator_surjective g a
  obtain ⟨s, rfl⟩ := zsmul_generator_surjective g b
  rw [map_zsmul, map_zsmul, hw,
    pairingFormula A y w, pairingFormula A x g]

private theorem pairingMorphism_exists :
    ∃ η : tensorSquare (system A) ⟶ LocalSystem.constantLift.{u,u} M,
      IsPairingMorphism A η := by
  obtain ⟨h, ht⟩ := systemTransport A
  let e (x : M) := fiberIso A x (h x)
  let P (x : FundamentalGroupoid M) :
      (system A).obj x →ₗ[ℤ] (system A).obj x →ₗ[ℤ] ℤ :=
    ((bilinear n x.as).compl₂ (e x.as).toLinearMap).comp (e x.as).toLinearMap
  let app (x : FundamentalGroupoid M) :
      (tensorSquare (system A)).obj x ⟶ (LocalSystem.constantLift.{u,u} M).obj x :=
    let p := TensorProduct.lift (P x)
    let q := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toLinearMap.comp p
    ModuleCat.ofHom q.toAddMonoidHom.toIntLinearMap
  have happ (x : FundamentalGroupoid M) (a b : (system A).obj x) :
      (app x (a ⊗ₜ[ℤ] b)).down =
        pairing n x.as (e x.as a ⊗ₜ[ℤ] e x.as b) := rfl
  have hnat (x y : FundamentalGroupoid M) (γ : x ⟶ y) :
      (tensorSquare (system A)).map γ ≫ app y =
        app x ≫ (LocalSystem.constantLift.{u,u} M).map γ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      apply ULift.ext
      change (app y (((system A).map γ) a ⊗ₜ[ℤ] ((system A).map γ) b)).down =
        (app x (a ⊗ₜ[ℤ] b)).down
      rw [happ, happ]
      have ha := ht (x := x.as) (y := y.as) γ a
      have hb := ht (x := x.as) (y := y.as) γ b
      change e y.as ((system A).map γ a) = classMap A γ (e x.as a) at ha
      change e y.as ((system A).map γ b) = classMap A γ (e x.as b) at hb
      rw [ha, hb]
      exact pairingInvariant A γ (e x.as a) (e x.as b)
    | add t s ht hs => rw [map_add, map_add, ht, hs]
  exact ⟨⟨app, hnat⟩, fun x h' a b => happ (.mk x) a b⟩

theorem pairingMorphismFormula : Top03Specs.OrientationSignSystem.pairingMorphismFormula.{u} := by
  classical
  intro n M _ A
  unfold Top03Specs.OrientationSignSystem.pairingMorphism
  rw [dite_eq_left (pairingMorphism_exists A)]
  exact (pairingMorphism_exists A).choose_spec

end Top03.OrientationSignSystem
