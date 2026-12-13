import Mathlib.FieldTheory.Galois.Profinite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGalSheaf
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaStalk
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFiniteField
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaGm

open AlgebraicGeometry CategoryTheory Limits Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.EtaFiniteField
universe u
noncomputable section
namespace GeoVolumeTwo.EtaGalSheaf
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable (K : Type u) [Field K]

lemma covers : (⋃ _ : Unit, Set.range (geo K)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨(), default, Subsingleton.elim _ _⟩

theorem exactnessAb : Specs.GeoVolumeTwo.EtaGalSheaf.exactnessAb.{u} := by
  intro K _ C
  exact (EtaStalk.exactAbFamily _ (fun _ : Unit => SeparableClosure K)
    (fun _ => geo K) (covers K) C).trans ⟨fun h => h (), fun h _ => h⟩

theorem exactnessMod : Specs.GeoVolumeTwo.EtaGalSheaf.exactnessMod.{u} := by
  intro K _ R _ C
  exact (EtaStalk.exactModFamily _ R (fun _ : Unit => SeparableClosure K)
    (fun _ => geo K) (covers K) C).trans ⟨fun h => h (), fun h _ => h⟩

variable {A : Type (u+1)} [Category.{u} A] [HasColimitsOfSize.{u,u} A]

@[reassoc] lemma germ_shift (F : Sh K A) (U : (base K).Etale) (x : pts K U) (g : G K) :
    germ K F U x ≫ shift K F g = germ K F U (move K g x) := by
  unfold shift
  exact (pt K).toPresheafFiber_presheafFiberDesc (P := F.obj) (fun V y => germ K F V (move K g y)) (by
    intro V W f y
    refine ((pt K).toPresheafFiber_w f (move K g y) F.obj).trans ?_
    exact congrArg (germ K F W) (Category.assoc (onPoint K g) y ((Scheme.Etale.forget _).map f))) U x

@[reassoc] lemma germ_nat {F H : Sh K A} (f : F ⟶ H) (U : (base K).Etale) (x : pts K U) :
    germ K F U x ≫ (stalk K A).map f = f.hom.app (op U) ≫ germ K H U x :=
  (pt K).toPresheafFiber_naturality f.hom U x

lemma shift_one (F : Sh K A) : shift K F 1 = 𝟙 _ := by
  apply (pt K).presheafFiber_hom_ext (P := F.obj)
  intro U x
  change germ K F U x ≫ _ = germ K F U x ≫ _
  rw [germ_shift]
  refine Eq.trans ?_ (Category.comp_id (germ K F U x)).symm
  exact congrArg (germ K F U) (act_one x)

lemma shift_mul (F : Sh K A) (g h : G K) :
    shift K F (g*h) = shift K F h ≫ shift K F g := by
  apply (pt K).presheafFiber_hom_ext (P := F.obj)
  intro U x
  change germ K F U x ≫ _ = germ K F U x ≫ _
  rw [germ_shift, germ_shift_assoc, germ_shift]
  exact congrArg (germ K F U) (act_mul g h x)

lemma shift_nat {F H : Sh K A} (f : F ⟶ H) (g : G K) :
    shift K F g ≫ (stalk K A).map f = (stalk K A).map f ≫ shift K H g := by
  apply (pt K).presheafFiber_hom_ext (P := F.obj)
  intro U x
  change germ K F U x ≫ _ = germ K F U x ≫ _
  rw [germ_shift_assoc, germ_nat, germ_nat_assoc, germ_shift]

def specUnits (L : Type u) [Field L] :
    Roots 0 (Spec (.of L)) ≃+ Additive Lˣ :=
  (EtaGm.unitsEquiv _).trans
    (Units.mapEquiv (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv.toMulEquiv).toAdditive

lemma specUnits_map {L T : Type u} [Field L] [Field T] (f : L →+* T)
    (a : Roots 0 (Spec (.of L))) :
    (specUnits T (resRoot 0 (Spec.map (CommRingCat.ofHom f)) a)).toMul =
    Units.map f.toMonoidHom (specUnits L a).toMul := by
  apply Units.ext
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) a.toMul.val.val

lemma res_inj {L T : Type u} [Field L] [Field T] (f : L →+* T) :
    Function.Injective (resRoot 0 (Spec.map (CommRingCat.ofHom f))) := by
  intro a b h
  have e := congrArg (fun r => (specUnits T r).toMul) h
  rw [specUnits_map,specUnits_map] at e
  apply (specUnits L).injective
  apply Additive.toMul.injective
  apply Units.ext
  exact f.injective (congrArg Units.val e)

/-- A pointed component is finite with transitive fibre. Restriction to its geometric
point is injective on units since it comes from an embedding of fields. -/
lemma smallStage (U : (base K).Etale) (x : pts K U) :
    ∃ (V : (base K).Etale) (f : V ⟶ U) (y : pts K V),
      (pt K).fiber.map f y = x ∧ IsFinite V.hom ∧ Function.Injective (resRoot 0 y.left) ∧
      ∀ z : pts K V, ∃ g, move K g y = z := by
  let X := (Scheme.Etale.forget _).obj U
  have : Etale X.hom := U.prop
  obtain ⟨L, _, _, ⟨hf,hs⟩, i, hi, h, w⟩ := atPoint K X (x.left (default : Spec (.of (SeparableClosure K))))
  have he : Etale (sp K L).hom := by
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    rw [← w]
    infer_instance
  let V := Scheme.Etale.mk (sp K L).hom
  let f : V ⟶ U := MorphismProperty.Over.homMk i w
  have hr : Set.range x.left ⊆ Set.range i := by
    rintro _ ⟨a,rfl⟩
    rw [@Subsingleton.elim ↥(Spec (.of (SeparableClosure K))) _ a default]
    exact ⟨default,h _⟩
  let y : pts K V := Over.homMk (IsOpenImmersion.lift i x.left hr) (by
    change _ ≫ (sp K L).hom = geo K
    rw [show (sp K L).hom = i ≫ X.hom from w.symm, ← Category.assoc,
      IsOpenImmersion.lift_fac]
    exact Over.w x)
  refine ⟨V,f,y, Over.OverMorphism.ext (IsOpenImmersion.lift_fac i x.left hr),
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hf), ?_, ?_⟩
  · obtain ⟨a,ha⟩ := (arr_bij (A := L) (B := SeparableClosure K)).2 y
    change Function.Injective (resRoot 0 (Over.Hom.left (show sp K (SeparableClosure K) ⟶ sp K L from y)))
    rw [← ha]
    exact res_inj a.toRingHom
  intro z
  change ∃ g : G K, act K g (X := sp K L) y = z
  obtain ⟨a,ha⟩ := (arr_bij (A := L) (B := SeparableClosure K)).2 y
  obtain ⟨b,hb⟩ := (arr_bij (A := L) (B := SeparableClosure K)).2 z
  let t := b.comp a.equivFieldRange.symm.toAlgHom
  let g : G K := AlgEquiv.ofBijective (t.liftNormal (SeparableClosure K))
    (AlgHom.normal_bijective K _ _ _)
  refine ⟨g, ?_⟩
  have eq : g.toAlgHom.comp a = b := by
    apply AlgHom.ext; intro l
    exact (t.liftNormal_commutes (SeparableClosure K) (a.equivFieldRange l)).trans
      (congrArg b (a.equivFieldRange.symm_apply_apply l))
  rw [← ha, ← hb, ← eq, arr_comp]
  rfl


lemma move_map {U V : (base K).Etale} (f : U ⟶ V) (g : G K) (x : pts K U) :
    (pt K).fiber.map f (move K g x) = move K g ((pt K).fiber.map f x) :=
  Category.assoc (onPoint K g) x ((Scheme.Etale.forget _).map f)

lemma point_open (U : (base K).Etale) (x : pts K U) :
    IsOpen {g : G K | move K g x = x} := by
  obtain ⟨V,f,y,rfl,hV,_,_⟩ := smallStage K U x
  have ho := (@finiteContinuous K _ ((Scheme.Etale.forget _).obj V) hV V.prop).2.2.2 y
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  apply Filter.mem_of_superset ((ho.preimage (Homeomorph.mulLeft g⁻¹).continuous).mem_nhds
    (x := g) (by change act K (g⁻¹*g) y = y; rw [inv_mul_cancel,act_one]))
  intro h hh
  change move K (g⁻¹*h) y = y at hh
  have eq := congrArg (move K g) hh
  change act K g (act K (g⁻¹*h) y) = act K g y at eq
  rw [← act_mul, mul_inv_cancel_left] at eq
  change move K h y = move K g y at eq
  change move K h ((pt K).fiber.map f y) = _
  rw [← move_map, eq, move_map]
  exact hg

variable {FC : A → A → Type u} {CC : A → Type u}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} A FC]
  [PreservesFilteredColimitsOfSize.{u,u} (forget A)]

lemma action_main : actionLaw K (forget A) := by
  refine ⟨fun F => ⟨shift_one K F, shift_mul K F, ?_⟩, fun f => shift_nat K f⟩
  intro m
  obtain ⟨U,x,a,rfl⟩ := (pt K).toPresheafFiber_jointly_surjective (P := F.obj) m
  have e (g : G K) :
      shift K F g (germ K F U x a) = germ K F U (move K g x) a :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans <| ConcreteCategory.congr_hom (germ_shift K F U x g) a
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  apply Filter.mem_of_superset (((point_open K U x).preimage (Homeomorph.mulLeft g⁻¹).continuous).mem_nhds
    (x := g) (by change act K (g⁻¹*g) x = x; rw [inv_mul_cancel,act_one]))
  intro h hh
  change act K (g⁻¹*h) x = x at hh
  have eq := congrArg (act K g) hh
  rw [← act_mul, mul_inv_cancel_left] at eq
  exact (e h).trans ((congrArg (fun y => germ K F U y a) eq).trans ((e g).symm.trans hg))

theorem actionLawAb : Specs.GeoVolumeTwo.EtaGalSheaf.actionLawAb.{u} :=
  fun K _ => action_main K
theorem actionLawMod : Specs.GeoVolumeTwo.EtaGalSheaf.actionLawMod.{u} :=
  fun K _ _ _ => action_main K

section
variable {T : Type u} (ρ : G K → T → T)
  (P : (base K).Etaleᵒᵖ ⥤ Type u)
  (v : ∀ U : (base K).Etale, P.obj (op U) → pts K U → T)
/-- Compatible functions agree on any two lifts of a geometric point by
cofilteredness. Equivariance of their common value can be tested on one lift. -/
lemma glue
    (inj : ∀ U, Function.Injective (v U))
    (eqv : ∀ U a g x, v U a (move K g x) = ρ g (v U a x))
    (sur : ∀ U (s : pts K U → T), (∀ g x, s (move K g x) = ρ g (s x)) →
      ∃ a, v U a = s)
    (res : ∀ {U V} (f : U ⟶ V) a x, v U (P.map f.op a) x = v V a ((pt K).fiber.map f x)) :
    Presheaf.IsSheaf (base K).smallEtaleTopology P := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS a ha
  have ex (x : pts K U) : ∃ t : T, ∀ ⦃V⦄ (f : V ⟶ U) (hf : S f) (y : pts K V),
      (pt K).fiber.map f y = x → v V (a f hf) y = t := by
    obtain ⟨V,f,hf,y,hy⟩ := (pt K).jointly_surjective _ hS x
    refine ⟨v V (a f hf) y, ?_⟩
    intro W b hb z hz
    let α : (pt K).fiber.elementsMk _ y ⟶ (pt K).fiber.elementsMk _ x := ⟨f,hy⟩
    let β : (pt K).fiber.elementsMk _ z ⟶ (pt K).fiber.elementsMk _ x := ⟨b,hz⟩
    obtain ⟨w,p,q,e⟩ := IsCofiltered.cospan α β
    have he : p.1 ≫ f = q.1 ≫ b := congrArg Functor.Elements.Hom.hom e
    have h := congrArg (fun c => v w.1 c w.2) (ha p.1 q.1 hf hb he)
    dsimp only at h
    rw [res,res,show (pt K).fiber.map p.1 w.2 = y from p.2,
      show (pt K).fiber.map q.1 w.2 = z from q.2] at h
    exact h.symm
  choose s hs using ex
  obtain ⟨c,hc⟩ := sur U s (by
    intro g x
    obtain ⟨V,f,hf,y,rfl⟩ := (pt K).jointly_surjective _ hS x
    rw [← hs _ f hf y rfl, ← hs _ f hf (move K g y) (move_map K f g y), eqv])
  refine ⟨c, ?_, ?_⟩
  · intro V f hf
    apply inj
    funext y
    rw [res,hc]
    exact (hs _ f hf y rfl).symm
  · intro d hd
    apply inj
    funext x
    obtain ⟨V,f,hf,y,rfl⟩ := (pt K).jointly_surjective _ hS x
    rw [← res,hd f hf,hc]
    exact hs _ f hf y rfl
end


lemma orbit_section {T : Type u} [MulAction (G K) T]
    (ho : ∀ t : T, IsOpen {g : G K | g • t = t}) (m : T) :
    ∃ (U : (base K).Etale) (x : pts K U) (s : pts K U → T),
      (∀ g y, s (move K g y) = g • s y) ∧ s x = m := by
  let S := MulAction.orbit (G K) m
  have : Finite (G K ⧸ MulAction.stabilizer (G K) m) :=
    Subgroup.quotient_finite_of_isOpen _ (ho m)
  have : Finite S := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (G K) m).symm
  have hs (s : S) : IsOpen {g : G K | g • s = s} := by
    convert ho s.val using 1
    ext g
    exact Subtype.ext_iff
  obtain ⟨X,hf,he,e,h⟩ := essentiallySurjective K S hs
  let U := Scheme.Etale.mk X.hom
  let t : S := ⟨m, MulAction.mem_orbit_self _⟩
  refine ⟨U,e t,fun y => (e.symm y).val, ?_, congrArg Subtype.val (e.symm_apply_apply t)⟩
  intro g y
  have eq : e.symm (act K g y) = g • e.symm y := by
    apply e.injective
    rw [e.apply_symm_apply,h,e.apply_symm_apply]
  exact congrArg Subtype.val eq

variable (D : A ⥤ Type u) (M : Action A (G K))
/-- Evaluation on the sheaf of equivariant functions, with its universal
properties both for elements and for morphisms out of a coefficient object. -/
structure Model where
  F : Sh K A
  ev : ∀ (U : (base K).Etale), pts K U → (F.obj.obj (op U) ⟶ M.V)
  res : ∀ ⦃U V⦄ (f : U ⟶ V) x, F.obj.map f.op ≫ ev U x = ev V ((pt K).fiber.map f x)
  equiv : ∀ U g x, ev U (move K g x) = ev U x ≫ (M.ρ g).asHom
  inj : ∀ U (a b : D.obj (F.obj.obj (op U))), (∀ x, D.map (ev U x) a = D.map (ev U x) b) → a = b
  sur : ∀ U (s : pts K U → D.obj M.V), (∀ g x, s (move K g x) = D.map (M.ρ g).asHom (s x)) →
    ∃ a, ∀ x, D.map (ev U x) a = s x
  lift : ∀ {B : A} (U : (base K).Etale) (s : pts K U → (B ⟶ M.V)),
    (∀ g x, s (move K g x) = s x ≫ (M.ρ g).asHom) →
    ∃ a : B ⟶ F.obj.obj (op U), ∀ x, a ≫ ev U x = s x

namespace Model
variable {K D M} (N : Model K D M)
def eval : (stalk K A).obj N.F ⟶ M.V :=
  (pt K).presheafFiberDesc (P := N.F.obj) N.ev N.res

@[reassoc] lemma germ_eval (U : (base K).Etale) (x : pts K U) :
    germ K N.F U x ≫ N.eval = N.ev U x :=
  (pt K).toPresheafFiber_presheafFiberDesc N.ev N.res U x

lemma comm (g : G K) : shift K N.F g ≫ N.eval = N.eval ≫ (M.ρ g).asHom := by
  apply (pt K).presheafFiber_hom_ext (P := N.F.obj)
  intro U x
  change germ K N.F U x ≫ _ = germ K N.F U x ≫ _
  rw [germ_shift_assoc, germ_eval, germ_eval_assoc, N.equiv]

omit [HasColimitsOfSize.{u,u} A] in
lemma hom_ext [D.Faithful] {U : (base K).Etale} {B : A} {f h : B ⟶ N.F.obj.obj (op U)}
    (w : ∀ x, f ≫ N.ev U x = h ≫ N.ev U x) : f = h := by
  apply D.map_injective
  ext a
  apply N.inj
  intro x
  simpa only [Functor.map_comp, types_comp_apply] using!
    congrArg (fun k => D.map k a) (w x)

/-- Equality can be tested on a transitive component. Every element is
represented on the finite étale scheme associated to its orbit. -/
lemma eval_bij (N : Model K (forget A) M)
    (ho : ∀ m : ToType M.V, IsOpen {g | (M.ρ g).asHom m = m}) :
    Function.Bijective N.eval := by
  constructor
  · intro a b
    obtain ⟨U,x,s,t,rfl,rfl⟩ := (pt K).toPresheafFiber_jointly_surjective₂ (P := N.F.obj) a b
    intro h
    have eq : N.ev U x s = N.ev U x t := by
      simpa only [← N.germ_eval, ConcreteCategory.comp_apply] using!
        (show N.eval (germ K N.F U x s) = N.eval (germ K N.F U x t) from h)
    obtain ⟨V,f,y,hy,_,_,trans⟩ := smallStage K U x
    apply ((pt K).toPresheafFiber_eq_iff' (P := N.F.obj) U x s t).mpr
    refine ⟨V,f,y,hy,N.inj V _ _ ?_⟩
    intro z
    obtain ⟨g,rfl⟩ := trans z
    change N.ev V _ (N.F.obj.map f.op s) = N.ev V _ (N.F.obj.map f.op t)
    rw [N.equiv, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply (N.F.obj.map f.op), N.res, hy, eq,
      ← ConcreteCategory.comp_apply (N.F.obj.map f.op), N.res, hy]
  · intro m
    let : MulAction (G K) (ToType M.V) := {
      smul := fun g x => (M.ρ g).asHom x
      one_smul := by intro x; change (M.ρ 1).asHom x = x; rw [map_one, End.one_asHom, ConcreteCategory.id_apply]
      mul_smul := by intro g h x; change (M.ρ (g*h)).asHom x = (M.ρ g).asHom ((M.ρ h).asHom x); rw [map_mul, End.mul_asHom, ConcreteCategory.comp_apply] }
    obtain ⟨U,x,s,hs,hx⟩ := orbit_section K ho m
    obtain ⟨a,ha⟩ := N.sur U s hs
    refine ⟨germ K N.F U x a, ?_⟩
    erw [← ConcreteCategory.comp_apply, N.germ_eval]
    exact (ha x).trans hx
end Model

def rep (F : Sh K A) : Action A (G K) where
  V := (stalk K A).obj F
  ρ := {
    toFun := fun g => .of (shift K F g)
    map_one' := End.ext (shift_one K F)
    map_mul' := fun g h => End.ext (shift_mul K F g h) }

omit [PreservesFilteredColimitsOfSize.{u,u} (forget A)] in
lemma correspond (N : Model K (forget A) M) (F : Sh K A)
    (f : (stalk K A).obj F ⟶ M.V)
    (h : ∀ g, shift K F g ≫ f = f ≫ (M.ρ g).asHom) :
    ∃! a : F ⟶ N.F, (stalk K A).map a ≫ N.eval = f := by
  have hx (U : (base K).Etale) := N.lift U (fun x => germ K F U x ≫ f)
    (fun g x => by rw [← germ_shift, Category.assoc, h, Category.assoc])
  choose a ha using hx
  let b : F ⟶ N.F := ⟨{
    app := fun U => a U.unop
    naturality := by
      intro U V i
      apply N.hom_ext (U := V.unop)
      intro x
      rw [Category.assoc,ha,Category.assoc]
      erw [N.res i.unop,ha, ← Category.assoc]
      exact congrArg (fun k => k ≫ f) ((pt K).toPresheafFiber_w i.unop x F.obj) }⟩
  refine ⟨b, ?_, ?_⟩
  · apply (pt K).presheafFiber_hom_ext (P := F.obj)
    intro U x
    change germ K F U x ≫ _ = germ K F U x ≫ _
    rw [germ_nat_assoc,N.germ_eval]
    exact ha U x
  · intro c hc
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply N.hom_ext (U := U.unop)
    intro x
    change c.hom.app (op U.unop) ≫ _ = a U.unop ≫ _
    erw [ha,← N.germ_eval,← Category.assoc,← germ_nat,Category.assoc,hc]

variable [(forget A).ReflectsIsomorphisms]
lemma essential_main (models : ∀ M : Action A (G K), Nonempty (Model K (forget A) M)) :
    essential K (forget A) := by
  intro M ho
  obtain ⟨N⟩ := models M
  have := (ConcreteCategory.isIso_iff_bijective N.eval).mpr (N.eval_bij ho)
  exact ⟨N.F,asIso N.eval,N.comm⟩

def conservative (B : Type (u+1)) [Category.{u} B] [HasColimitsOfSize.{u,u} B] : Prop :=
  ∀ {F H : Sh K B} (a : F ⟶ H), IsIso ((stalk K B).map a) → IsIso a

/-- The comparison with equivariant functions is an isomorphism since
its stalk is inverse to evaluation and the geometric point is conservative. -/
lemma unit_iso (H : Sh K A) (N : Model K (forget A) (rep K H))
    (hc : conservative K A) :
    ∃ b : H ⟶ N.F, IsIso b ∧ (stalk K A).map b ≫ N.eval = 𝟙 _ := by
  have he := (ConcreteCategory.isIso_iff_bijective N.eval).mpr
    (N.eval_bij ((action_main K (A := A)).1 H).2.2)
  obtain ⟨b,hb,_⟩ := correspond K _ N H (𝟙 _) (by
    intro g
    rw [Category.comp_id,Category.id_comp]
    rfl)
  refine ⟨b,hc b ?_,hb⟩
  have eq : (stalk K A).map b = inv N.eval := by
    rw [← cancel_mono N.eval, hb, IsIso.inv_hom_id]
  rw [eq]
  infer_instance

lemma full_main (models : ∀ M : Action A (G K), Nonempty (Model K (forget A) M))
    (hc : conservative K A) : fullFaith K (A := A) := by
  intro F H f hf
  obtain ⟨N⟩ := models (rep K H)
  obtain ⟨b,hb,e⟩ := unit_iso K H N hc
  obtain ⟨c,hc',uniq⟩ := correspond K _ N F f hf
  have eq (a : F ⟶ H) : (stalk K A).map (a ≫ b) ≫ N.eval = (stalk K A).map a := by
    rw [Functor.map_comp,Category.assoc,e,Category.comp_id]
  refine ⟨c ≫ inv b, ?_, ?_⟩
  · dsimp only; rw [← eq, Category.assoc, IsIso.inv_hom_id, Category.comp_id,hc']
  · intro a ha
    rw [← cancel_mono b, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact uniq _ ((eq a).trans ha)

lemma sections_main (models : ∀ M : Action A (G K), Nonempty (Model K (forget A) M))
    (hc : conservative K A) : sections K (forget A) := by
  intro F U s
  obtain ⟨N⟩ := models (rep K F)
  obtain ⟨b,hb,e⟩ := unit_iso K F N hc
  let j := b.hom.app (op U)
  have hj : IsIso j := by
    dsimp [j]
    have : IsIso b.hom := (sheafToPresheaf _ _).map_isIso b
    infer_instance
  have eq (x : pts K U) : j ≫ N.ev U x = germ K F U x := by
    unfold j
    erw [← N.germ_eval,← Category.assoc,← germ_nat,Category.assoc,e]
    exact Category.comp_id _
  have he (x : pts K U) (a : ToType (F.obj.obj (op U))) :
      N.ev U x (j a) = germ K F U x a :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom (eq x) a)
  have bij := (ConcreteCategory.isIso_iff_bijective j).mp hj
  constructor
  · intro h
    obtain ⟨t,ht⟩ := N.sur U s h
    obtain ⟨a,rfl⟩ := bij.2 t
    refine ⟨a,fun x => (he x a).symm.trans (ht x),?_⟩
    intro d hd
    apply bij.1
    apply N.inj
    intro x
    exact (he x d).trans ((hd x).trans (ht x).symm)
  · rintro ⟨a,ha,_⟩ g x
    rw [← ha,← ha]
    exact (ConcreteCategory.congr_hom (germ_shift K F U x g) a).symm.trans
      (ConcreteCategory.comp_apply _ _ _)

lemma globals_main (hs : sections K D) : globals K D := by
  intro F m
  have uniq (x : pts K (topObj K)) : x = topPt K := by
    apply Over.OverMorphism.ext
    have h : x.left ≫ 𝟙 (base K) = geo K := Over.w x
    erw [Category.comp_id] at h
    exact h
  rw [← show (∀ g x, (fun _ : pts K (topObj K) => m) (move K g x) =
      D.map (shift K F g) m) ↔ (∀ g, D.map (shift K F g) m = m) from
        ⟨fun h g => (h g (topPt K)).symm,fun h g _ => (h g).symm⟩]
  refine (hs F (topObj K) (fun _ => m)).trans ?_
  apply existsUnique_congr
  intro a
  exact ⟨fun h => h (topPt K),fun h x => by rw [uniq x]; exact h⟩

namespace Ab

variable (W : Action AddCommGrpCat.{u} (G K))
def space (U : (base K).Etale) : AddSubgroup (pts K U → W.V) where
  carrier := {s | ∀ g x, s (move K g x) = (W.ρ g).asHom (s x)}
  zero_mem' := fun g x => (map_zero (W.ρ g).asHom.hom).symm
  add_mem' := by
    intro a b ha hb g x
    exact (congrArg₂ (· + ·) (ha g x) (hb g x)).trans (map_add (W.ρ g).asHom.hom _ _).symm
  neg_mem' := fun {a} ha g x => (congrArg Neg.neg (ha g x)).trans (map_neg (W.ρ g).asHom.hom _).symm

def pre : (base K).Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (space K W U.unop)
  map f := AddCommGrpCat.ofHom {
    toFun := fun a => ⟨fun x => a.val ((pt K).fiber.map f.unop x), by
      intro g x
      dsimp only
      rw [move_map]
      exact a.property g _⟩
    map_add' := fun _ _ => rfl
    map_zero' := rfl }
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    funext x
    exact congrArg a.val (by simp)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    funext x
    exact congrArg a.val (by simp)

def sheaf : Sh K AddCommGrpCat.{u} := ⟨pre K W, by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
  exact glue K (fun g => (W.ρ g).asHom) (pre K W ⋙ forget AddCommGrpCat.{u})
    (fun U a => (a : space K W U).val)
    (fun _ => Subtype.val_injective) (fun _ a => a.property)
    (fun _ s h => ⟨⟨s,h⟩,rfl⟩) (fun _ _ _ => rfl)⟩

def model : Model K (forget AddCommGrpCat.{u}) W where
  F := sheaf K W
  ev U x := AddCommGrpCat.ofHom {
    toFun := fun a : space K W U => a.val x
    map_add' := fun _ _ => rfl
    map_zero' := rfl }
  res := by
    intro U V f x
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  equiv := by
    intro U g x
    apply ConcreteCategory.hom_ext
    intro a
    exact (a : space K W U).property g x
  inj U a b h := Subtype.ext (funext h)
  sur U s h := ⟨⟨s,h⟩, fun _ => rfl⟩
  lift := by
    intro B U s hs
    refine ⟨AddCommGrpCat.ofHom {
      toFun := fun b : B => (⟨fun x => s x b, fun g x =>
        ConcreteCategory.congr_hom (hs g x) b⟩ : space K W U)
      map_add' := fun a b => Subtype.ext (funext fun x => map_add (s x).hom a b)
      map_zero' := Subtype.ext (funext fun x => map_zero (s x).hom) }, ?_⟩
    intro x
    apply ConcreteCategory.hom_ext
    intro b
    rfl

lemma detects : conservative K AddCommGrpCat.{u} := by
  intro F H a h
  apply (EtaStalk.isoAbFamily _  (fun _ : Unit => SeparableClosure K)
    (fun _ => geo K) (covers K) a).mpr
  exact fun _ => h
end Ab

theorem essentialAb : Specs.GeoVolumeTwo.EtaGalSheaf.essentialAb.{u} := by
  intro K _
  exact essential_main K (fun M => ⟨Ab.model K M⟩)
theorem fullFaithAb : Specs.GeoVolumeTwo.EtaGalSheaf.fullFaithAb.{u} := by
  intro K _
  exact full_main K (fun M => ⟨Ab.model K M⟩) (Ab.detects K)
theorem sectionsAb : Specs.GeoVolumeTwo.EtaGalSheaf.sectionsAb.{u} := by
  intro K _
  exact sections_main K (fun M => ⟨Ab.model K M⟩) (Ab.detects K)
theorem globalsAb : Specs.GeoVolumeTwo.EtaGalSheaf.globalsAb.{u} := by
  intro K _
  exact globals_main K _ (sectionsAb K )

namespace Mod
variable {R : Type u} [CommRing R]
variable (W : Action (ModuleCat.{u} R) (G K))
def space (U : (base K).Etale) : Submodule R (pts K U → W.V) where
  carrier := {s | ∀ g x, s (move K g x) = (W.ρ g).asHom (s x)}
  zero_mem' := fun g x => (map_zero (W.ρ g).asHom.hom).symm
  add_mem' := by
    intro a b ha hb g x
    exact (congrArg₂ (· + ·) (ha g x) (hb g x)).trans (map_add (W.ρ g).asHom.hom _ _).symm
  smul_mem' := fun r a ha g x => (congrArg (r • ·) (ha g x)).trans (map_smul (W.ρ g).asHom.hom r _).symm

def pre : (base K).Etaleᵒᵖ ⥤ (ModuleCat.{u} R) where
  obj U := ModuleCat.of R (space K W U.unop)
  map f := ModuleCat.ofHom {
    toFun := fun a => ⟨fun x => a.val ((pt K).fiber.map f.unop x), by
      intro g x
      dsimp only
      rw [move_map]
      exact a.property g _⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    funext x
    exact congrArg a.val (by simp)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    funext x
    exact congrArg a.val (by simp)

def sheaf : Sh K (ModuleCat.{u} R) := ⟨pre K W, by
  refine @Presheaf.isSheaf_of_isSheaf_comp _ _ _ _ _ _ _ (pre K W) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) ModuleCat.forget₂AddCommGroup_reflectsLimitOfSize ?_
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
  exact glue K (fun g => (W.ρ g).asHom) (pre K W ⋙ forget (ModuleCat.{u} R))
    (fun U a => (a : space K W U).val)
    (fun _ => Subtype.val_injective) (fun _ a => a.property)
    (fun _ s h => ⟨⟨s,h⟩,rfl⟩) (fun _ _ _ => rfl)⟩

def model : Model K (forget (ModuleCat.{u} R)) W where
  F := sheaf K W
  ev U x := ModuleCat.ofHom {
    toFun := fun a : space K W U => a.val x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  res := by
    intro U V f x
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  equiv := by
    intro U g x
    apply ConcreteCategory.hom_ext
    intro a
    exact (a : space K W U).property g x
  inj U a b h := Subtype.ext (funext h)
  sur U s h := ⟨⟨s,h⟩, fun _ => rfl⟩
  lift := by
    intro B U s hs
    refine ⟨ModuleCat.ofHom {
      toFun := fun b : B => (⟨fun x => s x b, fun g x =>
        ConcreteCategory.congr_hom (hs g x) b⟩ : space K W U)
      map_add' := fun a b => Subtype.ext (funext fun x => map_add (s x).hom a b)
      map_smul' := fun r a => Subtype.ext (funext fun x => map_smul (s x).hom r a) }, ?_⟩
    intro x
    apply ConcreteCategory.hom_ext
    intro b
    rfl

lemma detects : conservative K (ModuleCat.{u} R) := by
  intro F H a h
  apply (EtaStalk.isoModFamily _ R (fun _ : Unit => SeparableClosure K)
    (fun _ => geo K) (covers K) a).mpr
  exact fun _ => h
end Mod

theorem essentialMod : Specs.GeoVolumeTwo.EtaGalSheaf.essentialMod.{u} := by
  intro K _ R _
  exact essential_main K (fun M => ⟨Mod.model K M⟩)
theorem fullFaithMod : Specs.GeoVolumeTwo.EtaGalSheaf.fullFaithMod.{u} := by
  intro K _ R _
  exact full_main K (fun M => ⟨Mod.model K M⟩) (Mod.detects K)
theorem sectionsMod : Specs.GeoVolumeTwo.EtaGalSheaf.sectionsMod.{u} := by
  intro K _ R _
  exact sections_main K (fun M => ⟨Mod.model K M⟩) (Mod.detects K)
theorem globalsMod : Specs.GeoVolumeTwo.EtaGalSheaf.globalsMod.{u} := by
  intro K _ R _
  exact globals_main K _ (sectionsMod K R)


variable (d : rootsDescent.{u})
abbrev omega := Spec (.of (SeparableClosure K))
abbrev gmF := Gm d (base K)
def readUnit (U : (base K).Etale) (x : pts K U) :
    (gmF K d).obj.obj (op U) ⟶ AddCommGrpCat.of (Roots 0 (omega K)) :=
  AddCommGrpCat.ofHom (resRoot 0 x.left)

lemma readUnit_res {U V : (base K).Etale} (f : U ⟶ V) (x : pts K U) :
    (gmF K d).obj.map f.op ≫ readUnit K d U x =
      readUnit K d V ((pt K).fiber.map f x) := by
  apply ConcreteCategory.hom_ext
  intro a
  exact (resRoot_comp 0 x.left f.left a).symm

def evalUnit : (stalk K AddCommGrpCat).obj (gmF K d) ⟶ AddCommGrpCat.of (Roots 0 (omega K)) :=
  (pt K).presheafFiberDesc (P := (gmF K d).obj) (readUnit K d) (fun ⦃_ _⦄ f => readUnit_res K d f)

lemma evalUnit_germ (U : (base K).Etale) (x : pts K U) (a : Roots 0 U.left) :
    evalUnit K d (germ K (gmF K d) U x a) = resRoot 0 x.left a :=
  ConcreteCategory.congr_hom ((pt K).toPresheafFiber_presheafFiberDesc
    (P := (gmF K d).obj) (readUnit K d) (fun ⦃_ _⦄ f => readUnit_res K d f) U x) a

lemma evalUnit_inj : Function.Injective (evalUnit K d) := by
  intro a b
  obtain ⟨U,x,s,t,rfl,rfl⟩ := (pt K).toPresheafFiber_jointly_surjective₂
    (P := (gmF K d).obj) a b
  intro h
  change evalUnit K d (germ K (gmF K d) U x s) = evalUnit K d (germ K (gmF K d) U x t) at h
  rw [evalUnit_germ,evalUnit_germ] at h
  obtain ⟨V,f,y,rfl,_,hi,_⟩ := smallStage K U x
  apply ((pt K).toPresheafFiber_eq_iff' (P := (gmF K d).obj) U _ s t).mpr
  refine ⟨V,f,y,rfl,hi ?_⟩
  change resRoot 0 y.left (resRoot 0 f.left s) = resRoot 0 y.left (resRoot 0 f.left t)
  erw [← resRoot_comp,← resRoot_comp]
  exact h

open IntermediateField
lemma unit_stage (m : (SeparableClosure K)ˣ) :
    ∃ (U : (base K).Etale) (x : pts K U) (a : Roots 0 U.left),
      (specUnits (SeparableClosure K) (resRoot 0 x.left a)).toMul = m := by
  let L := K⟮m.val⟯
  have : FiniteDimensional K L := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral m.val)
  have he : Algebra.Etale K L := ⟨Algebra.FormallyEtale.of_isSeparable K L, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : Etale (sp K L).hom :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr he)
  let a : L := ⟨m.val,mem_adjoin_simple_self K _⟩
  have ha : a ≠ 0 := fun h => m.ne_zero (congrArg Subtype.val h)
  let b := Additive.ofMul (Units.mk0 a ha)
  refine ⟨Scheme.Etale.mk (sp K L).hom, arr L.val, (specUnits L).symm b, ?_⟩
  refine (specUnits_map L.val.toRingHom ((specUnits L).symm b)).trans ?_
  rw [AddEquiv.apply_symm_apply]
  exact Units.ext rfl

lemma evalUnit_sur : Function.Surjective (evalUnit K d) := by
  intro z
  obtain ⟨U,x,a,h⟩ := unit_stage K (specUnits (SeparableClosure K) z).toMul
  refine ⟨germ K (gmF K d) U x a, ?_⟩
  rw [evalUnit_germ]
  exact (specUnits (SeparableClosure K)).injective (Additive.toMul.injective h)

theorem unitsAb : Specs.GeoVolumeTwo.EtaGalSheaf.unitsAb.{u} := by
  intro K _ d
  let e := (AddEquiv.ofBijective (evalUnit K d).hom
    ⟨evalUnit_inj K d, evalUnit_sur K d⟩).trans (specUnits (SeparableClosure K))
  refine ⟨e,?_⟩
  intro g m
  obtain ⟨U,x,a,rfl⟩ := (pt K).toPresheafFiber_jointly_surjective (P := (gmF K d).obj) m
  have h : shift K (gmF K d) g (germ K (gmF K d) U x a) =
      germ K (gmF K d) U (move K g x) a :=
    ConcreteCategory.congr_hom (germ_shift K (gmF K d) U x g) a
  change (specUnits (SeparableClosure K) (evalUnit K d
    (shift K (gmF K d) g (germ K (gmF K d) U x a)))).toMul =
      Units.map g.toAlgHom.toMonoidHom (specUnits (SeparableClosure K)
        (evalUnit K d (germ K (gmF K d) U x a))).toMul
  erw [h,evalUnit_germ,evalUnit_germ]
  have w : resRoot 0 (move K g x).left a =
      resRoot 0 (Spec.map (CommRingCat.ofHom g.toAlgHom.toRingHom)) (resRoot 0 x.left a) :=
    resRoot_comp 0 _ x.left a
  erw [w]
  exact specUnits_map g.toAlgHom.toRingHom _
end GeoVolumeTwo.EtaGalSheaf
