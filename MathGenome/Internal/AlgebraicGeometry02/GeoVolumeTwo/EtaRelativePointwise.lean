import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaRelativePointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaRelativePull
open CategoryTheory Limits AlgebraicGeometry Opposite DerivedCategory.Plus
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity GeoVolumeTwo.FiniteSite
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
open GeoVolumeTwo.Etale.RelativePull
namespace GeoVolumeTwo.EtaRelativePointwise

section Geometry
variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} (d : Cone D)
  {T U : Scheme.{u}} (g : T ⟶ U) (V : U.Etale)
  (a : ∀ i, D.obj i ⟶ T) (m : d.pt ⟶ T)
  (w : ∀ {i j} (r : i ⟶ j), D.map r ≫ a j = a i)
  (leg : ∀ i, d.π.app i ≫ a i = m)

@[simps]
def stages : I ⥤ Scheme.{u} where
  obj i := pullback V.hom (a i ≫ g)
  map {i j} r := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ D.map r)
    (by rw [Category.assoc, ← Category.assoc (D.map r), w, pullback.condition])
  map_id i := by apply pullback.hom_ext <;> simp
  map_comp r t := by apply pullback.hom_ext <;> simp

@[simps]
def topCone : Cone (stages g V a w) where
  pt := pullback V.hom (m ≫ g)
  π.app i := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ d.π.app i)
    (by rw [Category.assoc, ← Category.assoc (d.π.app i), leg, pullback.condition])
  π.naturality i j r := by apply pullback.hom_ext <;> simp

def base : stages g V a w ⟶ (Functor.const I).obj T where
  app i := pullback.snd _ _ ≫ a i
  naturality i j r := by simp [w]

lemma affine [∀ {i j} (r : i ⟶ j), IsAffineHom (D.map r)] {i j : I} (r : i ⟶ j) :
    IsAffineHom ((stages g V a w).map r) := by
  have h : IsPullback ((stages g V a w).map r) (pullback.snd V.hom (a i ≫ g))
      (pullback.snd V.hom (a j ≫ g)) (D.map r) := by
    apply IsPullback.of_right _ (by simp) (IsPullback.of_hasPullback _ _)
    simp only [stages_map, pullback.lift_fst, ← Category.assoc (D.map r), w]
    exact IsPullback.of_hasPullback _ _
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance

def topLimit [CategoryTheory.IsConnected I] (hd : IsLimit d) :
    IsLimit (topCone d g V a m w leg) := by
  let α : stages g V a w ⟶ D :=
    { app := fun i => pullback.snd _ _, naturality := by intros; simp }
  refine isLimitOfIsPullbackOfIsConnected α _ d
    { hom := pullback.snd V.hom (m ≫ g), w := by intro i; simp [α] } (fun i => ?_) hd
  change IsPullback _ (pullback.snd V.hom (m ≫ g)) (pullback.snd V.hom (a i ≫ g)) (d.π.app i)
  apply IsPullback.of_right _ (by simp) (IsPullback.of_hasPullback _ _)
  simp only [topCone_π_app, pullback.lift_fst, ← Category.assoc (d.π.app i), leg]
  exact IsPullback.of_hasPullback _ _
end Geometry
open ETA01 EtaFiniteSite
variable {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
  (P : Pull AddCommGrpCat.{u} c) {T U X Y Z : Scheme.{u}} (F : AbSheaf T) (n : ℕ)

abbrev K (a : X ⟶ T) := (inverseImage AddCommGrpCat.{u} a).obj F
abbrev τ {a : X ⟶ T} {b : Y ⟶ T} {p : Y ⟶ X} (h : b = p ≫ a) :=
  ETA01.tr (d := c) s.adj F h

lemma transposed_iso {a : X ⟶ T} {b : Y ⟶ T} {p : Y ⟶ X} (h : b = p ≫ a) :
    IsIso (((s.adj p).homEquiv _ _).symm (τ s F h)) := by
  apply isIso_of_coyoneda_map_bijective
  intro H
  let E := ((s.adj b).homEquiv F H).trans
    ((ETA01.transport (d := c) s.adj F h H).symm.trans ((s.adj p).homEquiv _ _).symm)
  suffices (fun x : K F b ⟶ H => ((s.adj p).homEquiv _ _).symm (τ s F h) ≫ x) = E by
    rw [this]
    exact E.bijective
  funext x
  rw [← Adjunction.homEquiv_naturality_right_symm]
  apply congrArg ((s.adj p).homEquiv _ _).symm
  apply (ETA01.transport (d := c) s.adj F h H).injective
  rw [Equiv.apply_symm_apply, transport_eq, Adjunction.homEquiv_unit]
  unfold EtaFiniteSite.push
  rw [Functor.map_comp, Category.assoc, ← Functor.comp_map, NatTrans.naturality,
    ← Category.assoc, ← Category.assoc, Category.assoc ((s.adj a).unit.app F)]
  exact congrArg (· ≫ (direct AddCommGrpCat.{u} c b).map x) (tr_eq (d := c) s.adj F h)

abbrev diagonal (a : X ⟶ T) (V : X.Etale) :=
  along P (τ s F (show V.hom ≫ a = V.hom ≫ a from rfl)) V (EtaSlice.diagObj V) n

lemma diagonal_iso (a : X ⟶ T) (V : X.Etale) : IsIso (diagonal s P F n a V) := by
  let t := τ s F (show V.hom ≫ a = V.hom ≫ a from rfl)
  let z := ((s.adj V.hom).homEquiv _ _).symm t
  have hz : IsIso z := transposed_iso s F rfl
  have hd := diag_iso s P V (K F a) n
  have eq : diagonal s P F n a V = ETA01.diag s P V (K F a) n ≫
      ((classes AddCommGrpCat.{u} V.left n).map z).app (op (identityObject _)) := by
    have ht : 𝟙 _ ≫ t = (s.adj V.hom).unit.app (K F a) ≫
        (direct AddCommGrpCat.{u} c V.hom).map z := by
      rw [Category.id_comp]
      exact ((s.adj V.hom).homEquiv _ _).apply_symm_apply t |>.symm
    have he := P.natural _ _ _ _ ht n
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at he
    have e := NatTrans.congr_app he (op V)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at e
    unfold diagonal ETA01.diag along
    erw [e, Category.assoc, ← NatTrans.naturality, ← Category.assoc]
  rw [eq]
  infer_instance

lemma square {a : X ⟶ T} {b : Y ⟶ T} {p : Y ⟶ X} (h : b = p ≫ a)
    {V : X.Etale} {W : Y.Etale} (e : W ⟶ (change p).obj V)
    (q : W.left ⟶ V.left) (hq : e.left ≫ pullback.fst V.hom p = q)
    (w : W.hom ≫ b = q ≫ V.hom ≫ a) :
    along P (τ s F h) V e n ≫ diagonal s P F n b W =
      diagonal s P F n a V ≫ along P (τ s F w) _ (overIdentity q).inv n := by
  let r := W.hom ≫ p
  have hr : r = q ≫ V.hom := by
    rw [← hq, Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ p) e.w).symm
  let k : identityObject W.left ⟶ (change r).obj V :=
    MorphismProperty.Over.homMk (pullback.lift q (𝟙 _) (by rw [Category.id_comp, ← hr]))
      (pullback.lift_snd ..)
  have hk : k.left ≫ pullback.fst V.hom r = q := pullback.lift_fst ..
  have ks : k.left ≫ pullback.snd V.hom r = 𝟙 _ := k.w
  have h₁ : k ≫ (EtaFiniteSite.cmp (show r = W.hom ≫ p from rfl)).app V =
      EtaSlice.diagObj W ≫ (change W.hom).map e := by
    apply MorphismProperty.Over.Hom.ext
    change k.left ≫ _ = (EtaSlice.diagObj W).left ≫ _
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [EtaFiniteSite.cmp,change,EtaSlice.diagObj,hq,hk,r]
      · have ew : e.left ≫ pullback.snd V.hom p = W.hom := e.w
        simp [EtaFiniteSite.cmp,change,EtaSlice.diagObj,ew,r]
        erw [← Category.assoc,ks,Category.id_comp]
    · simp [EtaFiniteSite.cmp,change,EtaSlice.diagObj,r,ks]
  have h₂ : k ≫ (EtaFiniteSite.cmp hr).app V =
      (overIdentity q).inv ≫ (change q).map (EtaSlice.diagObj V) := by
    apply MorphismProperty.Over.Hom.ext
    change k.left ≫ _ = (overIdentity q).inv.left ≫ _
    have os : (overIdentity q).inv.left ≫ pullback.snd (𝟙 V.left) q = 𝟙 _ :=
      (overIdentity q).inv.w
    have ofst : (overIdentity q).inv.left ≫ pullback.fst (𝟙 V.left) q = q := by
      rw [← Category.comp_id (pullback.fst ..), pullback.condition, ← Category.assoc, os]
      exact Category.id_comp q
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [EtaFiniteSite.cmp,change,EtaSlice.diagObj,hk,ofst]
      erw [← Category.assoc,ks,Category.id_comp]
    · simp [EtaFiniteSite.cmp,change,EtaSlice.diagObj,os,ks]
  unfold diagonal τ
  rw [← along_comp P e _ k _ h₁, ← along_comp P (EtaSlice.diagObj V) _ k hr h₂,
    ← tr_comp (d := c) s.adj F h rfl (show r = W.hom ≫ p from rfl),
    ← tr_comp (d := c) s.adj F rfl w hr]

lemma transportUniversal {I : Type u} [Category.{u} I]
    {A B : I → AddCommGrpCat.{u}} {L M : AddCommGrpCat.{u}}
    {f : ∀ {i j}, (j ⟶ i) → (A i ⟶ A j)} {l : ∀ i, A i ⟶ L}
    {g : ∀ {i j}, (j ⟶ i) → (B i ⟶ B j)} {m : ∀ i, B i ⟶ M}
    (h : Universal B (@g) m) (e : ∀ i, A i ⟶ B i) (z : L ⟶ M)
    [∀ i, IsIso (e i)] [IsIso z]
    (he : ∀ {i j} (r : j ⟶ i), f r ≫ e j = e i ≫ g r)
    (hz : ∀ i, l i ≫ z = e i ≫ m i) : Universal A (@f) l := by
  refine ⟨fun i => ?_, fun r t => ?_, fun r => ?_, ?_⟩
  · rw [← cancel_mono (e i), he, h.1, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (e _), he, h.2.1, Category.assoc, he, ← Category.assoc (f r), he, Category.assoc]
  · rw [← cancel_mono z, Category.assoc, hz, ← Category.assoc, he, Category.assoc, h.2.2.1, hz]
  intro C b hb
  obtain ⟨a,ha,hu⟩ := h.2.2.2 C (fun i => inv (e i) ≫ b i) (by
    intro i j r
    rw [← cancel_epi (e i), ← Category.assoc, ← he, Category.assoc,
      IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc, hb])
  refine ⟨z ≫ a, fun i => ?_, fun y hy => ?_⟩
  · rw [← Category.assoc, hz, Category.assoc, ha, IsIso.hom_inv_id_assoc]
  · have eq : inv z ≫ y = a := hu _ (by
      intro i
      rw [← cancel_epi (e i), ← Category.assoc, ← hz, Category.assoc,
        IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc, hy])
    rw [← eq, IsIso.hom_inv_id_assoc]

abbrev value (g : T ⟶ U) (a : X ⟶ T) :=
  (relative AddCommGrpCat.{u} (a ≫ g) n).obj (K F a)

abbrev step (g : T ⟶ U) {a : X ⟶ T} {b : Y ⟶ T} {p : Y ⟶ X} (h : b = p ≫ a) :=
  classTransition P (a ≫ g) p (b ≫ g) (by rw [h,Category.assoc]) (τ s F h) n

lemma step_diag (g : T ⟶ U) (V : U.Etale)
    {a : X ⟶ T} {b : Y ⟶ T} {p : Y ⟶ X} (h : b = p ≫ a)
    (q : pullback V.hom (b ≫ g) ⟶ pullback V.hom (a ≫ g))
    (qf : q ≫ pullback.fst _ _ = pullback.fst _ _)
    (qs : q ≫ pullback.snd _ _ = pullback.snd _ _ ≫ p)
    (w : pullback.snd V.hom (b ≫ g) ≫ b = q ≫ pullback.snd V.hom (a ≫ g) ≫ a) :
    (step s P F n g h).app (op V) ≫ diagonal s P F n b ((change (b ≫ g)).obj V) =
      diagonal s P F n a ((change (a ≫ g)).obj V) ≫
        along P (τ s F w) _ (overIdentity q).inv n := by
  let H : b ≫ g = p ≫ a ≫ g := by rw [h,Category.assoc]
  have eq : ((cmp H).app V).left ≫ pullback.fst (pullback.snd V.hom (a ≫ g)) p = q := by
    rw [cmp_projection]
    apply pullback.hom_ext
    · rw [pullback.lift_fst,qf]
    · rw [pullback.lift_snd,qs]
  exact square s P F n h ((cmp H).app V) q eq w

lemma pointwise (hp : globalContinuity P) (g : T ⟶ U) [QuasiCompact g] [QuasiSeparated g]
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≥ ·)]
    (D : I ⥤ Scheme.{u}) [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    (d : Cone D) (hd : IsLimit d) (a : ∀ i, D.obj i ⟶ T)
    [∀ i, QuasiCompact (a i)] [∀ i, QuasiSeparated (a i)] (m : d.pt ⟶ T)
    (w : ∀ {i j} (r : i ⟶ j), D.map r ≫ a j = a i)
    (leg : ∀ i, d.π.app i ≫ a i = m)
    (V : U.Etale) [CompactSpace V.left] [QuasiSeparatedSpace V.left] :
    Universal (J := I) (fun i => (value F n g (a i)).obj (op V))
      (fun {_ _} r => (step s P F n g (w r).symm).app (op V))
      (fun i => (step s P F n g (leg i).symm).app (op V)) := by
  have := IsCofiltered.isConnected I
  let E := stages g V a w
  let t := topCone d g V a m w leg
  let b := base g V a w
  let z := pullback.snd V.hom (m ≫ g) ≫ m
  have hz (i : I) : z = t.π.app i ≫ b.app i := by
    simp [z,t,b,base,leg]
  have : ∀ {i j : I} (r : i ⟶ j), IsAffineHom (E.map r) := fun r => affine g V a w r
  have : CompactSpace ((𝟭 Scheme.{u}).obj V.left) := inferInstanceAs (CompactSpace V.left)
  have : QuasiSeparatedSpace ((𝟭 Scheme.{u}).obj V.left) := inferInstanceAs (QuasiSeparatedSpace V.left)
  have : ∀ i, CompactSpace (E.obj i) := fun i =>
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst V.hom (a i ≫ g))
  have : ∀ i, QuasiSeparatedSpace (E.obj i) := fun i =>
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst V.hom (a i ≫ g))
  have H := hp E t (topLimit d g V a m w leg hd) _ _ _
    (coeffColimit (d := c) s.adj F E b t z hz) n
  have (i : I) := diagonal_iso s P F n (a i) ((change (a i ≫ g)).obj V)
  have := diagonal_iso s P F n m ((change (m ≫ g)).obj V)
  refine transportUniversal H (fun i => diagonal s P F n (a i) ((change (a i ≫ g)).obj V))
    (diagonal s P F n m ((change (m ≫ g)).obj V)) ?_ ?_
  · intro i j r
    exact step_diag s P F n g V (w r).symm (E.map r)
      (pullback.lift_fst ..) (pullback.lift_snd ..) (base_eq E b r)
  · intro i
    exact step_diag s P F n g V (leg i).symm (t.π.app i)
      (pullback.lift_fst ..) (pullback.lift_snd ..) (hz i)

theorem result : Specs.GeoVolumeTwo.EtaRelativePointwise.result.{u} := by
  intro c s n T U g _ _ F I _ _ _ D _ d hd a _ _ m w leg P hp
  refine ⟨fun {_ _} r => τ s F (w r).symm, fun i => τ s F (leg i).symm,
    fun r => ETA01.tr_eq (d := c) s.adj F (w r).symm,
    fun i => ETA01.tr_eq (d := c) s.adj F (leg i).symm, ?_⟩
  intro V _ _
  exact pointwise s P F n hp g D d hd a m w leg V

end GeoVolumeTwo.EtaRelativePointwise
