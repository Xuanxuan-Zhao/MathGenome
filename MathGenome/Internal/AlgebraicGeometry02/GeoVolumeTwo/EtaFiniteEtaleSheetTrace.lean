import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFiniteEtaleSheetTrace
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLocSys

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFiniteEtaleSheetTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X : Scheme.{u}} (V : X.Etale) {T W : X.Etale} {d : ℕ}
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

variable {V}

def onFiber (g : T ⟶ V) (t : Point T.left Ω) : Lifts V.hom (t ≫ T.hom) :=
  ⟨t ≫ g.left, by rw [Category.assoc, MorphismProperty.Over.w]⟩

/-- A labelling on T must enumerate the lifts at every geometric point of T. -/
structure Sheets (V T : X.Etale) (d : ℕ) where
  g : Fin d → (T ⟶ V)
  bij : ∀ {K : Type u} [Field K] [IsSepClosed K] (t : Point T.left K),
    Function.Bijective (fun a => onFiber (g a) t)

def Sheets.pull (b : Sheets V T d) (f : W ⟶ T) : Sheets V W d where
  g a := f ≫ b.g a
  bij := by
    intro K _ _ t
    have h := b.bij (t ≫ f.left)
    constructor
    · intro a a' e
      apply h.1
      apply Subtype.ext
      change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
      rw [Category.assoc,Category.assoc]
      exact congrArg Subtype.val e
    · rintro ⟨z,hz⟩
      obtain ⟨a,ha⟩ := h.2 ⟨z,by rw [Category.assoc,MorphismProperty.Over.w,hz]⟩
      exact ⟨a,Subtype.ext ((Category.assoc ..).symm.trans (congrArg Subtype.val ha))⟩

/-- Shrink the common neighbourhood until the sections are disjoint and exhaustive. -/
lemma chartAt (hv : IsFinite V.hom) (s : Point X Ω) :
    ∃ T : X.Etale, s default ∈ Set.range T.hom ∧
      Nonempty (Sheets V T (Nat.card (Lifts V.hom s))) := by
  classical
  have := EtaLocSys.finiteLifts V hv s
  obtain ⟨U,u,hu,i,w,inj,sur⟩ := EtaLocSys.splitAtPoint V hv s
  let p := pullback.snd V.hom U.hom
  let q := pullback.fst V.hom U.hom
  obtain ⟨O,ho,c,j⟩ := EtaLocSys.shrinkSheets p u i w inj sur
  let T := Scheme.Etale.mk (O.ι ≫ U.hom)
  let e := (Finite.equivFin (Lifts V.hom s)).symm
  let g (a) : T ⟶ V := MorphismProperty.Over.homMk (O.ι ≫ i (e a) ≫ q) (by
    rw [Category.assoc,Category.assoc,show q ≫ V.hom = p ≫ U.hom from pullback.condition,
      ← Category.assoc (i _),w,Category.id_comp]; rfl)
  refine ⟨T,⟨⟨u,ho⟩,hu⟩,⟨⟨g,?_⟩⟩⟩
  intro K _ _ t
  let l := t ≫ O.ι
  have fac (a) : (onFiber (g a) t).val = (l ≫ i (e a)) ≫ q := by
    change t ≫ O.ι ≫ i _ ≫ q = _
    simp [l]
  have wp (a) : (l ≫ i a) ≫ p = l := by rw [Category.assoc,w]; exact Category.comp_id l
  constructor
  · intro a b h
    have eq : l ≫ i (e a) = l ≫ i (e b) :=
      pullback.hom_ext ((fac a).symm.trans ((congrArg Subtype.val h).trans (fac b)))
        ((wp _).trans (wp _).symm)
    exact e.injective (j (l default) (t default).property (congrArg (fun f => f default) eq))
  · rintro ⟨z,hz⟩
    let m := pullback.lift z l (show z ≫ V.hom = l ≫ U.hom by rw [hz]; exact (Category.assoc ..).symm)
    have mp : m ≫ p = l := pullback.lift_snd ..
    obtain ⟨a,ha⟩ := c (m default) (by rw [← Scheme.Hom.comp_apply,mp]; exact (t default).property)
    have hm := EtaLocSys.sectionThrough p (i a) (w a) m (by
      rintro _ ⟨b,rfl⟩
      obtain rfl := Subsingleton.elim b default
      exact ⟨_,ha⟩)
    rw [← Category.assoc,mp] at hm
    refine ⟨e.symm a,Subtype.ext ((fac _).trans ?_)⟩
    rw [e.apply_symm_apply,hm]
    exact pullback.lift_fst ..

lemma Sheets.card (b : Sheets V T d) (s : Point X Ω) (hs : s default ∈ Set.range T.hom) :
    Nat.card (Lifts V.hom s) = d := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨t,rfl,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed T.hom s z hz
  rw [← Nat.card_congr (Equiv.ofBijective _ (b.bij t)), Nat.card_fin]

def geometric (X : Scheme.{u}) (x : X) : Point X (SeparableClosure (X.residueField x)) :=
  (Scheme.SpecToEquivOfField _ X).symm
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩

@[simp] lemma geometric_apply (x : X) : geometric X x default = x := by simp [geometric]

def degree (V : X.Etale) (x : X) := Nat.card (Lifts V.hom (geometric X x))

lemma degree_eq [ConnectedSpace X] (hv : IsFinite V.hom) (s : Point X Ω) (x : X) :
    degree V x = Nat.card (Lifts V.hom s) := by
  have h : IsLocallyConstant (degree V) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro y
    obtain ⟨T,ht,⟨b⟩⟩ := chartAt hv (geometric X y)
    refine ⟨_, T.hom.isOpenMap.isOpen_range, by simpa using ht, fun z hz => ?_⟩
    exact b.card _ (by simpa using hz)
  obtain ⟨T,ht,⟨b⟩⟩ := chartAt hv s
  exact (h.apply_eq_of_preconnectedSpace x (s default)).trans
    (b.card (geometric X _) (by simpa using ht))

lemma localSheets [ConnectedSpace X] (hv : IsFinite V.hom) (s : Point X Ω)
    (T : X.Etale) (z : T.left) :
    ∃ (W : X.Etale) (f : W ⟶ T), z ∈ Set.range f.left ∧
      Nonempty (Sheets V W (Nat.card (Lifts V.hom s))) := by
  let t := geometric T.left z
  let y := T.hom z
  obtain ⟨U,hu,b⟩ := chartAt hv (geometric X y)
  change Nonempty (Sheets V U (degree V y)) at b
  rw [degree_eq hv s] at b
  obtain ⟨b⟩ := b
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv',_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom (t ≫ T.hom) u
    (by simpa [t,y] using hu)
  let H := Scheme.Etale.forget X ⋙ coyoneda.obj (op (Over.mk (t ≫ T.hom)))
  let i := H.elementsMk T (Over.homMk t rfl)
  let j := H.elementsMk U (Over.homMk v hv')
  let k := IsCofiltered.min i j
  let f : k ⟶ i := IsCofiltered.minToLeft i j
  refine ⟨k.obj,f.1,⟨(show Point k.obj.left (SeparableClosure (T.left.residueField z)) from k.val.left) default,?_⟩,⟨b.pull (IsCofiltered.minToRight i j).1⟩⟩
  have h : k.val.left ≫ f.1.left = t := congrArg (fun l => l.left) f.map_val
  rw [← Scheme.Hom.comp_apply,h]
  exact geometric_apply z

/-- The permutation matching two labellings at a geometric point works on some
étale neighbourhood. Cofilteredness equalizes all finitely many pairs there. -/
lemma agree (b b' : Sheets V T d) (z : T.left) :
    ∃ (W : X.Etale) (f : W ⟶ T), z ∈ Set.range f.left ∧
      ∃ e : Equiv.Perm (Fin d), ∀ a, f ≫ b.g a = f ≫ b'.g (e a) := by
  let t := geometric T.left z
  let e := (Equiv.ofBijective _ (b.bij t)).trans (Equiv.ofBijective _ (b'.bij t)).symm
  have he (a) : onFiber (b'.g (e a)) t = onFiber (b.g a) t :=
    (Equiv.ofBijective _ (b'.bij t)).apply_symm_apply _
  let H := Scheme.Etale.forget X ⋙ coyoneda.obj (op (Over.mk (t ≫ T.hom)))
  let i := H.elementsMk T (Over.homMk t rfl)
  let j (a) := H.elementsMk V (Over.homMk _ (onFiber (b.g a) t).property)
  let m (a) : i ⟶ j a := ⟨b.g a, rfl⟩
  let n (a) : i ⟶ j a := ⟨b'.g (e a), Over.OverMorphism.ext (congrArg Subtype.val (he a))⟩
  obtain ⟨k,f,g,h⟩ := IsCofiltered.wideCospan (fun a => IsCofiltered.eqHom (m a) (n a))
  refine ⟨k.obj,f.1,⟨(show Point k.obj.left (SeparableClosure (T.left.residueField z)) from k.val.left) default,?_⟩,e,fun a => ?_⟩
  · have w : k.val.left ≫ f.1.left = t := congrArg (fun l => l.left) f.map_val
    rw [← Scheme.Hom.comp_apply,w]
    exact geometric_apply z
  · have w : f ≫ m a = f ≫ n a := by
      rw [← h a,Category.assoc,Category.assoc,IsCofiltered.eq_condition]
    exact congrArg (fun l => l.1) w

open Preadditive

section Glue
variable {F L : AbSheaf X}
  (ev : ∀ {T : X.Etale}, (T ⟶ V) → (F.obj.obj (op T) ⟶ L.obj.obj (op T)))
  (nat : ∀ {T W : X.Etale} (f : W ⟶ T) (g : T ⟶ V),
    ev g ≫ L.obj.map f.op = F.obj.map f.op ≫ ev (f ≫ g))

def total (b : Sheets V T d) : F.obj.obj (op T) ⟶ L.obj.obj (op T) :=
  ∑ a, ev (b.g a)

include nat in
lemma total_pull (b : Sheets V T d) (f : W ⟶ T) :
    total ev b ≫ L.obj.map f.op = F.obj.map f.op ≫ total ev (b.pull f) := by
  unfold total
  rw [sum_comp,comp_sum]
  exact Finset.sum_congr rfl fun a _ => nat _ _

include nat in
lemma total_eq (b b' : Sheets V T d) : total ev b = total ev b' := by
  choose W f h r using agree b b'
  apply L.property.hom_ext_ofArrows f ((Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    (Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ⟨z,h z⟩))
  intro z
  rw [total_pull ev nat,total_pull ev nat]
  obtain ⟨e,he⟩ := r z
  congr 1
  exact Fintype.sum_equiv e _ _ fun a => congrArg ev (he a)

structure Patch (V T : X.Etale) (d : ℕ) where
  W : X.Etale
  f : W ⟶ T
  b : Sheets V W d

variable (cov : ∀ (T : X.Etale) (z : T.left), ∃ (W : X.Etale) (f : W ⟶ T),
  z ∈ Set.range f.left ∧ Nonempty (Sheets V W d))

include cov in
lemma covers (T : X.Etale) :
    Sieve.ofArrows _ (fun i : Patch V T d => i.f) ∈ X.smallEtaleTopology T := by
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨W,f,h,⟨b⟩⟩ := cov T z
  exact Set.mem_iUnion.mpr ⟨⟨W,f,b⟩,h⟩

include cov nat in
lemma glue (T : X.Etale) :
    ∃ t : F.obj.obj (op T) ⟶ L.obj.obj (op T),
      ∀ i : Patch V T d, t ≫ L.obj.map i.f.op = F.obj.map i.f.op ≫ total ev i.b := by
  apply ExistsUnique.exists
  apply L.property.existsUnique_amalgamation_ofArrows _ (covers cov T)
  intro W i j f g h
  rw [Category.assoc,Category.assoc,total_pull ev nat,total_pull ev nat,
    ← Category.assoc, ← Category.assoc, ← F.obj.map_comp, ← F.obj.map_comp,
    ← op_comp, ← op_comp, h, total_eq ev nat (i.b.pull f) (j.b.pull g)]

include cov nat in
/-- Glue the sums as morphisms of abelian groups and test naturality and the
unit identity on the same covering families. -/
lemma assemble (η : L ⟶ F)
    (diag : ∀ {T : X.Etale} (g : T ⟶ V), η.hom.app (op T) ≫ ev g = 𝟙 _) :
    ∃ tr : F ⟶ L, η ≫ tr = d • 𝟙 L := by
  choose t ht using glue ev nat cov
  have natural {T W : X.Etale} (f : W ⟶ T) :
      F.obj.map f.op ≫ t W = t T ≫ L.obj.map f.op := by
    apply L.property.hom_ext_ofArrows _ (covers cov W)
    intro i
    rw [Category.assoc,ht,← Category.assoc,← F.obj.map_comp,← op_comp,
      Category.assoc,← L.obj.map_comp,← op_comp]
    exact (ht T ⟨i.W,i.f ≫ f,i.b⟩).symm
  refine ⟨⟨⟨fun T => t T.unop, fun _ _ f => natural f.unop⟩⟩,?_⟩
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  change η.hom.app T ≫ t T.unop = d • 𝟙 _
  apply L.property.hom_ext_ofArrows _ (covers cov T.unop)
  intro i
  rw [Category.assoc,ht,← Category.assoc,← η.hom.naturality,Category.assoc]
  unfold total
  simp only [comp_sum,diag,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    comp_nsmul,nsmul_comp,Category.id_comp,Category.comp_id]

end Glue

section Evaluation

variable (V : X.Etale)
abbrev product := change V.hom ⋙ post V.hom

variable {V}
/-- A sheet determines a section of the projection from the fibre product. -/
def graph (g : T ⟶ V) : T ⟶ (product V).obj T :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 _) g.left (by
    rw [Category.id_comp,MorphismProperty.Over.w])) (by
      change _ ≫ pullback.snd T.hom V.hom ≫ V.hom = T.hom
      rw [← Category.assoc,pullback.lift_snd,MorphismProperty.Over.w])

lemma graph_natural (f : W ⟶ T) (g : T ⟶ V) :
    f ≫ graph g = graph (f ≫ g) ≫ (product V).map f := by
  apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
  change f.left ≫ pullback.lift (𝟙 _) g.left _ =
    pullback.lift (𝟙 _) (f.left ≫ g.left) _ ≫
      pullback.lift (pullback.fst W.hom V.hom ≫ f.left) (pullback.snd W.hom V.hom) _
  apply pullback.hom_ext <;> simp

lemma graph_section (g : T ⟶ V) :
    graph g ≫ (EtaSlice.siteAdj V.hom).counit.app T = 𝟙 _ := by
  apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
  change pullback.lift (𝟙 _) g.left _ ≫ pullback.fst T.hom V.hom = 𝟙 _
  exact pullback.lift_fst ..

variable (c : continuousChange.{u}) (L : AbSheaf X)

abbrev pushed (V : X.Etale) :=
  (direct AddCommGrpCat.{u} c V.hom).obj
    ((restrict AddCommGrpCat.{u} EtaImages.continuity.2 V.hom).obj L)

def evalSheet (g : T ⟶ V) : (pushed c L V).obj.obj (op T) ⟶ L.obj.obj (op T) :=
  L.obj.map (graph g).op

lemma eval_natural (f : W ⟶ T) (g : T ⟶ V) :
    evalSheet c L g ≫ L.obj.map f.op = (pushed c L V).obj.map f.op ≫ evalSheet c L (f ≫ g) := by
  change L.obj.map _ ≫ L.obj.map _ = L.obj.map ((product V).map f).op ≫ L.obj.map _
  rw [← L.obj.map_comp,← L.obj.map_comp,← op_comp,← op_comp,graph_natural]

lemma eval_diag (g : T ⟶ V) :
    ((EtaSlice.resAdj AddCommGrpCat.{u} c V.hom).unit.app L).hom.app (op T) ≫
      evalSheet c L g = 𝟙 _ := by
  change (𝟙 _ ≫ L.obj.map ((EtaSlice.siteAdj V.hom).counit.app T).op ≫ 𝟙 _) ≫
    L.obj.map (graph g).op = _
  rw [Category.id_comp,Category.comp_id,← L.obj.map_comp,← op_comp,graph_section,op_id]
  exact L.obj.map_id (op T)

end Evaluation

/-- Transport the sheet sum along uniqueness of the left adjoint, preserving the unit. -/
theorem trace : Specs.GeoVolumeTwo.EtaFiniteEtaleSheetTrace.trace.{u} := by
  intro k _ _ U p _ _ _ l _ L _ _ Ω _ _ x Y _ r hr he c s
  let V := Scheme.Etale.mk r
  let a := EtaSlice.resAdj AddCommGrpCat.{u} c r
  obtain ⟨tr,htr⟩ := assemble (V := V) (evalSheet c L) (eval_natural c L)
    (localSheets (V := V) hr x) (a.unit.app L) (eval_diag c L)
  refine ⟨(direct AddCommGrpCat.{u} c r).map
    (((s.adj r).leftAdjointUniq a).hom.app L) ≫ tr,?_⟩
  rw [← Category.assoc,(s.adj r).unit_leftAdjointUniq_hom_app]
  exact htr

end GeoVolumeTwo.EtaFiniteEtaleSheetTrace
