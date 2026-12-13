import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ClosedCoinduction
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Scheme.Modules
open scoped AlgebraicGeometry
universe u
noncomputable section
namespace GeoVolumeTwo.ClosedCoinduction
set_option backward.isDefEq.respectTransparency false
variable {Z X : Scheme.{u}} {i : Z ⟶ X} {M : X.Modules}
variable {P : X.Opens → Prop}

abbrev val (s : ↥(maps i M P)) (V : X.Opens) (h : P V) := s.val V ⟨h⟩

lemma ext {s t : ↥(maps i M P)} (e : ∀ V h a, val s V h a = val t V h a) : s = t := by
  apply Subtype.ext
  funext V h a
  exact e V h.down a

lemma compat (s : ↥(maps i M P)) {V W : X.Opens} (h : P V) (k : P W)
    (e : W ≤ V) (a : Γ(Z, i ⁻¹ᵁ V)) :
    rest M e (val s V h a) = val s W k (res (pre i e) a) := s.property.2.2 V _ W _ e a

lemma rc {Y : Scheme.{u}} {U V W : Y.Opens} (e : V ≤ U) (d : W ≤ V) (a : Γ(Y,U)) :
    res d (res e a) = res (d.trans e) a := by
  unfold res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl
lemma mc {Y : Scheme.{u}} (N : Y.Modules) {U V W : Y.Opens} (e : V ≤ U) (d : W ≤ V)
    (a : Γ(N,U)) : rest N d (rest N e a) = rest N (d.trans e) a := by
  unfold rest
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

variable (i M)
abbrev Sec (W : Z.Opens) := ↥(maps i M (fun V => i ⁻¹ᵁ V ≤ W))
variable {i M} {W T : Z.Opens}

def scale (b : Γ(Z,W)) (s : Sec i M W) : Sec i M W :=
  ⟨fun V h a => val s V h.down (a * res h.down b), by
    refine ⟨?_, ?_, ?_⟩
    · intro V h a c
      dsimp only
      rw [add_mul]
      exact s.property.1 V _ _ _
    · intro V h r a
      dsimp only
      rw [mul_assoc]
      exact s.property.2.1 V _ _ _
    · intro V h U k e a
      dsimp only
      rw [compat s h.down k.down e, map_mul, rc]⟩

instance secModule : Module Γ(Z,W) (Sec i M W) where
  smul := scale
  one_smul s := ext fun V h a => by
    change val s V h (a * res h 1) = _
    rw [map_one,mul_one]
  mul_smul b c s := ext fun V h a => by
    change val s V h (a * res h (b*c)) = val s V h (a * res h b * res h c)
    rw [map_mul,mul_assoc]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul b c s := ext fun V h a => by
    change val s V h (a * res h (b+c)) = val s V h (a * res h b) + val s V h (a * res h c)
    rw [map_add,mul_add]
    exact s.property.1 _ _ _ _
  zero_smul s := ext fun V h a => by
    change val s V h (a * res h 0) = 0
    rw [map_zero,mul_zero]
    have H := s.property.2.1 V ⟨h⟩ 0 a
    simpa [val] using H

def cut (e : T ≤ W) : Sec i M W →+ Sec i M T where
  toFun s := ⟨fun V h => val s V (h.down.trans e),
    fun V _h => s.property.1 V _, fun V _h => s.property.2.1 V _,
    fun V _h U _k => s.property.2.2 V _ U _⟩
  map_add' _ _ := rfl
  map_zero' := rfl

variable (i M)
def pres : TopCat.Presheaf Ab Z where
  obj W := AddCommGrpCat.of (Sec i M W.unop)
  map e := AddCommGrpCat.ofHom (cut e.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

def pm : PresheafOfModules.{u} Z.ringCatSheaf.obj :=
  letI : ∀ W, Module (Z.ringCatSheaf.obj.obj W) ((pres i M).obj W) :=
    fun W => secModule (i := i) (M := M) (W := W.unop)
  PresheafOfModules.ofPresheaf (pres i M) (fun {U V} e b s =>
    ext fun D h a => by
      change val (show Sec i M U.unop from s) D (h.trans e.unop.le)
        (a * res (h.trans e.unop.le) b) = val _ D _ (a * res h (res e.unop.le b))
      rw [rc])

variable {i M}

lemma zeroAway (s : ↥(maps i M P)) {V : X.Opens} (h : P V) (e : i ⁻¹ᵁ V ≤ ⊥)
    (a : Γ(Z,i ⁻¹ᵁ V)) : val s V h a = 0 := by
  have eq : i.app V 0 * a = a := by
    apply Z.sheaf.eq_of_locally_eq' (fun _ : Empty => ⊥) (i ⁻¹ᵁ V)
      (fun j => j.elim) (e.trans bot_le) _ _ (fun j => j.elim)
  have H := s.property.2.1 V ⟨h⟩ 0 a
  rw [eq,zero_smul] at H
  exact H

section Glue
variable {J : Type*} (Q : J → X.Opens → Prop)
  (down : ∀ j {V D : X.Opens}, D ≤ V → Q j V → Q j D)
  (cov : ∀ V, P V → ∀ x ∈ V, ∃ j D, D ≤ V ∧ Q j D ∧ x ∈ D)
  (s : ∀ j, ↥(maps i M (Q j)))
  (agree : ∀ j k V h g a, val (s j) V h a = val (s k) V g a)

abbrev Pieces (V : X.Opens) := Σ j, {D : X.Opens // D ≤ V ∧ Q j D}
abbrev piece (V : X.Opens) (p : Pieces Q V) := p.2.val

include cov in
lemma covers (V : X.Opens) (hv : P V) : V ≤ iSup (piece Q V) := by
  intro x hx
  obtain ⟨j,D,e,h,g⟩ := cov V hv x hx
  exact Opens.mem_iSup.mpr ⟨⟨j,D,e,h⟩,g⟩

include cov in
lemma localEq (V : X.Opens) (hv : P V) (a b : Γ(M,V))
    (e : ∀ j D (d : D ≤ V), Q j D → rest M d a = rest M d b) : a = b :=
  (show TopCat.Sheaf Ab X from ⟨M.presheaf,M.isSheaf⟩).eq_of_locally_eq'
    (piece Q V) V (fun p => homOfLE p.2.property.1) (covers Q cov V hv)
    a b (fun p => e p.1 _ _ p.2.property.2)

include cov agree down in
lemma glueValue (V : X.Opens) (hv : P V) (a : Γ(Z,i ⁻¹ᵁ V)) :
    ∃ b : Γ(M,V), ∀ j D (d : D ≤ V) (h : Q j D),
      rest M d b = val (s j) D h (res (pre i d) a) := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  let t := fun p : Pieces Q V => val (s p.1) _ p.2.property.2 (res (pre i p.2.property.1) a)
  have c : TopCat.Presheaf.IsCompatible F.obj (piece Q V) t := by
    intro p q
    change rest M (inf_le_left : piece Q V p ⊓ piece Q V q ≤ _) (t p) =
      rest M (inf_le_right : piece Q V p ⊓ piece Q V q ≤ _) (t q)
    unfold t
    rw [compat _ _ (down _ inf_le_left p.2.property.2),
      compat _ _ (down _ inf_le_right q.2.property.2),rc,rc]
    exact agree _ _ _ _ _ _
  obtain ⟨b,hb,-⟩ := F.existsUnique_gluing' (piece Q V) V
    (fun p => homOfLE p.2.property.1) (covers Q cov V hv) t c
  exact ⟨b,fun j D d h => hb ⟨j,D,d,h⟩⟩

include cov agree down in
lemma glueMaps (sub : ∀ j V, Q j V → P V) :
    ∃! t : ↥(maps i M P), ∀ j V h a, val t V (sub j V h) a = val (s j) V h a := by
  choose b hb using glueValue Q down cov s agree
  have mem : (fun V (h : PLift (P V)) => b V h.down) ∈ maps i M P := by
    refine ⟨?_,?_,?_⟩
    · intro V h a c
      apply localEq Q cov V h.down
      intro j D d hd
      dsimp only
      rw [map_add,hb _ _ _ j D d hd,hb _ _ _ j D d hd,hb _ _ _ j D d hd,map_add]
      exact (s j).property.1 _ _ _ _
    · intro V h r a
      apply localEq Q cov V h.down
      intro j D d hd
      dsimp only
      rw [Scheme.Modules.map_smul,hb _ _ _ j D d hd,hb _ _ _ j D d hd,map_mul]
      have e : res (pre i d) (i.app V r) = i.app D (res d r) :=
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (i.naturality (homOfLE d).op).symm) r
      rw [e]
      exact (s j).property.2.1 _ _ _ _
    · intro V h U k e a
      apply localEq Q cov U k.down
      intro j D d hd
      dsimp only
      rw [mc,hb _ _ _ j D _ hd,hb _ _ _ j D d hd,rc]
  refine ⟨⟨_,mem⟩,?_,?_⟩
  · intro j V h a
    have H := hb V (sub j V h) a j V le_rfl h
    simpa [rest,res,homOfLE_refl,pre] using H
  · intro t ht
    apply ext
    intro V h a
    apply localEq Q cov V h
    intro j D d hd
    rw [compat _ _ (sub j D hd), ht]
    exact (hb V h a j D d hd).symm
end Glue

variable (i M) [IsClosedImmersion i]

lemma sheaf : (pres i M).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro J U s c
  change ∀ j k, cut (inf_le_left : U j ⊓ U k ≤ U j) (i := i) (M := M) (s j) =
    cut inf_le_right (s k) at c
  change ∃! t : Sec i M (iSup U), ∀ j, cut (le_iSup U j) t = s j
  cases isEmpty_or_nonempty J with
  | inl h =>
    refine ⟨0, fun j => isEmptyElim j, fun t _ => ext fun V hv a => zeroAway t hv ?_ a⟩
    exact hv.trans (iSup_le fun j => isEmptyElim j)
  | inr h =>
    let Q := fun j (V : X.Opens) => i ⁻¹ᵁ V ≤ U j
    let P := fun V : X.Opens => i ⁻¹ᵁ V ≤ iSup U
    have cov : ∀ V, P V → ∀ x ∈ V, ∃ j D, D ≤ V ∧ Q j D ∧ x ∈ D := by
      intro V hv x hx
      by_cases e : x ∈ Set.range i
      · obtain ⟨z,rfl⟩ := e
        obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (hv (show z ∈ i ⁻¹ᵁ V from hx))
        obtain ⟨D,d,hd⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp (U j).isOpen
        refine ⟨j,V ⊓ ⟨D,d⟩,inf_le_left,?_,hx,?_⟩
        · intro y hy
          change y ∈ (U j : Set Z)
          rw [← hd]
          exact hy.2
        · change z ∈ i ⁻¹' D
          rw [hd]
          exact hj
      · exact ⟨h.some,V ⊓ ⟨(Set.range i)ᶜ,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩,
          inf_le_left,fun y hy => (hy.2 ⟨y,rfl⟩).elim,hx,e⟩
    have ag : ∀ j k V (a : Q j V) (b : Q k V) r,
        val (i := i) (M := M) (P := Q j) (s j) V a r =
        val (i := i) (M := M) (P := Q k) (s k) V b r :=
      fun j k V a b r => congrArg (fun t : Sec i M (U j ⊓ U k) =>
        val t V (le_inf a b) r) (c j k)
    obtain ⟨t,ht,ut⟩ := glueMaps Q (fun _ _ _ d g => (pre i d).trans g) cov
      (i := i) (M := M) s ag (fun j _ a => a.trans (le_iSup U j))
    exact ⟨t,fun j => ext (ht j), fun y hy => ut y fun j V a r =>
      congrArg (fun z : Sec i M (U j) => val z V a r) (hy j)⟩

def obj : Z.Modules := ⟨pm i M, sheaf i M⟩

def compareMap (U : X.Opens) : Sec i M (i ⁻¹ᵁ U) →+ LocalHom i M U where
  toFun s := ⟨fun V h => val s V (pre i h.down),
    fun V _ => s.property.1 V _, fun V _ => s.property.2.1 V _,
    fun V _ D _ => s.property.2.2 V _ D _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma compareBij (U : X.Opens) : Function.Bijective (compareMap i M U) := by
  let Q := fun j : Bool => if j then (fun V : X.Opens => V ≤ U) else
    (fun V : X.Opens => i ⁻¹ᵁ V ≤ ⊥)
  let P := fun V : X.Opens => i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U
  have down : ∀ j {V D : X.Opens}, D ≤ V → Q j V → Q j D := by
    rintro (_ | _) V D d g
    · exact (pre i d).trans g
    · exact d.trans g
  have cov : ∀ V, P V → ∀ x ∈ V, ∃ j D, D ≤ V ∧ Q j D ∧ x ∈ D := by
    intro V hv x hx
    by_cases e : x ∈ Set.range i
    · obtain ⟨z,rfl⟩ := e
      exact ⟨true,V ⊓ U,inf_le_left,inf_le_right,hx,hv (show z ∈ i ⁻¹ᵁ V from hx)⟩
    · exact ⟨false,V ⊓ ⟨(Set.range i)ᶜ,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩,
        inf_le_left,fun y hy => (hy.2 ⟨y,rfl⟩).elim,hx,e⟩
  rw [Function.bijective_iff_existsUnique]
  intro f
  let s : ∀ j, ↥(maps i M (Q j)) := fun j => match j with
    | true => f
    | false => 0
  have ag : ∀ j k V h g a, val (s j) V h a = val (s k) V g a := by
    rintro (_ | _) (_ | _) V h g a
    · rfl
    · exact (zeroAway f g h a).symm
    · exact zeroAway f h g a
    · rfl
  have sub : ∀ j V, Q j V → P V := by
    rintro (_ | _) V h
    · exact h.trans bot_le
    · exact pre i h
  obtain ⟨t,ht,ut⟩ := glueMaps Q down cov s ag sub
  refine ⟨t,ext (ht true),fun y hy => ut y ?_⟩
  rintro (_ | _) V h a
  · exact zeroAway y _ h a
  · exact congrArg (fun z : LocalHom i M U => val z V h a) hy

def compareEquiv (U : X.Opens) : Sec i M (i ⁻¹ᵁ U) ≃+ LocalHom i M U :=
  AddEquiv.ofBijective _ (compareBij i M U)

variable {i M} {N : Z.Modules}

def morph {Y : Scheme.{u}} {A B : Y.Modules}
    (f : ∀ U : Y.Opens, Γ(A,U) → Γ(B,U))
    (add : ∀ U a b, f U (a+b) = f U a + f U b)
    (lin : ∀ U (r : Γ(Y,U)) a, f U (r • a) = r • f U a)
    (nat : ∀ U V (e : V ≤ U) a, rest B e (f U a) = f V (rest A e a)) : A ⟶ B :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk' (f U.unop) (add U.unop))
      naturality := fun U V e => by
        ext a
        exact (nat U.unop V.unop e.unop.le a).symm }
    (fun U => lin U.unop)⟩

lemma natApp {Y : Scheme.{u}} {A B : Y.Modules} (f : A ⟶ B)
    {U V : Y.Opens} (e : V ≤ U) (a : Γ(A,U)) :
    rest B e (f.app U a) = f.app V (rest A e a) :=
  (NatTrans.naturality_apply f.mapPresheaf (homOfLE e).op a).symm

def currySec (f : (pushforward i).obj N ⟶ M) (W : Z.Opens) (x : Γ(N,W)) : Sec i M W :=
  ⟨fun V h a => f.app V (a • rest N h.down x), by
    refine ⟨?_,?_,?_⟩
    · intro V h a b
      dsimp only
      rw [add_smul,map_add]
    · intro V h r a
      dsimp only
      rw [mul_smul]
      exact f.app_smul r _
    · intro V h D k e a
      dsimp only
      rw [natApp]
      change f.app D (rest N (pre i e) (a • rest N h.down x)) = _
      rw [Scheme.Modules.map_smul,mc]⟩

def curry (f : (pushforward i).obj N ⟶ M) : N ⟶ obj i M :=
  morph (fun W x => currySec f W x)
    (fun W x y => ext fun V h a => by
      change f.app V (a • rest N h (x+y)) =
        f.app V (a • rest N h x) + f.app V (a • rest N h y)
      rw [map_add,smul_add,map_add])
    (fun W r x => ext fun V h a => by
      change f.app V (a • rest N h (r • x)) = f.app V ((a * res h r) • rest N h x)
      rw [Scheme.Modules.map_smul,mul_smul])
    (fun W T e x => ext fun V h a => by
      change f.app V (a • rest N (h.trans e) x) = f.app V (a • rest N h (rest N e x))
      rw [mc])

variable (i M)
def eval : (pushforward i).obj (obj i M) ⟶ M :=
  morph (fun U s => val (i := i) (M := M) (P := fun V => i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U) s U le_rfl 1)
    (fun _ _ _ => rfl)
    (fun U r s => by
      let t : Sec i M (i ⁻¹ᵁ U) := s
      change val t U le_rfl (1 * res le_rfl (i.app U r)) = r • val t U le_rfl 1
      have h := t.property.2.1 U ⟨le_rfl⟩ r 1
      simpa [val,res] using h)
    (fun U V e s => by
      let t : Sec i M (i ⁻¹ᵁ U) := s
      change rest M e (val t U le_rfl 1) = val t V (pre i e) 1
      rw [compat t _ (pre i e), map_one])

variable {i M}
lemma evalMul {W : Z.Opens} (t : Sec i M W) (V : X.Opens)
    (h : i ⁻¹ᵁ V ≤ W) (a : Γ(Z,i ⁻¹ᵁ V)) :
    (eval i M).app V (a • cut h t : Sec i M (i ⁻¹ᵁ V)) = val t V h a := by
  change val t V h (1 * res le_rfl a) = _
  simp [res]

lemma curry_eval (g : N ⟶ obj i M) :
    curry ((pushforward i).map g ≫ eval i M) = g := by
  apply Scheme.Modules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext
  intro x
  apply ext
  intro V h a
  change (eval i M).app V (g.app _ (a • rest N h x)) = _
  rw [g.app_smul, ← natApp]
  exact evalMul (i := i) (M := M) (W := W) (g.app W x) V h a

lemma eval_curry (f : (pushforward i).obj N ⟶ M) :
    (pushforward i).map (curry f) ≫ eval i M = f := by
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  change f.app V ((1 : Γ(Z,i ⁻¹ᵁ V)) • rest N le_rfl x) = f.app V x
  simp [rest]

variable (i)
def equiv (L : Z.Modules) (K : X.Modules) :
    ((pushforward i).obj L ⟶ K) ≃ (L ⟶ obj i K) where
  toFun := curry
  invFun g := (pushforward i).map g ≫ eval i K
  left_inv := eval_curry
  right_inv := curry_eval

lemma natural (L' L : Z.Modules) (K : X.Modules) (f : L' ⟶ L)
    (g : (pushforward i).obj L ⟶ K) :
    equiv i L' K ((pushforward i).map f ≫ g) = f ≫ equiv i L K g := by
  apply (equiv i L' K).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = (pushforward i).map (f ≫ curry g) ≫ eval i K
  rw [Functor.map_comp, Category.assoc,eval_curry]

def H : X.Modules ⥤ Z.Modules :=
  Adjunction.rightAdjointOfEquiv (F := pushforward i) (G_obj := fun M => obj i M) (equiv i) (natural i)

def adj : pushforward i ⊣ H i :=
  Adjunction.adjunctionOfEquivRight (F := pushforward i) (G_obj := fun M => obj i M) (equiv i) (natural i)

def comparison : Comparison i (H i) (adj i) where
  equiv N U := compareEquiv i N U
  restrict _ _ _ _ _ _ _ _ := rfl
  action _ _ _ _ _ _ _ := rfl
  counit _ _ _ := rfl
  natural {N L} f U s V h a := by
    let t : Sec i N (i ⁻¹ᵁ U) := s
    change f.app V ((eval i N).app V (a • cut (pre i h) t : Sec i N (i ⁻¹ᵁ V))) =
      f.app V (val t V (pre i h) a)
    rw [evalMul]

/-- On the ambient scheme, scalar multiplication acts on the output of
each component of the local Hom. -/
lemma comparison_smul (N : X.Modules) (U : X.Opens) (r : Γ(X,U))
    (s : Γ((pushforward i).obj ((H i).obj N),U)) (V : X.Opens) (h : V ≤ U)
    (a : Γ(Z,i ⁻¹ᵁ V)) :
    val ((comparison i).equiv N U (r • s)) V h a =
      res h r • val ((comparison i).equiv N U s) V h a := by
  let t := (comparison i).equiv N U s
  change val t V h (a * res (pre i h) (i.app U r)) = _
  have e : res (pre i h) (i.app U r) = i.app V (res h r) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (i.naturality (homOfLE h).op).symm) r
  rw [e,mul_comm]
  exact t.property.2.1 V ⟨h⟩ _ _

theorem exists_rightAdjoint : assertion.{u} := by
  intro Z X i hi
  exact ⟨H i, adj i, ⟨comparison i⟩⟩

end GeoVolumeTwo.ClosedCoinduction
