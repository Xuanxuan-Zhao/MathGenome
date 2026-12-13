import Mathlib.RingTheory.Flat.Basic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.KunnethAWQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.KunnethAW
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.KunnethDiagramInduction
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechInjectiveRows
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits Opposite LinearAlgebraicGroups.Specs.OrderedCechComparison
open scoped TensorProduct DirectSum
noncomputable section
universe u v
namespace GeoVolumeTwo.KunnethAWQuasi
open KunnethAW KunnethDiagramInduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k D E I : Type u} [Field k] [CompleteLattice D] [CompleteLattice E] [LinearOrder I]
  (U : I → D) (V : I → E) (P : Dᵒᵖ ⥤ ModuleCat.{u} k) (Q : Eᵒᵖ ⥤ ModuleCat.{u} k)

section
variable {A B C : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C]

def Exact (a : A →ₗ[k] A) := ∀ x, a x = 0 → ∃ y, a y = x

/-- Exactness of differential modules satisfies two out of three. -/
theorem three {a : A →ₗ[k] A} {b : B →ₗ[k] B} {c : C →ₗ[k] C}
    (bb : ∀ x, b (b x) = 0) (f : A →ₗ[k] B) (g : B →ₗ[k] C)
    (hf : ∀ x, b (f x) = f (a x)) (hg : ∀ y, c (g y) = g (b y))
    (hi : Function.Injective f) (hs : Function.Surjective g)
    (he : ∀ y, g y = 0 ↔ ∃ x, f x = y) :
    (Exact a → Exact b → Exact c) ∧ (Exact a → Exact c → Exact b) ∧
    (Exact b → Exact c → Exact a) := by
  have gf (x) := (he (f x)).2 ⟨x,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro ha hb z hz
    obtain ⟨y,rfl⟩ := hs z
    obtain ⟨x,hx⟩ := (he (b y)).1 ((hg y).symm.trans hz)
    obtain ⟨u,rfl⟩ := ha x (hi (by rw [← hf,hx,bb,map_zero]))
    obtain ⟨v,hv⟩ := hb (y - f u) (by rw [map_sub,hf,hx,sub_self])
    exact ⟨g v, by rw [hg,hv,map_sub,gf,sub_zero]⟩
  · intro ha hc y hy
    obtain ⟨z,hz⟩ := hc (g y) (by rw [hg,hy,map_zero])
    obtain ⟨v,rfl⟩ := hs z
    obtain ⟨x,hx⟩ := (he (y - b v)).1 (by rw [map_sub,← hg,hz,sub_self])
    obtain ⟨u,rfl⟩ := ha x (hi (by rw [← hf,hx,map_sub,hy,bb,sub_self,map_zero]))
    exact ⟨f u + v, by rw [map_add,hf,hx,sub_add_cancel]⟩
  · intro hb hc x hx
    obtain ⟨y,hy⟩ := hb (f x) (by rw [hf,hx,map_zero])
    obtain ⟨z,hz⟩ := hc (g y) (by rw [hg,hy,gf])
    obtain ⟨v,rfl⟩ := hs z
    obtain ⟨u,hu⟩ := (he (y - b v)).1 (by rw [map_sub,← hg,hz,sub_self])
    exact ⟨u,hi (by rw [← hf,hu,map_sub,hy,bb,sub_zero])⟩
end

section
variable {A B C X Y Z : Type v} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]
structure SES (f : A →ₗ[k] B) (g : B →ₗ[k] C) : Prop where
  inj : Function.Injective f
  sur : Function.Surjective g
  ex : Function.Exact f g
variable {f : A →ₗ[k] B} {g : B →ₗ[k] C}
lemma SES.right (h : SES f g) (X : Type v) [AddCommGroup X] [Module k X] :
    SES (f.rTensor X) (g.rTensor X) :=
  ⟨Module.Flat.rTensor_preserves_injective_linearMap _ h.inj,
    LinearMap.rTensor_surjective _ h.sur, Module.Flat.rTensor_exact _ h.ex⟩
lemma SES.left (h : SES f g) (X : Type v) [AddCommGroup X] [Module k X] :
    SES (f.lTensor X) (g.lTensor X) :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap _ h.inj,
    LinearMap.lTensor_surjective _ h.sur, Module.Flat.lTensor_exact _ h.ex⟩
lemma SES.prod {p : X →ₗ[k] Y} {q : Y →ₗ[k] Z} (h : SES f g) (l : SES p q) :
    SES (f.prodMap p) (g.prodMap q) := by
  refine ⟨fun _ _ e => Prod.ext (h.inj (congrArg Prod.fst e)) (l.inj (congrArg Prod.snd e)),?_,?_⟩
  · rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := h.sur a
    obtain ⟨y,rfl⟩ := l.sur b
    exact ⟨(x,y),rfl⟩
  · rintro ⟨a,b⟩
    constructor
    · intro e
      obtain ⟨x,rfl⟩ := (h.ex a).1 (congrArg Prod.fst e)
      obtain ⟨y,rfl⟩ := (l.ex b).1 (congrArg Prod.snd e)
      exact ⟨(x,y),rfl⟩
    · rintro ⟨⟨x,y⟩,e⟩
      exact Prod.ext ((h.ex a).2 ⟨x,congrArg Prod.fst e⟩) ((l.ex b).2 ⟨y,congrArg Prod.snd e⟩)
end

section
variable {J : Type*} {A B C : J → Type u} [∀ j, AddCommGroup (A j)] [∀ j, Module k (A j)]
  [∀ j, AddCommGroup (B j)] [∀ j, Module k (B j)] [∀ j, AddCommGroup (C j)] [∀ j, Module k (C j)]
  {f : ∀ j, A j →ₗ[k] B j} {g : ∀ j, B j →ₗ[k] C j}
lemma SES.pi (h : ∀ j, SES (f j) (g j)) :
    SES (LinearMap.pi fun j => f j ∘ₗ LinearMap.proj j)
      (LinearMap.pi fun j => g j ∘ₗ LinearMap.proj j) := by
  refine ⟨fun x y e => funext fun j => (h j).inj (congrFun e j),?_,?_⟩
  · intro z
    choose y hy using fun j => (h j).sur (z j)
    exact ⟨y,funext hy⟩
  · intro y
    constructor
    · intro e
      choose x hx using fun j => ((h j).ex (y j)).1 (congrFun e j)
      exact ⟨x,funext hx⟩
    · rintro ⟨x,rfl⟩
      exact funext fun j => ((h j).ex _).2 ⟨x j,rfl⟩

lemma SES.ds (h : ∀ j, SES (f j) (g j)) :
    SES (DirectSum.lmap f) (DirectSum.lmap g) := by
  classical
  refine ⟨fun x y e => DFinsupp.ext fun j => (h j).inj (DFunLike.congr_fun e j),?_,?_⟩
  · intro z
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0,map_zero _⟩
    | of j c =>
      obtain ⟨b,rfl⟩ := (h j).sur c
      exact ⟨DirectSum.lof k J B j b,DirectSum.lmap_lof g j b⟩
    | add _ _ ha hb =>
      obtain ⟨a,rfl⟩ := ha
      obtain ⟨b,rfl⟩ := hb
      exact ⟨a+b,map_add _ _ _⟩
  · intro y
    constructor
    · intro e
      have li (j) := Function.leftInverse_invFun (h j).inj
      have hz (j) : Function.invFun (f j) 0 = 0 := by simpa using li j 0
      refine ⟨DFinsupp.mapRange _ hz y, DFinsupp.ext fun j => ?_⟩
      change f j (Function.invFun (f j) (y j)) = y j
      obtain ⟨x,hx⟩ := ((h j).ex (y j)).1 (DFunLike.congr_fun e j)
      rw [← hx,li j x]
    · rintro ⟨x,rfl⟩
      exact DFinsupp.ext fun j => ((h j).ex _).2 ⟨x j,rfl⟩
end

lemma pointwise {S : ShortComplex (Dᵒᵖ ⥤ ModuleCat.{u} k)} (h : S.ShortExact) (W : Dᵒᵖ) :
    SES (S.f.app W).hom (S.g.app W).hom := by
  have := h.mono_f
  have := h.epi_g
  have e := h.map ((evaluation _ _).obj W)
  exact ⟨e.moduleCat_injective_f,e.moduleCat_surjective_g,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp e.exact⟩

section
variable (K L : CochainComplex (ModuleCat.{u} k) ℕ)
lemma square (x : total K) : δ K (δ K x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | of i x =>
    change δ K (δ K (inc K i x)) = 0
    rw [δ_inc,δ_inc,← ModuleCat.comp_apply,HomologicalComplex.d_comp_d]
    simp

lemma anti (x : total K) : δ K (ε K x) = -ε K (δ K x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb,neg_add]
  | of i x =>
    change δ K (ε K (inc K i x)) = -ε K (δ K (inc K i x))
    rw [ε_inc,map_smul,δ_inc,ε_inc,pow_succ,mul_neg_one,neg_smul,neg_neg]

lemma dt (x : total K) (y : total L) :
    dTensor K L (x ⊗ₜ[k] y) = δ K x ⊗ₜ[k] y + ε K x ⊗ₜ[k] δ L y := by
  simp [dTensor]
lemma dt_sq (z : total K ⊗[k] total L) : dTensor K L (dTensor K L z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | tmul x y => simp [dt,square,anti,TensorProduct.neg_tmul]
end

abbrev T := total (cechComplex U P)
abbrev source := T U P ⊗[k] T V Q
abbrev dest := T (pair U V) (box P Q)
abbrev diff := dTensor (cechComplex U P) (cechComplex V Q)
abbrev outD := δ (joint U V P Q)
abbrev space := source U V P Q × dest U V P Q
def cone : space U V P Q →ₗ[k] space U V P Q :=
  (-((diff U V P Q).comp (LinearMap.fst _ _ _))).prod
    ((aw U V P Q).coprod (outD U V P Q))
lemma cone_sq (x : space U V P Q) : cone U V P Q (cone U V P Q x) = 0 := by
  rcases x with ⟨a,b⟩
  change (-diff U V P Q (-diff U V P Q a), aw U V P Q (-diff U V P Q a) +
    outD U V P Q (aw U V P Q a + outD U V P Q b)) = (0,0)
  have h : outD U V P Q (aw U V P Q a) = aw U V P Q (diff U V P Q a) :=
    DFunLike.congr_fun (aw_comm U V P Q) a
  rw [map_neg,map_neg,map_add,h,dt_sq,square]
  simp

variable {P Q} {P' P'' : Dᵒᵖ ⥤ ModuleCat.{u} k} {Q' : Eᵒᵖ ⥤ ModuleCat.{u} k}
  (f : P ⟶ P') (g : Q ⟶ Q')

def liftT : T U P →ₗ[k] T U P' :=
  DirectSum.lmap fun n => ((cechMap U f).f n).hom

lemma lift_inc (n : ℕ) (x : term U P n) :
    liftT U f (inc (cechComplex U P) n x) =
    inc (cechComplex U P') n (fun t => f.app (op (tupleOpen U t)) (x t)) := by
  rw [liftT,inc,DirectSum.lmap_lof]
  rfl

lemma lift_seq {f : P ⟶ P'} {g : P' ⟶ P''}
    (h : ∀ W, SES (f.app W).hom (g.app W).hom) : SES (liftT U f) (liftT U g) := by
  apply SES.ds
  intro n
  exact SES.pi (fun t : Fin (n+1) ↪o I => h (op (tupleOpen U t)))

lemma lift_d (x : T U P) :
    δ (cechComplex U P') (liftT U f x) = liftT U f (δ (cechComplex U P) x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | of i x =>
    change δ _ (liftT U f (inc (cechComplex U P) i x)) = liftT U f (δ _ (inc (cechComplex U P) i x))
    rw [δ_inc,lift_inc,lift_inc,δ_inc]
    exact congrArg (inc (cechComplex U P') (i+1))
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((cechMap U f).comm i (i+1))) x)

lemma lift_e (x : T U P) :
    ε (cechComplex U P') (liftT U f x) = liftT U f (ε (cechComplex U P) x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | of i x =>
    change ε _ (liftT U f (inc (cechComplex U P) i x)) = liftT U f (ε _ (inc (cechComplex U P) i x))
    rw [ε_inc,map_smul,lift_inc,ε_inc]

attribute [local instance 2000] Preorder.smallCategory
def boxMap : box P Q ⟶ box P' Q' where
  app W := ModuleCat.ofHom (TensorProduct.map (f.app (op W.unop.1)).hom (g.app (op W.unop.2)).hom)
  naturality A B r := by
    apply ModuleCat.hom_ext
    simp only [box,ModuleCat.hom_comp,ModuleCat.hom_ofHom,← TensorProduct.map_comp]
    simp only [
      ← ModuleCat.hom_comp,f.naturality,g.naturality]

def srcMap : source U V P Q →ₗ[k] source U V P' Q' :=
  TensorProduct.map (liftT U f) (liftT V g)
def tgtMap := liftT (pair U V) (boxMap f g)
def coneMap := (srcMap U V f g).prodMap (tgtMap U V f g)

lemma src_comm (x : source U V P Q) :
    diff U V P' Q' (srcMap U V f g x) = srcMap U V f g (diff U V P Q x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul x y => simp only [srcMap,TensorProduct.map_tmul,diff,dt,map_add,lift_d,lift_e]

lemma ev_nat {p n} (t : Fin (n+1) ↪o I) (a : Fin (p+1) ↪o Fin (n+1))
    {W : D} (h : W ≤ tupleOpen U t) (x : term U P p) :
    ev U P' t a h (fun s => f.app (op (tupleOpen U s)) (x s)) =
      f.app (op W) (ev U P t a h x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (f.naturality (homOfLE (h.trans (tupleOpen_le U t a))).op).symm) (x (a.trans t))

lemma aw_nat (x : source U V P Q) :
    aw U V P' Q' (srcMap U V f g x) = tgtMap U V f g (aw U V P Q x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul x y =>
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => rw [TensorProduct.add_tmul,map_add,map_add,map_add,map_add,ha,hb]
    | of i x =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => rw [TensorProduct.tmul_add,map_add,map_add,map_add,map_add,ha,hb]
      | of j y =>
        let z := inc (cechComplex U P) i x ⊗ₜ[k] inc (cechComplex V Q) j y
        change aw U V P' Q' (srcMap U V f g z) = tgtMap U V f g (aw U V P Q z)
        unfold z srcMap tgtMap
        rw [TensorProduct.map_tmul,lift_inc,lift_inc,aw_pure,aw_pure,lift_inc]
        apply congrArg (inc _ _)
        funext t
        rw [ev_nat,ev_nat]
        rfl

lemma cone_nat (x : space U V P Q) :
    cone U V P' Q' (coneMap U V f g x) = coneMap U V f g (cone U V P Q x) := by
  rcases x with ⟨a,b⟩
  change (-diff U V P' Q' (srcMap U V f g a),aw U V P' Q' (srcMap U V f g a) +
    outD U V P' Q' (tgtMap U V f g b)) =
    (srcMap U V f g (-diff U V P Q a),tgtMap U V f g (aw U V P Q a + outD U V P Q b))
  rw [src_comm,aw_nat,map_neg,map_add]
  exact congrArg (fun w => (_,tgtMap U V f g (aw U V P Q a) + w))
    (lift_d (pair U V) (boxMap f g) b)

lemma lift_id : liftT U (𝟙 P) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | of i x => exact lift_inc U (𝟙 P) i x

lemma left_seq (Q : Eᵒᵖ ⥤ ModuleCat.{u} k) {S : ShortComplex (Dᵒᵖ ⥤ ModuleCat.{u} k)}
    (h : S.ShortExact) : SES (coneMap U V S.f (𝟙 Q)) (coneMap U V S.g (𝟙 Q)) := by
  apply SES.prod
  · unfold srcMap
    rw [lift_id]
    exact (lift_seq U (pointwise h)).right (T V Q)
  · apply lift_seq
    intro W
    exact (pointwise h (op W.unop.1)).right (Q.obj (op W.unop.2))

lemma right_seq (P : Dᵒᵖ ⥤ ModuleCat.{u} k) {S : ShortComplex (Eᵒᵖ ⥤ ModuleCat.{u} k)}
    (h : S.ShortExact) : SES (coneMap U V (𝟙 P) S.f) (coneMap U V (𝟙 P) S.g) := by
  apply SES.prod
  · unfold srcMap
    rw [lift_id]
    exact (lift_seq V (pointwise h)).left (T U P)
  · apply lift_seq
    intro W
    exact (pointwise h (op W.unop.2)).left (P.obj (op W.unop.1))

variable [Finite I]

/-- Infima over nonempty index sets suffice for every ordered tuple. -/
def support : Finset D := by
  classical
  exact ((Set.finite_range fun s : Set I => ⨅ i ∈ s, U i).toFinset).filter
    (fun L => ∃ i, L ≤ U i)

lemma mem_support {n} (t : Fin (n+1) ↪o I) : tupleOpen U t ∈ support U := by
  classical
  unfold support
  refine Finset.mem_filter.mpr ⟨Set.Finite.mem_toFinset _ |>.mpr ⟨Set.range t, ?_⟩,
    t 0, iInf_le _ 0⟩
  exact le_antisymm (le_iInf fun i => iInf₂_le (t i) ⟨i,rfl⟩)
    (le_iInf₂ fun i ⟨j,h⟩ => h ▸ (show tupleOpen U t ≤ U (t j) from iInf_le _ j))

omit [LinearOrder I] in
lemma witness {L : D} (h : L ∈ support U) : ∃ i, L ≤ U i := by
  classical
  exact (Finset.mem_filter.mp h).2

omit [Finite I] in
lemma T_zero (h : ∀ n (t : Fin (n+1) ↪o I), Subsingleton (P.obj (op (tupleOpen U t)))) :
    Subsingleton (T U P) := by
  constructor
  intro x y
  apply DFinsupp.ext
  intro n
  exact funext fun t => (h n t).elim _ _

omit [Finite I] in
lemma trivial_cone [Subsingleton (source U V P Q)] [Subsingleton (dest U V P Q)] :
    Exact (cone U V P Q) := fun _ _ => ⟨0,Subsingleton.elim _ _⟩

lemma zero_left (Q : Eᵒᵖ ⥤ ModuleCat.{u} k)
    (h : ∀ W ∈ support U, IsZero (P.obj (op W))) : Exact (cone U V P Q) := by
  have hz (n) (t : Fin (n+1) ↪o I) :=
    ModuleCat.isZero_iff_subsingleton.mp (h _ (mem_support U t))
  have := T_zero U hz
  have : Subsingleton (dest U V P Q) := by
    apply T_zero
    intro n t
    rw [tuple_pair]
    have := hz n t
    change Subsingleton (P.obj (op (tupleOpen U t)) ⊗[k] Q.obj (op (tupleOpen V t)))
    infer_instance
  apply trivial_cone

lemma zero_right (P : Dᵒᵖ ⥤ ModuleCat.{u} k)
    (h : ∀ W ∈ support V, IsZero (Q.obj (op W))) : Exact (cone U V P Q) := by
  have hz (n) (t : Fin (n+1) ↪o I) :=
    ModuleCat.isZero_iff_subsingleton.mp (h _ (mem_support V t))
  have := T_zero V hz
  have : Subsingleton (dest U V P Q) := by
    apply T_zero
    intro n t
    rw [tuple_pair]
    have := hz n t
    change Subsingleton (P.obj (op (tupleOpen U t)) ⊗[k] Q.obj (op (tupleOpen V t)))
    infer_instance
  apply trivial_cone

/-- Apply finite support induction independently in the two coefficient diagrams. -/
lemma reduction (base : ∀ L ∈ support U, ∀ R : ModuleCat.{u} k,
    ∀ M ∈ support V, ∀ S : ModuleCat.{u} k, Exact (cone U V (sk L R) (sk M S))) :
    ∀ (P : Dᵒᵖ ⥤ ModuleCat.{u} k) (Q : Eᵒᵖ ⥤ ModuleCat.{u} k), Exact (cone U V P Q) := by
  apply finiteSupportInduction (support U) (fun P => ∀ Q, Exact (cone U V P Q))
  · exact fun _ h Q => zero_left U V Q h
  · intro L hL R
    let A := sk L R
    apply finiteSupportInduction (support V) (fun Q => Exact (cone U V A Q))
    · exact fun _ h => zero_right U V A h
    · exact base L hL R
    · intro S h
      have e := right_seq U V A h
      exact three (cone_sq U V A S.X₂) _ _ (cone_nat U V (𝟙 A) S.f)
        (cone_nat U V (𝟙 A) S.g) e.inj e.sur e.ex
  · intro S h
    have step (Q : Eᵒᵖ ⥤ ModuleCat.{u} k) :=
      three (cone_sq U V S.X₂ Q) _ _ (cone_nat U V S.f (𝟙 Q))
        (cone_nat U V S.g (𝟙 Q)) (left_seq U V Q h).inj
        (left_seq U V Q h).sur (left_seq U V Q h).ex
    exact ⟨fun a b Q => (step Q).1 (a Q) (b Q),
      fun a c Q => (step Q).2.1 (a Q) (c Q), fun b c Q => (step Q).2.2 (b Q) (c Q)⟩

section Simplex
omit [Finite I]
open LinearAlgebraicGroups.OrderedCechInjectiveRows
open LinearAlgebraicGroups.Specs.OrderedCechInjectiveRows (face)
open private prepend prepend_face_zero face_prepend_zero face_prepend_succ
  face_succ_at_zero prepend_succ from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechInjectiveRows

/-- A diagram constant above L and zero elsewhere. The map get is total,
so the contraction can be defined even at unsupported tuples. -/
structure Simplex (P : Dᵒᵖ ⥤ ModuleCat.{u} k) (L : D) (R : ModuleCat.{u} k) where
  put (W : D) : R →ₗ[k] P.obj (op W)
  get (W : D) : P.obj (op W) →ₗ[k] R
  off (W) (h : ¬ L ≤ W) : Subsingleton (P.obj (op W))
  pg (W) (x) : put W (get W x) = x
  gp (W) (h : L ≤ W) (x) : get W (put W x) = x
  res {W W' : D} (h : W ≤ W') (x) : P.map (homOfLE h).op (put W' x) = put W x

def elementary (L : D) (R : ModuleCat.{u} k) : Simplex (sk L R) L R := by
  classical
  refine {
    put := fun W => LinearMap.pi fun _ => LinearMap.id
    get := fun W => if h : L ≤ W then LinearMap.proj (PLift.up h) else 0
    off := ?_, pg := ?_, gp := ?_, res := ?_ }
  · exact fun W h => ⟨fun x y => funext fun p => (h p.down).elim⟩
  · intro W x
    funext h
    rw [dite_eq_left h.down]
    rfl
  · intro W h x
    rw [dite_eq_left h]
    rfl
  · intros
    rfl

variable {L : D} {M : E} {R S : ModuleCat.{u} k}
def combine (a : Simplex P L R) (b : Simplex Q M S) :
    Simplex (box P Q) (L,M) (ModuleCat.of k (R ⊗[k] S)) where
  put W := TensorProduct.map (a.put W.1) (b.put W.2)
  get W := TensorProduct.map (a.get W.1) (b.get W.2)
  off W h := by
    change Subsingleton (P.obj (op W.1) ⊗[k] Q.obj (op W.2))
    by_cases e : L ≤ W.1
    · have := b.off W.2 (fun z => h ⟨e,z⟩)
      infer_instance
    · have := a.off W.1 e
      infer_instance
  pg W x := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => exact congrArg₂ (fun x y => x ⊗ₜ[k] y) (a.pg W.1 x) (b.pg W.2 y)
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  gp W h x := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => exact congrArg₂ (fun x y => x ⊗ₜ[k] y) (a.gp W.1 h.1 x) (b.gp W.2 h.2 y)
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  res {W W'} h x := by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      change TensorProduct.map (P.map (homOfLE h.1).op).hom (Q.map (homOfLE h.2).op).hom _ = _
      exact congrArg₂ (fun x y => x ⊗ₜ[k] y) (a.res h.1 x) (b.res h.2 y)
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]


namespace Simplex
variable (a : Simplex P L R)
variable {n : ℕ}

def see (t : Fin (n+1) ↪o I) : term U P n →ₗ[k] R :=
  a.get (tupleOpen U t) ∘ₗ LinearMap.proj t

lemma detect (x y : term U P n)
    (h : ∀ t, L ≤ tupleOpen U t → a.see U t x = a.see U t y) : x = y := by
  funext t
  by_cases e : L ≤ tupleOpen U t
  · exact (a.pg _ _).symm.trans ((congrArg (a.put _) (h t e)).trans (a.pg _ _))
  · exact (a.off _ e).elim _ _

lemma see_d (t : Fin (n+2) ↪o I) (h : L ≤ tupleOpen U t) (x : term U P n) :
    a.see U t (d U P n x) =
      ∑ i : Fin (n+2), (-1:k)^i.val • a.see U (face t i) x := by
  rw [d_eq,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,map_smul]
  let e := tupleOpen_le U t i.succAboveOrderEmb
  let z := x (face t i)
  change _ • a.get _ (P.map (homOfLE e).op z) = _ • a.get _ z
  have eq : P.map (homOfLE e).op z = a.put _ (a.get _ z) :=
    (congrArg (P.map (homOfLE e).op) (a.pg _ z).symm).trans (a.res e _)
  rw [eq,a.gp _ h]

def const : R →ₗ[k] term U P 0 := LinearMap.pi fun t => a.put (tupleOpen U t)

lemma see_const (t : Fin 1 ↪o I) (h : L ≤ tupleOpen U t) (x : R) :
    a.see U t (a.const U x) = x := a.gp _ h x

lemma d_const (x : R) : d U P 0 (a.const U x) = 0 := by
  apply a.detect U
  intro t h
  rw [a.see_d U t h,map_zero,Fin.sum_univ_two,
    a.see_const U (face t 0) (h.trans (tupleOpen_le U t _)),a.see_const U (face t 1) (h.trans (tupleOpen_le U t _))]
  simp

variable (i : I)
def down (n : ℕ) : term U P (n+1) →ₗ[k] term U P n :=
  LinearMap.pi fun t => if h : i < t 0 then
    a.put (tupleOpen U t) ∘ₗ a.see U (prepend i t h) else 0

lemma see_down (t : Fin (n+1) ↪o I) (h : L ≤ tupleOpen U t) (x : term U P (n+1)) :
    a.see U t (a.down U i n x) =
      if e : i < t 0 then a.see U (prepend i t e) x else 0 := by
  simp only [see,down,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.pi_apply]
  split
  · exact a.gp _ h _
  · simp

lemma supported (hi : L ≤ U i) (t : Fin (n+1) ↪o I) (h : L ≤ tupleOpen U t)
    (e : i < t 0) : L ≤ tupleOpen U (prepend i t e) := by
  apply le_iInf
  intro j
  refine Fin.cases hi (fun l => ?_) j
  rw [prepend_succ]
  exact h.trans (iInf_le _ l)

lemma face_ok (t : Fin (n+2) ↪o I) (h : L ≤ tupleOpen U t) (j : Fin (n+2)) :
    L ≤ tupleOpen U (face t j) := h.trans (tupleOpen_le U t _)

lemma contract_succ (hi : L ≤ U i) (mi : ∀ j, L ≤ U j → i ≤ j) (x : term U P (n+1)) :
    d U P n (a.down U i n x) + a.down U i (n+1) (d U P (n+1) x) = x := by
  apply a.detect U
  intro t h
  rw [map_add,a.see_d U t h,a.see_down U i t h]
  rcases (mi (t 0) (h.trans (iInf_le _ 0))).eq_or_lt with e | e
  · subst i
    have e₀ : t 0 < face t 0 0 := t.strictMono (Fin.succ_pos 0)
    have tail (j : Fin (n+1)) : a.see U (face t j.succ) (a.down U (t 0) n x) = 0 := by
      rw [a.see_down U _ _ (face_ok U t h _),dite_eq_right (by rw [face_succ_at_zero]; exact lt_irrefl _)]
    rw [dite_eq_right (lt_irrefl _),Fin.sum_univ_succ,
      a.see_down U _ _ (face_ok U t h 0),dite_eq_left e₀,prepend_face_zero]
    simp [tail]
  · have eq (j : Fin (n+2)) : a.see U (face t j) (a.down U i n x) =
        a.see U (face (prepend i t e) j.succ) x := by
      have ej : i < face t j 0 := e.trans_le (t.monotone (Fin.zero_le _))
      rw [a.see_down U _ _ (face_ok U t h _),dite_eq_left ej,face_prepend_succ]
    rw [dite_eq_left e,a.see_d U _ (supported U i hi t h e),Fin.sum_univ_succ (n := n+2) (f := fun j =>
      (-1:k)^j.val • a.see U (face (prepend i t e) j) x),face_prepend_zero]
    simp only [eq,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ',neg_one_mul,
      neg_smul,Finset.sum_neg_distrib]
    abel

def vertex : Fin 1 ↪o I := OrderEmbedding.ofStrictMono (fun _ => i)
  (by intro x y h; exact (h.ne (Subsingleton.elim x y)).elim)

lemma vertex_ok (hi : L ≤ U i) : L ≤ tupleOpen U (vertex i) := le_iInf fun _ => hi

lemma contract_zero (hi : L ≤ U i) (mi : ∀ j, L ≤ U j → i ≤ j) (x : term U P 0) :
    a.down U i 0 (d U P 0 x) = x - a.const U (a.see U (vertex i) x) := by
  apply a.detect U
  intro t h
  rw [map_sub,a.see_const U t h,a.see_down U i t h]
  rcases (mi (t 0) (h.trans (iInf_le _ 0))).eq_or_lt with e | e
  · have eq : vertex i = t := by ext j; rw [Subsingleton.elim j 0]; exact e
    rw [dite_eq_right (by rw [e]; exact lt_irrefl _),eq,sub_self]
  · have eq : face (prepend i t e) 1 = vertex i := by
      ext j
      rw [show j = 0 by omega]
      rfl
    rw [dite_eq_left e,a.see_d U _ (supported U i hi t h e),Fin.sum_univ_two,face_prepend_zero,eq]
    simp [sub_eq_add_neg]

def ins : R →ₗ[k] T U P := inc (cechComplex U P) 0 ∘ₗ a.const U

def proj : T U P →ₗ[k] R :=
  DirectSum.toModule k ℕ _ fun n => match n with
    | 0 => a.see U (vertex i)
    | _+1 => 0

def hom : T U P →ₗ[k] T U P :=
  DirectSum.toModule k ℕ _ fun n => match n with
    | 0 => 0
    | n+1 => inc (cechComplex U P) n ∘ₗ a.down U i n

lemma closed (x : R) : δ (cechComplex U P) (a.ins U x) = 0 := by
  rw [ins,LinearMap.comp_apply,δ_inc]
  exact (congrArg (inc (cechComplex U P) 1) (a.d_const U x)).trans (map_zero _)

lemma retract (hi : L ≤ U i) (x : R) : a.proj U i (a.ins U x) = x := by
  rw [ins,LinearMap.comp_apply,proj,inc,DirectSum.toModule_lof]
  exact a.see_const U _ (vertex_ok U i hi) x

lemma kills (x : T U P) : a.proj U i (δ (cechComplex U P) x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | of n x =>
    change a.proj U i (δ _ (inc (cechComplex U P) n x)) = 0
    rw [δ_inc,proj,inc,DirectSum.toModule_lof]
    rfl

lemma hom_succ (n) (x : term U P (n+1)) :
    a.hom U i (inc (cechComplex U P) (n+1) x) =
    inc (cechComplex U P) n (a.down U i n x) := by
  rw [hom,inc,DirectSum.toModule_lof]; rfl

lemma contract (hi : L ≤ U i) (mi : ∀ j, L ≤ U j → i ≤ j) (x : T U P) :
    δ (cechComplex U P) (a.hom U i x) + a.hom U i (δ (cechComplex U P) x) =
      x - a.ins U (a.proj U i x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm,hx,hy]
    abel
  | of n x =>
    let K := cechComplex U P
    change δ K (a.hom U i (inc K n x)) + a.hom U i (δ K (inc K n x)) =
      inc K n x - a.ins U (a.proj U i (inc K n x))
    unfold K
    rw [δ_inc,hom_succ]
    cases n with
    | zero =>
      have hz : a.hom U i (inc K 0 x) = 0 := by rw [hom,inc,DirectSum.toModule_lof]; rfl
      rw [hz,map_zero,zero_add,proj,inc,DirectSum.toModule_lof]
      exact (congrArg (inc K 0) (a.contract_zero U i hi mi x)).trans (map_sub _ _ _)
    | succ n =>
      have hz : a.proj U i (inc K (n+1) x) = 0 := by rw [proj,inc,DirectSum.toModule_lof]; rfl
      rw [hom_succ,δ_inc,hz,map_zero,sub_zero,← map_add]
      exact congrArg (inc K (n+1)) (a.contract_succ U i hi mi x)

end Simplex
end Simplex

section
omit [Finite I]
lemma sign_sq (K : CochainComplex (ModuleCat.{u} k) ℕ) (x : total K) :
    ε K (ε K x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | of i x =>
    change ε K (ε K (inc K i x)) = inc K i x
    rw [ε_inc,map_smul,ε_inc,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

variable {A B H : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup H] [Module k H]

def Represents (d : A →ₗ[k] A) (j : H →ₗ[k] A) :=
  ∀ x, d x = 0 → ∃ r w, x = j r + d w

lemma represents_of_hom {d : A →ₗ[k] A} {j : H →ₗ[k] A}
    (p : A →ₗ[k] H) (h : A →ₗ[k] A)
    (eq : ∀ x, d (h x) + h (d x) = x - j (p x)) : Represents d j := by
  intro x hx
  refine ⟨p x,h x,?_⟩
  have e := eq x
  rw [hx,map_zero,add_zero] at e
  rw [e,add_sub_cancel]

/-- Tensor the contractions using the homotopy ε ⊗ m + h ⊗ (l ∘ q). -/
lemma tensor_rep (K N : CochainComplex (ModuleCat.{u} k) ℕ)
    {j : A →ₗ[k] total K} {l : B →ₗ[k] total N}
    {p : total K →ₗ[k] A} {q : total N →ₗ[k] B}
    {h : total K →ₗ[k] total K} {m : total N →ₗ[k] total N}
    (t : ∀ x, δ K (h x) + h (δ K x) = x - j (p x))
    (s : ∀ y, δ N (m y) + m (δ N y) = y - l (q y))
    (cl : ∀ y, δ N (l y) = 0) (kill : ∀ y, q (δ N y) = 0) :
    Represents (dTensor K N) (TensorProduct.map j l) := by
  apply represents_of_hom (TensorProduct.map p q)
    (TensorProduct.map (ε K) m + TensorProduct.map h (l.comp q))
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm,hx,hy]
    abel
  | tmul x y =>
    simp only [LinearMap.add_apply,TensorProduct.map_tmul,LinearMap.comp_apply,
      map_add,dt,sign_sq,anti,cl,kill,map_zero,TensorProduct.tmul_zero,TensorProduct.neg_tmul,
      eq_sub_of_add_eq (t x),eq_sub_of_add_eq (s y),TensorProduct.sub_tmul,TensorProduct.tmul_sub]
    abel

lemma tensor_closed (K N : CochainComplex (ModuleCat.{u} k) ℕ)
    {j : A →ₗ[k] total K} {l : B →ₗ[k] total N}
    (cj : ∀ x, δ K (j x) = 0) (cl : ∀ y, δ N (l y) = 0) (z : A ⊗[k] B) :
    dTensor K N (TensorProduct.map j l z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul x y => simp [dt,cj,cl]

lemma exact_of_reps {P : Dᵒᵖ ⥤ ModuleCat.{u} k} {Q : Eᵒᵖ ⥤ ModuleCat.{u} k}
    {j : H →ₗ[k] source U V P Q} {l : H →ₗ[k] dest U V P Q}
    (r : Represents (diff U V P Q) j) (s : Represents (outD U V P Q) l)
    (cj : ∀ x, diff U V P Q (j x) = 0)
    (compat : ∀ x, aw U V P Q (j x) = l x)
    (p : dest U V P Q →ₗ[k] H)
    (pl : ∀ x, p (l x) = x) (kill : ∀ y, p (outD U V P Q y) = 0) :
    Exact (cone U V P Q) := by
  let d₁ := diff U V P Q
  let d₂ := outD U V P Q
  let F := aw U V P Q
  have comm (x) : d₂ (F x) = F (d₁ x) := DFunLike.congr_fun (aw_comm U V P Q) x
  rintro ⟨x,y⟩ e
  change (-d₁ x,F x + d₂ y) = (0,0) at e
  obtain ⟨hx,hy⟩ := Prod.mk.inj e
  obtain ⟨z,w,hw⟩ := r x (neg_eq_zero.mp hx)
  change x = j z + d₁ w at hw
  have hz : z = 0 := by
    have h := congrArg p hy
    rw [hw,map_add,map_add F,← comm,map_add] at h
    change p (aw U V P Q (j z)) + p (d₂ (F w)) + p (d₂ y) = p 0 at h
    unfold d₂ at h
    simpa only [compat,pl,kill,map_zero,add_zero] using h
  rw [hz,map_zero,zero_add] at hw
  obtain ⟨u,v,hv⟩ := s (y + F w) (show d₂ (y + F w) = 0 by rw [map_add,comm,← hw,add_comm,hy])
  refine ⟨(j u - w,v),?_⟩
  change (-d₁ (j u - w),F (j u - w) + d₂ v) = (x,y)
  rw [map_sub,map_sub,sub_add_eq_add_sub]
  change (-(diff U V P Q (j u) - d₁ w),aw U V P Q (j u) + outD U V P Q v - F w) = (x,y)
  rw [cj,compat,← hv,add_sub_cancel_right,zero_sub,neg_neg,← hw]

variable {L : D} {M : E} {R S : ModuleCat.{u} k}
lemma aw_ins (a : Simplex P L R) (b : Simplex Q M S) (z : R ⊗[k] S) :
    aw U V P Q (TensorProduct.map (a.ins U) (b.ins V) z) =
      (combine a b).ins (pair U V) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul x y =>
    rw [TensorProduct.map_tmul,Simplex.ins,Simplex.ins,Simplex.ins,
      LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,aw_pure]
    apply congrArg (inc (joint U V P Q) 0)
    funext t
    exact congrArg₂ (fun x y => x ⊗ₜ[k] y)
      (a.res ((pair_le U V t).1.trans (tupleOpen_le U t (front 0 0))) x)
      (b.res ((pair_le U V t).2.trans (tupleOpen_le V t (back 0 0))) y)
end

lemma least {L : D} (h : ∃ i, L ≤ U i) : ∃ i, L ≤ U i ∧ ∀ j, L ≤ U j → i ≤ j := by
  classical
  let s := (Set.toFinite {i | L ≤ U i}).toFinset
  have mem (i) : i ∈ s ↔ L ≤ U i := Set.Finite.mem_toFinset _
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,hi,mi⟩ := Finset.exists_min_image s id ⟨j,(mem _).2 hj⟩
  exact ⟨i,(mem _).1 hi,fun r hr => mi r ((mem _).2 hr)⟩

lemma base_case (rect : ∀ i j, ∃ t, U i ≤ U t ∧ V j ≤ V t)
    (L : D) (hL : L ∈ support U) (R : ModuleCat.{u} k)
    (M : E) (hM : M ∈ support V) (S : ModuleCat.{u} k) :
    Exact (cone U V (sk L R) (sk M S)) := by
  let a := elementary L R
  let b := elementary M S
  let c := combine a b
  obtain ⟨i,hi,mi⟩ := least U (witness U hL)
  obtain ⟨j,hj,mj⟩ := least V (witness V hM)
  obtain ⟨t,ht,ht'⟩ := rect i j
  obtain ⟨r,hr,mr⟩ := least (pair U V) (L := (L,M)) ⟨t,And.intro (hi.trans ht) (hj.trans ht')⟩
  exact exact_of_reps U V
    (tensor_rep _ _ (a.contract U i hi mi) (b.contract V j hj mj)
      (b.closed V) (b.kills V j))
    (represents_of_hom _ _ (c.contract (pair U V) r hr mr))
    (tensor_closed _ _ (a.closed U) (b.closed V)) (aw_ins U V a b)
    (c.proj (pair U V) r) (c.retract (pair U V) r hr) (c.kills (pair U V) r)

/-- Rectangularity makes the ordered Alexander–Whitney comparison a
quasi-isomorphism for arbitrary coefficient diagrams. -/
theorem quasi {k D E I : Type u} [Field k] [CompleteLattice D] [CompleteLattice E]
    [LinearOrder I] [Finite I] (U : I → D) (V : I → E)
    (P : Dᵒᵖ ⥤ ModuleCat.{u} k) (Q : Eᵒᵖ ⥤ ModuleCat.{u} k)
    (rect : ∀ i j, ∃ t, U i ≤ U t ∧ V j ≤ V t) :
    let f := aw U V P Q
    let d := dTensor (cechComplex U P) (cechComplex V Q)
    let b := δ (joint U V P Q)
    (∀ y, b y = 0 → ∃ x z, d x = 0 ∧ y = f x + b z) ∧
    (∀ x, d x = 0 → ∀ z, f x = b z → ∃ w, d w = x) := by
  have h := reduction U V (base_case U V rect) P Q
  constructor
  · intro y hy
    obtain ⟨⟨x,z⟩,e⟩ := h (0,y) (show (-diff U V P Q 0,aw U V P Q 0 + outD U V P Q y) = (0,0) by
      rw [map_zero,map_zero,neg_zero,zero_add]; exact Prod.ext rfl hy)
    change (-diff U V P Q x,aw U V P Q x + outD U V P Q z) = (0,y) at e
    exact ⟨x,z,neg_eq_zero.mp (Prod.mk.inj e).1,(Prod.mk.inj e).2.symm⟩
  · intro x hx z hz
    obtain ⟨⟨w,v⟩,e⟩ := h (x,-z) (show (-diff U V P Q x,aw U V P Q x + outD U V P Q (-z)) = (0,0) by
      change diff U V P Q x = 0 at hx
      change aw U V P Q x = outD U V P Q z at hz
      rw [hx,neg_zero,hz,map_neg,add_neg_cancel])
    change (-diff U V P Q w,aw U V P Q w + outD U V P Q v) = (x,-z) at e
    exact ⟨-w,(map_neg _ w).trans (Prod.mk.inj e).1⟩

end GeoVolumeTwo.KunnethAWQuasi
