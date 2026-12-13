import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopHorizontalScalars

/-!
Analytification of finite locally free modules for the Spencer comparison.
We record a section by its pointwise coordinates in every algebraic frame
through the point. Faithfulness of analytic evaluation makes the coefficients
unique. Requiring expansions over all subopens gives a sheaf by gluing these
coefficients. On each frame, a comparison induces a map out of this sheaf
by replacing each basis section by its image. Agreement on all algebraic
sections makes these maps independent of the frame.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace GeoVolumeTwo.Spencer
open Analytification Differential AnalyticD
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace ScalarPull
open CategoryTheory.Limits

section
variable {Y : Scheme.{0}} {M : Y.Modules}
abbrev line (Y : Scheme.{0}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

lemma globalBasis {I : Type} [Fintype I]
    (e : M ≅ SheafOfModules.free (R := Y.ringCatSheaf) I) :
    ∃ b : I → Γ(M,⊤), ∀ W : Y.Opens, Function.Bijective
      (fun c : I → Γ(Y,W) => ∑ i, c i • M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op (b i)) := by
  classical
  let g : I → (line Y ⟶ M) := fun i => SheafOfModules.ιFree i ≫ e.inv
  let p : I → (M ⟶ line Y) := fun j => e.hom ≫ Sigma.desc (f := fun _ : I => line Y)
    (fun i => if i = j then 𝟙 _ else 0)
  have gp (i j : I) : g i ≫ p j = if i = j then 𝟙 _ else 0 := by
    dsimp [g,p]
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact Sigma.ι_comp_desc (f := fun _ : I => line Y) _ _
  have total : ∑ i, p i ≫ g i = 𝟙 M := by
    apply (cancel_epi e.inv).mp
    apply Sigma.hom_ext (f := fun _ : I => line Y)
    intro i
    rw [← Category.assoc, ← Category.assoc]
    change g i ≫ _ = g i ≫ _
    simp [Preadditive.comp_sum, ← Category.assoc, gp, ite_comp]
  refine ⟨fun i => (g i).app ⊤ (1 : Γ(Y,⊤)), fun W => ?_⟩
  have nat (i : I) : M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
      ((g i).app ⊤ (1 : Γ(Y,⊤))) = (g i).app W (1 : Γ(Y,W)) := by
    have a := (g i).mapPresheaf.naturality (homOfLE (show W ≤ ⊤ from le_top)).op
    change _ = _
    have z := congr($(a) (1 : Γ(Y,⊤)))
    change (g i).app W (Y.presheaf.map _ (1 : Γ(Y,⊤))) = _ at z
    rw [map_one] at z
    exact z.symm
  simp only [nat]
  let P : I → Γ(M,W) →ₗ[Γ(Y,W)] Γ(Y,W) := fun i => ((p i).val.app (op W)).hom
  have delta (i j : I) : P j ((g i).app W (1 : Γ(Y,W))) = if i = j then 1 else 0 := by
    have h := congr($(gp i j).app W (1 : Γ(Y,W)))
    split_ifs at h ⊢ <;> exact h
  constructor
  · intro c d h
    funext j
    have z := congrArg (P j) h
    simpa [map_sum,delta] using z
  · intro s
    refine ⟨fun i => P i s, ?_⟩
    let : (Scheme.Modules.toPresheafOfModules Y).Additive :=
      inferInstanceAs (SheafOfModules.forget Y.ringCatSheaf).Additive
    let F := Scheme.Modules.toPresheafOfModules Y ⋙ PresheafOfModules.evaluation Y.ringCatSheaf.obj (op W)
    have h := congrArg F.map total
    rw [F.map_sum,F.map_id] at h
    have t := congr($(h).hom s)
    simp only [ModuleCat.hom_sum,LinearMap.sum_apply] at t
    refine (Finset.sum_congr rfl fun i _ => ?_).trans t
    have a := (g i).app_smul (U := W) (P i s) (1 : Γ(Y,W))
    change (g i).app W (P i s * (1 : Γ(Y,W))) = _ at a
    rw [mul_one] at a
    exact a.symm
end

variable {X : Space} {A : LeftModule X}
structure Frame (A : LeftModule X) where
  U : X.left.Opens
  d : ℕ
  b : Fin d → Sections A U
  bij : ∀ W (i : W ≤ U), Function.Bijective (fun c : Fin d → Γ(X.left,W) =>
      ∑ j, c j • rest A i (b j))

lemma frames (hf : IsFiniteLocallyFree A.M) (x : X.left) :
    ∃ q : Frame A, x ∈ q.U := by
  obtain ⟨U,hx,d,⟨e⟩⟩ := hf x
  obtain ⟨b,hb⟩ := globalBasis (M := A.M.restrict U.ι) e
  let V := U.ι ''ᵁ ⊤
  refine ⟨⟨V,d,fun i => b (ULift.up i),?_⟩, show x ∈ V by simpa [V]⟩
  intro W h
  obtain ⟨Z,rfl⟩ : ∃ Z, U.ι ''ᵁ Z = W :=
    ⟨U.ι ⁻¹ᵁ W, by rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι,inf_eq_right.mpr (h.trans U.ι_image_top.le)]⟩
  let a := U.ι.appIso Z
  let f : (Fin d → Γ(X.left,U.ι ''ᵁ Z)) → (ULift (Fin d) → Γ(U.toScheme,Z)) :=
    fun c j => a.hom (c j.down)
  have bf : Function.Bijective f := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun c i => a.inv (c ⟨i⟩),?_,?_⟩
    · intro c; funext i; simp [f]
    · intro c; funext i; simp [f]
  have H := (hb Z).comp bf
  convert! H using 1
  funext c
  change _ = ∑ j : ULift (Fin d), f c j • _
  rw [← Equiv.sum_comp (Equiv.ulift.symm : Fin d ≃ ULift (Fin d))]
  exact Finset.sum_congr rfl fun i _ =>
    Scheme.Modules.smul_restrictAppIso_inv_apply U.ι A.M Z (c i) (rest A h (b ⟨i⟩))

variable {U U' : X.left.Opens}
lemma rest2 (i : U' ≤ U) {W : X.left.Opens} (j : W ≤ U') (s : Sections A U) :
    rest A j (rest A i s) = rest A (j.trans i) s := by
  unfold rest
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma rest1 (s : Sections A U) : rest A le_rfl s = s := by
  change A.M.presheaf.map (𝟙 (op U)) s = s
  rw [A.M.presheaf.map_id]; rfl

def Frame.coord (q : Frame A) (h : U ≤ q.U) :
    Sections A U ≃ₗ[Γ(X.left,U)] (Fin q.d → Γ(X.left,U)) :=
  (LinearEquiv.ofBijective
    (show (Fin q.d → Γ(X.left,U)) →ₗ[Γ(X.left,U)] Sections A U from
      { toFun := fun c => ∑ j, c j • rest A h (q.b j)
        map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
        map_smul' := by intros; simp [Finset.smul_sum,mul_smul] })
    (q.bij U h)).symm

lemma Frame.expand (q : Frame A) (h : U ≤ q.U) (s : Sections A U) :
    ∑ j, q.coord h s j • rest A h (q.b j) = s := (q.coord h).symm_apply_apply s

lemma Frame.coeff_res (q : Frame A) (h : U ≤ q.U) (i : U' ≤ U) (s : Sections A U) (j) :
    q.coord (i.trans h) (rest A i s) j =
      X.left.presheaf.map (homOfLE i).op (q.coord h s j) := by
  apply congrFun (f := q.coord (i.trans h) (rest A i s))
    (g := fun k => X.left.presheaf.map (homOfLE i).op (q.coord h s k)) _ j
  apply (q.bij U' (i.trans h)).injective
  dsimp only
  rw [q.expand]
  have a := congrArg (rest A i) (q.expand h s)
  unfold rest at *
  simp only [map_sum,Scheme.Modules.map_smul] at a
  refine a.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

variable [Fact (good X)] {B : AnalyticFunctor} {O : Functions (An X)}
  {r : RegularMap X B O} {V W : Opens (An X)}

def valAt (_r : RegularMap X B O) (x : An X) (hx : underlying (X := X) x ∈ U) :
    Γ(X.left,U) →+* ℂ :=
  ((B.O X).ev x).comp (((B.O X).reg x).comp (X.left.presheaf.germ U _ hx).hom)

lemma val_res (r : RegularMap X B O) (x : An X) (i : U' ≤ U)
    (hx : underlying (X := X) x ∈ U') (s : Γ(X.left,U)) :
    valAt r x hx (X.left.presheaf.map (homOfLE i).op s) = valAt r x (i hx) s := by
  simp only [valAt,RingHom.comp_apply,TopCat.Presheaf.germ_res_apply]

def domain (_r : RegularMap X B O) (U : X.left.Opens) : Opens (An X) :=
  ⟨{x | underlying (X := X) x ∈ U}, by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨_,_,h⟩ := (B.O X).regular x U hx 0
    exact h.mono fun y hy => hy.choose⟩

structure Probe (A : LeftModule X) (x : An X) where
  q : Frame A
  hx : underlying (X := X) x ∈ q.U
  j : Fin q.d

abbrev Raw (A : LeftModule X) (V : Opens (An X)) := ∀ x : V, Probe A x.val → ℂ
def cutRaw (i : W ≤ V) (s : Raw A V) : Raw A W := fun x => s ⟨x.val,i x.property⟩

def lift (r : RegularMap X B O) (A : LeftModule X) (h : Above X V U) :
    Sections A U →+ Raw A V where
  toFun s x t := valAt r x.val (U := U ⊓ t.q.U) ⟨h x,t.hx⟩
    (t.q.coord inf_le_right (rest A inf_le_left s) t.j)
  map_zero' := by funext x t; simp [rest]
  map_add' := by intros; funext x t; simp [rest]

lemma lift_nat (h : Above X V U) (k : Above X W U') (i : U' ≤ U) (j : W ≤ V)
    (s : Sections A U) :
    cutRaw j (lift r A h s) = lift r A k (rest A i s) := by
  funext x t
  let l : U' ⊓ t.q.U ≤ U ⊓ t.q.U := inf_le_inf i le_rfl
  have e := t.q.coeff_res (show U ⊓ t.q.U ≤ t.q.U from inf_le_right) l
    (rest A inf_le_left s) t.j
  rw [rest2] at e
  simp only [cutRaw,lift,AddMonoidHom.coe_mk,ZeroHom.coe_mk,rest2]
  rw [e,val_res]

lemma lift_mul (h : Above X V U) (s : Sections A U) (f : Γ(X.left,U)) (x : V)
    (t : Probe A x.val) :
    lift r A h (f • s) x t = O.ev V (r.pull h f) x * lift r A h s x t := by
  simp only [lift,AddMonoidHom.coe_mk,ZeroHom.coe_mk,rest,Scheme.Modules.map_smul,
    map_smul,Pi.smul_apply,smul_eq_mul,map_mul,val_res]
  rw [r.value]; rfl

lemma lift_delta (q : Frame A) (h : Above X V q.U) (x : V) (i j : Fin q.d) :
    lift r A h (q.b i) x ⟨q,h x,j⟩ = if i = j then 1 else 0 := by
  let l : q.U ⊓ q.U ≤ q.U := inf_le_left
  have a : q.coord l (rest A l (q.b i)) = fun k => if i = k then 1 else 0 := by
    apply (q.bij _ l).injective
    dsimp only
    rw [q.expand]
    simp
  change valAt r x.val (U := q.U ⊓ q.U) ⟨h x,h x⟩ (q.coord l (rest A l (q.b i)) j) = _
  rw [a]
  split <;> simp_all only [map_one,map_zero,↓reduceIte]

def expr (r : RegularMap X B O) (q : Frame A) (h : Above X V q.U)
    (c : Fin q.d → Sec O.F V) : Raw A V :=
  fun x t => ∑ i, O.ev V (c i) x * lift r A h (q.b i) x t

lemma expr_inj (q : Frame A) (h : Above X V q.U) : Function.Injective (expr r q h) := by
  intro c d e
  funext j
  apply O.faithful
  funext x
  have a := congrArg (fun z : Raw A V => z x ⟨q,h x,j⟩) e
  simpa [expr,lift_delta] using a

omit [Fact (good X)] in
lemma lower (h : Above X V U) (i : W ≤ V) : Above X W U :=
  fun x => h ⟨x.val,i x.property⟩

lemma expr_res (q : Frame A) (h : Above X V q.U) (i : W ≤ V)
    (c : Fin q.d → Sec O.F V) :
    cutRaw i (expr r q h c) = expr r q (lower h i) (fun j => restrict O.F i (c j)) := by
  funext x t
  simp only [cutRaw,expr,O.natural]
  rfl

def space (r : RegularMap X B O) (A : LeftModule X) (V : Opens (An X)) :
    Submodule ℂ (Raw A V) where
  carrier := {s | ∀ W (i : W ≤ V) (q : Frame A) (h : Above X W q.U),
    ∃ c, expr r q h c = cutRaw i s}
  zero_mem' := by
    intro W i q h
    exact ⟨0,by funext x t; simp [expr,cutRaw]⟩
  add_mem' := by
    intro s z hs hz W i q h
    obtain ⟨c,hc⟩ := hs W i q h
    obtain ⟨d,hd⟩ := hz W i q h
    refine ⟨c+d,?_⟩
    change _ = cutRaw i s + cutRaw i z
    rw [← hc,← hd]
    funext x t
    simp [expr,add_mul,Finset.sum_add_distrib]
  smul_mem' := by
    intro a s hs W i q h
    obtain ⟨c,hc⟩ := hs W i q h
    refine ⟨a • c,?_⟩
    change _ = a • cutRaw i s
    rw [← hc]
    funext x t
    simp [expr,mul_assoc,Finset.mul_sum]

def rst (r : RegularMap X B O) (A : LeftModule X) (i : W ≤ V) :
    space r A V →ₗ[ℂ] space r A W where
  toFun s := ⟨cutRaw i s.val,fun Z j q h => s.property Z (j.trans i) q h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pre (r : RegularMap X B O) (A : LeftModule X) : (An X).Presheaf Vec where
  obj V := ModuleCat.of ℂ (space r A V.unop)
  map i := ModuleCat.ofHom (rst r A (leOfHom i.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

lemma member {ι : Type} (D : ι → Opens (An X)) (s : Raw A (iSup D))
    (hs : ∀ i, cutRaw (le_iSup D i) s ∈ space r A (D i)) :
    s ∈ space r A (iSup D) := by
  intro W k q h
  let L := fun i => W ⊓ D i
  have l (i) : L i ≤ W := inf_le_left
  have cover : W ≤ iSup L := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (k hx)
    exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩
  choose c hc using fun i => hs i (L i) inf_le_right q (lower h (l i))
  have compat (j : Fin q.d) : TopCat.Presheaf.IsCompatible O.F.obj L (fun i => c i j) := by
    intro i m
    let a : L i ⊓ L m ≤ L i := inf_le_left
    let b : L i ⊓ L m ≤ L m := inf_le_right
    have e : cutRaw a (expr r q (lower h (l i)) (c i)) =
        cutRaw b (expr r q (lower h (l m)) (c m)) := by rw [hc,hc]; rfl
    rw [expr_res,expr_res] at e
    exact congrFun (expr_inj q _ e) j
  choose d hd using fun j => (O.F.existsUnique_gluing' L W (fun i => homOfLE (l i))
    cover (fun i => c i j) (compat j)).exists
  refine ⟨d,?_⟩
  funext x t
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (cover x.property)
  have eq : cutRaw (l i) (expr r q h d) = cutRaw (l i) (cutRaw k s) := by
    rw [expr_res,show (fun j => restrict O.F (l i) (d j)) = c i from funext (fun j => hd j i),hc]
    rfl
  exact congrArg (fun z : Raw A (L i) => z ⟨x.val,hi⟩ t) eq

def sheaf (r : RegularMap X B O) (A : LeftModule X) : Sh (An X) := by
  refine ⟨pre r A,(TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr ?_⟩
  intro ι D f hf
  let z : ∀ i, space r A (D i) := f
  choose j hj using fun x : ↥(iSup D) => Opens.mem_iSup.mp x.property
  let s : Raw A (iSup D) := fun x => (z (j x)).val ⟨x.val,hj x⟩
  have eq (i) : cutRaw (le_iSup D i) s = (z i).val := by
    funext x t
    let y : ↥(iSup D) := ⟨x.val,le_iSup D i x.property⟩
    exact congrArg (fun a : space r A (D (j y) ⊓ D i) =>
      a.val ⟨x.val,hj y,x.property⟩ t) (hf (j y) i)
  have m := member (r := r) D s fun i => by rw [eq]; exact (z i).property
  refine ⟨(⟨s,m⟩ : space r A (iSup D)),fun i => Subtype.ext (eq i),?_⟩
  intro a ha
  apply Subtype.ext
  funext x t
  exact congrArg (fun b : space r A (D (j x)) => b.val ⟨x.val,hj x⟩ t) (ha (j x))

def scale (r : RegularMap X B O) (A : LeftModule X) (f : Sec O.F V) :
    Module.End ℂ (space r A V) where
  toFun s := ⟨fun x t => O.ev V f x * s.val x t, by
    intro W i q h
    obtain ⟨c,hc⟩ := s.property W i q h
    refine ⟨fun j => O.mul (restrict O.F i f) (c j),?_⟩
    funext x t
    change _ = O.ev V f ⟨x.val,i x.property⟩ * cutRaw i s.val x t
    rw [← hc]
    simp [expr,O.product,O.natural,mul_assoc,Finset.mul_sum]⟩
  map_add' a b := by apply Subtype.ext; funext x t; exact mul_add _ _ _
  map_smul' c a := by
    apply Subtype.ext
    funext x t
    exact mul_left_comm _ c _

def scalar (r : RegularMap X B O) (A : LeftModule X) :
    Sec O.F V →ₗ[ℂ] Module.End ℂ (space r A V) where
  toFun := scale r A
  map_add' a b := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x t
    change O.ev V (a+b) x * _ = O.ev V a x * _ + O.ev V b x * _
    rw [map_add,Pi.add_apply,add_mul]
  map_smul' c a := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x t
    change O.ev V (c • a) x * _ = c * (O.ev V a x * _)
    rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]

def bundle (r : RegularMap X B O) (A : LeftModule X) : OModule O where
  F := sheaf r A
  mul := scalar r A
  unit V := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x t
    change O.ev V (O.one V) x * _ = _
    rw [O.unit,Pi.one_apply,one_mul]; rfl
  product {V} f g := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x t
    change O.ev V (O.mul f g) x * _ = _
    rw [O.product,Pi.mul_apply,mul_assoc]; rfl
  natural {V W} i f s := by
    apply Subtype.ext
    funext x t
    change _ = O.ev W (restrict O.F i f) x * _
    rw [O.natural]; rfl

def vector (r : RegularMap X B O) (h : Above X V U) (s : Sections A U)
    (q : Frame A) (k : Above X V q.U) (j : Fin q.d) : Sec O.F V :=
  r.pull (U := U ⊓ q.U) (V := V) (fun x => ⟨h x,k x⟩)
    (q.coord inf_le_right (rest A inf_le_left s) j)

lemma lift_member (h : Above X V U) (s : Sections A U) : lift r A h s ∈ space r A V := by
  intro W i q k
  let a : Above X W (U ⊓ q.U) := fun x => ⟨lower h i x,k x⟩
  refine ⟨vector r (lower h i) s q k,?_⟩
  rw [lift_nat h a inf_le_left i,← q.expand (show U ⊓ q.U ≤ q.U from inf_le_right)
    (rest A inf_le_left s),map_sum]
  funext x t
  simp only [expr,Finset.sum_apply, lift_mul,vector]
  apply Finset.sum_congr rfl
  intro j _
  have l := lift_nat (r := r) (A := A) k a inf_le_right le_rfl (q.b j)
  rw [← l]; rfl

def canonical (r : RegularMap X B O) (A : LeftModule X) : Comparison r A (bundle r A) where
  pull h :=
    { toFun := fun s => (⟨lift r A h s,lift_member h s⟩ : space r A _)
      map_zero' := Subtype.ext (map_zero (lift r A h))
      map_add' := fun s t => Subtype.ext (map_add (lift r A h) s t) }
  scalar h f s := Subtype.ext (funext fun x => funext fun t => lift_mul h s f x t)
  natural h k i j s := Subtype.ext (lift_nat h k i j s)

variable {E G : OModule O}
def comb (a : Comparison r A E) (q : Frame A) (h : Above X V q.U)
    (c : Fin q.d → Sec O.F V) := ∑ j, E.mul (c j) (a.pull h (q.b j))

lemma comb_val (q : Frame A) (h : Above X V q.U) (c : Fin q.d → Sec O.F V) :
    (show space r A V from comb (canonical r A) q h c).val = expr r q h c := by
  unfold comb
  rw [Submodule.coe_sum]
  funext x t
  simp only [Finset.sum_apply]
  rfl

lemma comb_bij (q : Frame A) (h : Above X V q.U) :
    Function.Bijective (comb (canonical r A) q h) := by
  constructor
  · intro c d e
    apply expr_inj q h (r := r)
    rw [← comb_val,← comb_val,e]
  · intro s
    obtain ⟨c,hc⟩ := (show space r A V from s).property V le_rfl q h
    exact ⟨c,Subtype.ext ((comb_val q h c).trans hc)⟩

omit [Fact (good X)] in
lemma res_id (F : Sh (An X)) (s : Sec F V) : restrict F le_rfl s = s := by
  change F.obj.map (𝟙 (op V)) s = _
  rw [F.obj.map_id]; rfl

omit [Fact (good X)] in
lemma res_comp (F : Sh (An X)) {Z : Opens (An X)} (i : W ≤ V) (j : Z ≤ W)
    (s : Sec F V) : restrict F j (restrict F i s) = restrict F (j.trans i) s := by
  unfold restrict
  rw [← ConcreteCategory.comp_apply,← F.obj.map_comp]; rfl

lemma pull_res (a : Comparison r A E) (h : Above X V U) (i : W ≤ V)
    (s : Sections A U) :
    restrict E.F i (a.pull h s) = a.pull (lower h i) s := by
  rw [a.natural h (lower h i) le_rfl i,rest1]

lemma comb_res (a : Comparison r A E) (q : Frame A) (h : Above X V q.U)
    (c : Fin q.d → Sec O.F V) (i : W ≤ V) :
    restrict E.F i (comb a q h c) = comb a q (lower h i) (fun j => restrict O.F i (c j)) := by
  simp only [comb,map_sum,E.natural]
  apply Finset.sum_congr rfl
  intro j _
  rw [pull_res a h i]

lemma comb_vector (a : Comparison r A E) (h : Above X V U) (s : Sections A U)
    (q : Frame A) (k : Above X V q.U) :
    comb a q k (vector r h s q k) = a.pull h s := by
  let l : Above X V (U ⊓ q.U) := fun x => ⟨h x,k x⟩
  have e := a.natural h l inf_le_left le_rfl s
  rw [res_id,← q.expand (show U ⊓ q.U ≤ q.U from inf_le_right) (rest A inf_le_left s),
    map_sum] at e
  refine Eq.trans ?_ e.symm
  apply Finset.sum_congr rfl
  intro j _
  have z := a.natural k l inf_le_right le_rfl (q.b j)
  rw [res_id] at z
  rw [a.scalar,← z]
  rfl

def combination (a : Comparison r A E) (q : Frame A) (h : Above X V q.U) :
    (Fin q.d → Sec O.F V) →ₗ[ℂ] Sec E.F V where
  toFun := comb a q h
  map_add' := by intros; simp [comb,Finset.sum_add_distrib]
  map_smul' := by intros; simp [comb,Finset.smul_sum]

lemma comb_mul (a : Comparison r A E) (q : Frame A) (h : Above X V q.U)
    (f : Sec O.F V) (c : Fin q.d → Sec O.F V) :
    E.mul f (comb a q h c) = comb a q h (fun j => O.mul f (c j)) := by
  simp only [comb,map_sum,E.product,Module.End.mul_apply]

variable (b : Comparison r A G)

def localMap (q : Frame A) (h : Above X V q.U) :
    Sec (bundle r A).F V →ₗ[ℂ] Sec G.F V :=
  (combination b q h).comp (LinearEquiv.ofBijective
    (combination (canonical r A) q h) (comb_bij q h)).symm.toLinearMap

lemma local_comb (q : Frame A) (h : Above X V q.U) (c : Fin q.d → Sec O.F V) :
    localMap b q h (comb (canonical r A) q h c) = comb b q h c := by
  let e := LinearEquiv.ofBijective (combination (canonical r A) q h) (comb_bij q h)
  change combination b q h (e.symm (e c)) = _
  rw [e.symm_apply_apply]; rfl

lemma local_mul (q : Frame A) (h : Above X V q.U) (f : Sec O.F V) (s) :
    localMap b q h ((bundle r A).mul f s) = G.mul f (localMap b q h s) := by
  obtain ⟨c,rfl⟩ := (comb_bij (r := r) q h).surjective s
  rw [comb_mul,local_comb,local_comb,comb_mul]

lemma local_pull (q : Frame A) (h : Above X V q.U) (k : Above X V U) (s : Sections A U) :
    localMap b q h ((canonical r A).pull k s) = b.pull k s := by
  rw [← comb_vector (canonical r A) k s q h,local_comb,comb_vector]

lemma local_agree (q p : Frame A) (h : Above X V q.U) (k : Above X V p.U) (s) :
    localMap b q h s = localMap b p k s := by
  obtain ⟨c,rfl⟩ := (comb_bij (r := r) q h).surjective s
  rw [local_comb]
  simp only [comb,map_sum,local_mul,local_pull]

lemma local_res (q : Frame A) (h : Above X V q.U) (i : W ≤ V) (s) :
    restrict G.F i (localMap b q h s) =
      localMap b q (lower h i) (restrict (bundle r A).F i s) := by
  obtain ⟨c,rfl⟩ := (comb_bij (r := r) q h).surjective s
  rw [local_comb,comb_res,comb_res,local_comb]

def patch (r : RegularMap X B O) (V : Opens (An X)) (q : Frame A) := V ⊓ domain r q.U
lemma above (r : RegularMap X B O) (V : Opens (An X)) (q : Frame A) :
    Above X (patch r V q) q.U := fun x => x.property.2

lemma cover (r : RegularMap X B O) (hf : IsFiniteLocallyFree A.M) (V : Opens (An X)) :
    V ≤ ⨆ q : Frame A, patch r V q := by
  intro x hx
  obtain ⟨q,hq⟩ := frames hf (underlying (X := X) x)
  exact Opens.mem_iSup.mpr ⟨q,hx,hq⟩

variable (hf : IsFiniteLocallyFree A.M)
include hf in
lemma glue (s : Sec (bundle r A).F V) :
    ∃ t : Sec G.F V, ∀ q : Frame A,
      restrict G.F (show patch r V q ≤ V from inf_le_left) t =
      localMap b q (above r V q) (restrict (bundle r A).F inf_le_left s) := by
  apply ExistsUnique.exists
  apply G.F.existsUnique_gluing' (patch r V) V (fun _ => homOfLE inf_le_left) (cover r hf V)
  intro q p
  let Z := patch r V q ⊓ patch r V p
  let i : Z ≤ patch r V q := inf_le_left
  let j : Z ≤ patch r V p := inf_le_right
  change restrict G.F i (localMap b q _ _) = restrict G.F j (localMap b p _ _)
  rw [local_res,local_res]
  erw [res_comp (bundle r A).F inf_le_left i s,res_comp (bundle r A).F inf_le_left j s]
  apply local_agree

include hf in
lemma eq_patch (F : Sh (An X)) (r : RegularMap X B O) {s t : Sec F V}
    (e : ∀ q : Frame A, restrict F (show patch r V q ≤ V from inf_le_left) s =
      restrict F inf_le_left t) : s = t :=
  F.eq_of_locally_eq' (patch r V) V (fun _ => homOfLE inf_le_left) (cover r hf V) s t e

def glueMap (hf : IsFiniteLocallyFree A.M) :
    Sec (bundle r A).F V →ₗ[ℂ] Sec G.F V where
  toFun s := (glue b hf s).choose
  map_add' s t := by
    apply eq_patch hf G.F r
    intro q
    rw [map_add]
    erw [(glue b hf (s+t)).choose_spec q,(glue b hf s).choose_spec q,(glue b hf t).choose_spec q,map_add,map_add]
  map_smul' c s := by
    apply eq_patch hf G.F r
    intro q
    rw [map_smul]
    erw [(glue b hf (c • s)).choose_spec q,(glue b hf s).choose_spec q,map_smul,map_smul]
    rfl

include hf
lemma on_patch (q : Frame A) (s : Sec (bundle r A).F V) :
    restrict G.F (show patch r V q ≤ V from inf_le_left) (glueMap b hf s) =
    localMap b q (above r V q) (restrict (bundle r A).F inf_le_left s) :=
  (glue b hf s).choose_spec q

lemma on_sub (q : Frame A) (h : Above X W q.U) (i : W ≤ V) (s : Sec (bundle r A).F V) :
    restrict G.F i (glueMap b hf s) =
    localMap b q h (restrict (bundle r A).F i s) := by
  have j : W ≤ patch r V q := le_inf i (fun x hx => h ⟨x,hx⟩)
  have l : patch r V q ≤ V := inf_le_left
  rw [← res_comp G.F l j,on_patch,local_res]
  erw [res_comp (bundle r A).F l j s]

def morphism (hf : IsFiniteLocallyFree A.M) : (bundle r A).F ⟶ G.F := by
  refine ⟨{ app := fun U => ModuleCat.ofHom (glueMap (V := U.unop) b hf)
            naturality := ?_ }⟩
  intro U V i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let k := leOfHom i.unop
  change glueMap b hf (restrict (bundle r A).F k s) = restrict G.F k (glueMap b hf s)
  apply eq_patch hf G.F r
  intro q
  let l : patch r V.unop q ≤ V.unop := inf_le_left
  erw [on_patch,res_comp G.F k l,on_sub b hf q (above r V.unop q)]
  erw [res_comp (bundle r A).F k l s]

lemma morphism_mul (f : Sec O.F V) (s) :
    glueMap b hf ((bundle r A).mul f s) = G.mul f (glueMap b hf s) := by
  apply eq_patch hf G.F r
  intro q
  erw [on_patch,G.natural,on_patch,(bundle r A).natural,local_mul]
  rfl

lemma morphism_pull (h : Above X V U) (s : Sections A U) :
    glueMap b hf ((canonical r A).pull h s) = b.pull h s := by
  apply eq_patch hf G.F r
  intro q
  erw [on_patch,pull_res b h,pull_res (canonical r A) h,local_pull]
  rfl

omit hf in
lemma map_comb {a : Comparison r A E} (f : E.F ⟶ G.F)
    (fm : ∀ V (g : Sec O.F V) s, f.hom.app (op V) (E.mul g s) =
      G.mul g (f.hom.app (op V) s))
    (fp : ∀ U V (h : Above X V U) s, f.hom.app (op V) (a.pull h s) = b.pull h s)
    (q : Frame A) (h : Above X V q.U) (c) :
    f.hom.app (op V) (comb a q h c) = comb b q h c := by
  unfold comb
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [fm,fp]

theorem universal (r : RegularMap X B O) : ScalarExtension (canonical r A) := by
  intro G b
  refine ⟨morphism b hf,⟨fun _ => morphism_mul b hf,fun _ _ => morphism_pull b hf⟩,?_⟩
  intro f h
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro s
  change f.hom.app (op V.unop) s = glueMap b hf s
  apply eq_patch hf G.F r
  intro q
  let i : patch r V.unop q ≤ V.unop := inf_le_left
  have e := ConcreteCategory.congr_hom (f.hom.naturality (homOfLE i).op) s
  erw [on_patch]
  refine e.symm.trans ?_
  change f.hom.app (op (patch r V.unop q)) (restrict (bundle r A).F i s) = _
  obtain ⟨c,hc⟩ := (comb_bij (r := r) q (above r V.unop q)).surjective
    (restrict (bundle r A).F i s)
  erw [← hc,local_comb,map_comb b f h.1 h.2]

lemma transport (a : Comparison r A E) (ha : ScalarExtension a)
    (q : Frame A) (h : Above X V q.U) : Function.Bijective (comb a q h) := by
  obtain ⟨f,⟨fm,fp⟩,_⟩ := ha (bundle r A) (canonical r A)
  obtain ⟨g,⟨gm,gp⟩,_⟩ := universal hf r E a
  have inv : f ≫ g = 𝟙 E.F := by
    apply (ha E a).unique
    · constructor
      · intro W u s
        change g.hom.app (op W) (f.hom.app (op W) (E.mul u s)) =
          E.mul u (g.hom.app (op W) (f.hom.app (op W) s))
        rw [fm,gm]
      · intro U W k s
        change g.hom.app (op W) (f.hom.app (op W) (a.pull k s)) = _
        rw [fp,gp]
    · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  constructor
  · intro c d e
    apply (comb_bij (r := r) q h).injective
    rw [← map_comb (canonical r A) f fm fp,← map_comb (canonical r A) f fm fp,e]
  · intro s
    obtain ⟨c,hc⟩ := (comb_bij (r := r) q h).surjective (f.hom.app (op V) s)
    refine ⟨c,?_⟩
    rw [← map_comb a g gm gp,hc]
    exact congrArg (fun u : E.F ⟶ E.F => u.hom.app (op V) s) inv
end ScalarPull

open ScalarPull
theorem pulledBasis : Specs.GeoVolumeTwo.DopHorizontalScalars.pulledBasis := by
  intro X inst n hs hn B O ho r A hf E a ha x
  obtain ⟨q,hx⟩ := frames hf (underlying (X := X) x)
  let h : Above X (domain r q.U) q.U := fun y => y.property
  refine ⟨q.U,hx,q.d,q.b,q.bij,domain r q.U,hx,h,?_⟩
  intro W i
  simp_rw [pull_res a h i]
  exact transport hf a ha q (lower h i)

theorem extendScalars : Specs.GeoVolumeTwo.DopHorizontalScalars.extendScalars := by
  intro X inst n hs hn B O ho r A hf
  refine ⟨⟨bundle r A,canonical r A,universal hf r⟩,?_⟩
  intro E a ha x
  obtain ⟨U,_,d,b,_,V,hx,h,hb⟩ := pulledBasis X n hs hn B O ho r A hf E a ha x
  exact ⟨V,hx,d,fun j => a.pull h (b j),hb⟩

end GeoVolumeTwo.Spencer
