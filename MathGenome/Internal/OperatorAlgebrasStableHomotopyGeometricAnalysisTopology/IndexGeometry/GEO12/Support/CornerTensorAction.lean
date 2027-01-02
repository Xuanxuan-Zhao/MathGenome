import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CornerTensorAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftAveraging

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace IndexGeometry.GEO12.CornerTensorAction
open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
open Psi LiftBundleGeometry LiftAveraging

variable {d : BundleData} (J : ProductAction d) (C : Coeff d.Z d.E' d.R)
local notation "pt" => d.Z.enter J.i
local notation "T" => C.total
private lemma mem (x : d.X) : x ∈ d.P.U J.i := by rw [J.globalChart]; trivial

private lemma back (m : d.M) : pt (d.Z.leave J.i m) = m :=
  Results.enter_leave d.Z J.i m (mem J _)

private lemma forth (x : d.X) (y : d.F) : d.Z.leave J.i (pt (x,y)) = (x,y) := by
  obtain ⟨e,hs,_,hf,hg⟩ := Results.charts d.Z J.i
  rw [← hf, ← hg]
  exact e.left_inv' (by rw [hs]; exact ⟨mem J x,trivial⟩)

private def tensor (x : d.X) (y : d.F) (u : d.E'.fiber x) (v : d.V'.fiber y) :
    C.total.fiber (pt (x,y)) :=
  (rows C J.i x y x).symm (fun k => d.E'.coord x x u k • v)

private lemma pureTensor (x : d.X) (y : d.F) (u : d.E'.fiber x) (v : d.V'.fiber y) :
    Pure C J.i x (mem J x) y (tensor J C x y u v) u v := by
  apply pure_of_rows C J.i x _ y _ _ _ x
  intro k
  simp [tensor]

private lemma eqTensor (x : d.X) (y : d.F) (w : C.total.fiber (pt (x,y)))
    (u : d.E'.fiber x) (v : d.V'.fiber y) (h : Pure C J.i x (mem J x) y w u v) :
    w = tensor J C x y u v := by
  apply (rows C J.i x y x).injective
  unfold tensor
  rw [LinearEquiv.apply_symm_apply]
  exact funext (pure_rows C J.i x _ y w u v h x)

private lemma tensorCongr {x x' : d.X} {y y' : d.F} (ex : x = x') (ey : y = y')
    {u : d.E'.fiber x} {v : d.V'.fiber y} {u' : d.E'.fiber x'} {v' : d.V'.fiber y'}
    (eu : HEq u u') (ev : HEq v v') :
    HEq (tensor J C x y u v) (tensor J C x' y' u' v') := by
  subst x' y'
  rw [eq_of_heq eu,eq_of_heq ev]

private def localMap (g : J.group.G) (x : d.X) (y : d.F) :
    C.total.fiber (pt (x,y)) ≃ₗ[ℂ] C.total.fiber (pt (J.x.act g x,J.y.act g y)) :=
  (columns C J.i x (mem J x) y y).trans <|
  (LinearEquiv.piCongrRight fun _ => J.e'.map g x).trans <|
  (columns C J.i _ (mem J _) y y).symm.trans <|
  (rows C J.i _ y x).trans <|
  (LinearEquiv.piCongrRight fun _ => J.f'.map g y).trans <|
  (rows C J.i _ _ x).symm

private lemma localTensor (g : J.group.G) (x : d.X) (y : d.F)
    (u : d.E'.fiber x) (v : d.V'.fiber y) :
    localMap J C g x y (tensor J C x y u v) =
      tensor J C _ _ (J.e'.map g x u) (J.f'.map g y v) := by
  let w := (columns C J.i _ (mem J (J.x.act g x)) y y).symm
    (fun l => J.e'.map g x (columns C J.i x (mem J x) y y (tensor J C x y u v) l))
  have hw : Pure C J.i _ (mem J _) y w (J.e'.map g x u) v := by
    apply pure_of_columns C J.i _ _ y _ _ _ y
    intro l
    unfold w
    rw [LinearEquiv.apply_symm_apply,columns_apply,pureTensor J C x y u v,map_smul]
  apply eqTensor
  apply pure_of_rows C J.i _ _ _ _ _ _ x
  intro k
  change rows C J.i _ _ x ((rows C J.i _ _ x).symm
    (fun j => J.f'.map g y (rows C J.i _ y x w j))) k = _
  rw [LinearEquiv.apply_symm_apply,pure_rows C J.i _ _ y w _ _ hw,map_smul]

private lemma descend {A B : Type} (f : A → B) (r : B → A)
    (hf : Function.LeftInverse r f) (hr : Function.RightInverse r f)
    (W : B → Type) (v : ∀ a, W (f a)) :
    ∃ w : ∀ b, W b, ∀ a, w (f a) = v a := by
  refine ⟨fun b => hr b ▸ v (r b), fun a => ?_⟩
  apply eq_of_heq
  exact (eqRec_heq (hr (f a)) (v (r (f a)))).trans (by rw [show r (f a) = a from hf a])

private lemma maps (g : J.group.G) :
    ∃ A : ∀ m, C.total.fiber m ≃ₗ[ℂ] C.total.fiber (J.z.act g m),
      ∀ x y u v, HEq (A (pt (x,y)) (tensor J C x y u v))
        (tensor J C _ _ (J.e'.map g x u) (J.f'.map g y v)) := by
  obtain ⟨A,hA⟩ := descend pt (d.Z.leave J.i) (fun p => forth J p.1 p.2) (back J)
    (fun m => C.total.fiber m ≃ₗ[ℂ] C.total.fiber (J.z.act g m))
    (fun p => (localMap J C g p.1 p.2).trans (reindex T (J.product g p.1 p.2).symm))
  refine ⟨A, fun x y u v => ?_⟩
  rw [hA,LinearEquiv.trans_apply,localTensor,reindex_apply]
  exact eqRec_heq _ _

private lemma onTensors (x : d.X) (y : d.F) {m n : d.M} (h : m = n)
    (A : C.total.fiber (pt (x,y)) ≃ₗ[ℂ] C.total.fiber m)
    (B : C.total.fiber (pt (x,y)) ≃ₗ[ℂ] C.total.fiber n)
    (law : ∀ u v, HEq (A (tensor J C x y u v)) (B (tensor J C x y u v)))
    (w : C.total.fiber (pt (x,y))) : HEq (A w) (B w) := by
  subst n
  apply heq_of_eq
  let R := rows C J.i x y x
  rw [expand_fiber R w,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [tensor,basisVector,LinearEquiv.apply_symm_apply,R] using
    eq_of_heq (law (basisVector d.E' x j) (R w j))

private def act (g : J.group.G) := (maps J C g).choose

private lemma actTensor (g : J.group.G) (x : d.X) (y : d.F) (u : d.E'.fiber x)
    (v : d.V'.fiber y) : HEq (act J C g (pt (x,y)) (tensor J C x y u v))
        (tensor J C _ _ (J.e'.map g x u) (J.f'.map g y v)) :=
  (maps J C g).choose_spec x y u v

private lemma actCongr (g : J.group.G) {m n : d.M} (h : m = n)
    {w : C.total.fiber m} {w' : C.total.fiber n} (hw : HEq w w') :
    HEq (act J C g m w) (act J C g n w') := by
  subst n
  rw [eq_of_heq hw]

private lemma actOne (m : d.M) (w : C.total.fiber m) : HEq (act J C 1 m w) w := by
  obtain ⟨⟨x,y⟩,rfl⟩ : ∃ p, pt p = m := ⟨_,back J m⟩
  refine onTensors J C x y (J.z.one _) (act J C 1 _) (LinearEquiv.refl ℂ _) ?_ w
  intro u v
  exact (actTensor J C 1 x y u v).trans
    (tensorCongr J C (J.x.one x) (J.y.one y) (J.e'.one x u) (J.f'.one y v))

private lemma actMul (g h : J.group.G) (m : d.M) (w : C.total.fiber m) :
    HEq (act J C (g*h) m w) (act J C g _ (act J C h m w)) := by
  obtain ⟨⟨x,y⟩,rfl⟩ : ∃ p, pt p = m := ⟨_,back J m⟩
  refine onTensors J C x y (J.z.mul g h _) (act J C (g*h) _)
    ((act J C h _).trans (act J C g _)) ?_ w
  intro u v
  refine (actTensor J C (g*h) x y u v).trans ((tensorCongr J C (J.x.mul g h x)
    (J.y.mul g h y) (J.e'.mul g h x u) (J.f'.mul g h y v)).trans ?_)
  exact ((actCongr J C g (J.product h x y) (actTensor J C h x y u v)).trans
    (actTensor J C g _ _ _ _)).symm

local notation "Param" => J.group.G × d.M
local notation "I₀" => J.group.G.model.prod d.M.model
local notation "Arr" => Fin d.E'.rank → Fin d.V'.rank → ℂ

private def cell {n m : ℕ} (i : Fin n) (j : Fin m) : Fin n → Fin m → ℂ :=
  fun k l => (Pi.single i 1 : Fin n → ℂ) k * (Pi.single j 1 : Fin m → ℂ) l

private lemma arraySmooth {n m r : ℕ} (p : Param)
    (L : Param → (Fin n → Fin m → ℂ) ≃ₗ[ℂ] (Fin r → ℂ))
    (v : Param → Fin n → Fin m → ℂ) (j : Fin r)
    (hv : ∀ k l, ContMDiffAt I₀ 𝓘(ℝ, ℂ) ∞ (fun q => v q k l) p)
    (hL : ∀ k l, ContMDiffAt I₀ 𝓘(ℝ, ℂ) ∞ (fun q => L q (cell k l) j) p) :
    ContMDiffAt I₀ 𝓘(ℝ, ℂ) ∞ (fun q => L q (v q) j) p := by
  have e (q : Param) : L q (v q) j =
      ∑ k, ∑ l, v q k l * L q (cell k l) j := by
    have h : v q = ∑ k, ∑ l, v q k l • cell k l := by
      funext a b
      simp [Finset.sum_apply,cell,Pi.single_apply]
    conv_lhs => rw [h]
    simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  simp_rw [e]
  apply ContMDiffAt.sum
  intro k _
  apply ContMDiffAt.sum
  intro l _
  let _ := smoothMul ℂ
  exact (hv k l).mul (hL k l)

private abbrev frame (a : d.X) (b : d.F) (x : d.X) (y : d.F) :
    C.total.fiber (pt (x,y)) ≃ₗ[ℂ] (Arr) :=
  C.frame a b (d.P.sec J.i x) y

private lemma frameTensor (a : d.X) (b : d.F) (x : d.X) (y : d.F)
    (u : d.E'.fiber x) (v : d.V'.fiber y) :
    frame J C a b x y (tensor J C x y u v) =
      fun k l => d.E'.coord a x u k * d.V'.coord b y v l := by
  funext k l
  change d.V'.coord b y (rows C J.i x y a _ k) l = _
  rw [pure_rows C J.i x _ y _ u v (pureTensor J C x y u v),map_smul,Pi.smul_apply]
  rfl

private lemma coordTensor (g : J.group.G) (x : d.X) (y : d.F)
    (u : d.E'.fiber x) (v : d.V'.fiber y) (c : d.M) :
    C.total.coord c _ (act J C g (pt (x,y)) (tensor J C x y u v)) =
    C.total.coord c _ (tensor J C _ _ (J.e'.map g x u) (J.f'.map g y v)) := by
  rw [← reindex_coord (E := T) (J.product g x y)]
  congr 1
  apply eq_of_heq
  rw [reindex_apply]
  exact (eqRec_heq _ _).trans (actTensor J C g x y u v)

private lemma arrayEntry (g : J.group.G) (x : d.X) (y : d.F)
    (a a' : d.X) (b b' : d.F) (c : d.M) (k : Fin d.E'.rank) (l : Fin d.V'.rank) :
    C.total.coord c _ (act J C g (pt (x,y)) ((frame J C a b x y).symm (cell k l))) =
    C.total.coord c _ ((frame J C a' b' (J.x.act g x) (J.y.act g y)).symm
      (fun i j => d.E'.coord a' _ (J.e'.map g x ((d.E'.coord a x).symm (Pi.single k 1))) i *
        d.V'.coord b' _ (J.f'.map g y ((d.V'.coord b y).symm (Pi.single l 1))) j)) := by
  let u := (d.E'.coord a x).symm (Pi.single k 1)
  let v := (d.V'.coord b y).symm (Pi.single l 1)
  have e : (frame J C a b x y).symm (cell k l) = tensor J C x y u v := by
    apply (frame J C a b x y).injective
    rw [LinearEquiv.apply_symm_apply,frameTensor]
    simp [u,v]; rfl
  rw [e,coordTensor,← frameTensor J C,LinearEquiv.symm_apply_apply]

private lemma frameNhds (a : d.X) (b : d.F) (c : d.M) (h : pt (a,b) ∈ C.total.patch c) :
    {p : d.X × d.F | p.1 ∈ d.P.U J.i ∧ p.1 ∈ d.E'.patch a ∧ p.2 ∈ d.V'.patch b ∧
      pt p ∈ C.total.patch c} ∈ 𝓝 (a,b) := by
  have hs : Continuous (pt) := (contMDiffOn_univ.mp (by
    exact (Results.enter_smooth d.Z J.i).mono (show (univ : Set (d.X × d.F)) ⊆ _
      from fun p _ => ⟨mem J p.1,trivial⟩))).continuous
  exact (((d.P.opened J.i).preimage continuous_fst).inter
    (((d.E'.opened a).preimage continuous_fst).inter
    (((d.V'.opened b).preimage continuous_snd).inter
    ((C.total.opened c).preimage hs)))).mem_nhds
      ⟨mem J a,d.E'.covers a,d.V'.covers b,h⟩

private lemma smoothEntry (p : Param) (x : Param → d.X) (y : Param → d.F)
    (hx : ContMDiffAt I₀ d.X.model ∞ x p) (hy : ContMDiffAt I₀ d.F.model ∞ y p)
    (c : d.M) (hc : pt (J.x.act p.1 (x p), J.y.act p.1 (y p)) ∈ C.total.patch c)
    (k : Fin d.E'.rank) (l : Fin d.V'.rank) (j : Fin C.total.rank) :
    ContMDiffAt I₀ 𝓘(ℝ,ℂ) ∞ (fun q : Param =>
      C.total.coord c _ (act J C q.1 (pt (x q,y q))
        ((frame J C (x p) (y p) (x q) (y q)).symm (cell k l))) j) p := by
  let a := J.x.act p.1 (x p)
  let b := J.y.act p.1 (y p)
  let X := fun q : Param => J.x.act q.1 (x q)
  let Y := fun q : Param => J.y.act q.1 (y q)
  have hX : ContMDiffAt I₀ d.X.model ∞ X p :=
    J.x.smooth.contMDiffAt.comp p (contMDiffAt_fst.prodMk hx)
  have hY : ContMDiffAt I₀ d.F.model ∞ Y p :=
    J.y.smooth.contMDiffAt.comp p (contMDiffAt_fst.prodMk hy)
  simp_rw [arrayEntry J C _ _ _ _ a _ b]
  refine arraySmooth J p (fun q => (frame J C a b (X q) (Y q)).symm.trans
    (C.total.coord c _)) (fun q i t =>
      d.E'.coord a _ (J.e'.map q.1 (x q) ((d.E'.coord (x p) (x q)).symm (Pi.single k 1))) i *
      d.V'.coord b _ (J.f'.map q.1 (y q) ((d.V'.coord (y p) (y q)).symm (Pi.single l 1))) t)
    j ?_ ?_
  · intro i t
    let _ := smoothMul ℂ
    exact ((LiftMeanOrbit.entry_smooth J.e' (x p) a i (Pi.single k 1)
      (g := p.1) (d.E'.covers _) (d.E'.covers a)).comp p (contMDiffAt_fst.prodMk hx)).mul
      ((LiftMeanOrbit.entry_smooth J.f' (y p) b t (Pi.single l 1)
      (g := p.1) (d.V'.covers _) (d.V'.covers b)).comp p (contMDiffAt_fst.prodMk hy))
  · intro i t
    exact (((Results.compatible d.Z C J.i a b c).2 (cell i t) j).contMDiffAt
      (frameNhds J C a b c hc)).comp p (hX.prodMk hY)

private lemma actSmooth (a b : d.M) (u : Fin C.total.rank → ℂ) (j : Fin C.total.rank) :
    ContMDiffOn I₀ 𝓘(ℝ,ℂ) ∞
      (fun p : Param => C.total.coord b _ (act J C p.1 p.2 ((C.total.coord a p.2).symm u)) j)
      {p | p.2 ∈ C.total.patch a ∧ J.z.act p.1 p.2 ∈ C.total.patch b} := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  let s := fun q : Param => d.Z.leave J.i q.2
  let x := fun q => (s q).1
  let y := fun q => (s q).2
  have hs : ContMDiffAt I₀ (d.X.model.prod d.F.model) ∞ s p :=
    ((Results.leave_smooth d.Z J.i).contMDiffAt
      ((Results.region_open d.Z J.i).mem_nhds (show p.2 ∈ d.Z.region J.i from mem J _))).comp p
      contMDiffAt_snd
  have he (q : Param) : pt (x q,y q) = q.2 := back J q.2
  let R := fun q => frame J C (x p) (y p) (x q) (y q)
  let L := fun q : Param => (R q).symm.trans
    ((act J C q.1 (pt (x q,y q))).trans (C.total.coord b _))
  let v := fun q => R q ((C.total.coord a _).symm u)
  have e (q : Param) : C.total.coord b _ (act J C q.1 q.2 ((C.total.coord a q.2).symm u)) j =
      L q (v q) j := by
    unfold L v
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply]
    exact congrArg (fun m => C.total.coord b _ (act J C q.1 m ((C.total.coord a m).symm u)) j)
      (he q).symm
  simp_rw [e]
  apply arraySmooth J p L v j
  · intro k l
    exact (((Results.compatible d.Z C J.i (x p) (y p) a).1 u k l).contMDiffAt
      (frameNhds J C (x p) (y p) a (by rw [he]; exact hp.1))).comp p hs
  · intro k l
    exact smoothEntry J C p x y hs.fst hs.snd b (by
      rw [← J.product,he]; exact hp.2) k l j

theorem existsAction : Spec.existsAction := by
  intro d _ J C
  refine ⟨⟨act J C,actOne J C,actMul J C,actSmooth J C⟩,?_⟩
  intro g x y w u v h
  rw [eqTensor J C x y w u v h]
  have e : reindex C.total (J.product g x y)
      (act J C g _ (tensor J C x y u v)) =
      tensor J C _ _ (J.e'.map g x u) (J.f'.map g y v) := by
    apply eq_of_heq
    rw [reindex_apply]
    exact (eqRec_heq _ _).trans (actTensor J C g x y u v)
  rw [reindex_apply] at e
  exact (show Pure C J.i _ (mem J _) _ _ _ _ from e.symm ▸ pureTensor J C _ _ (J.e'.map g x u) (J.f'.map g y v))

end IndexGeometry.GEO12.CornerTensorAction
