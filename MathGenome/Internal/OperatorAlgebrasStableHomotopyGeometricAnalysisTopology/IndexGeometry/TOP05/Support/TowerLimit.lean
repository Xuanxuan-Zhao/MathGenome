import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TowerLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Tower
import Mathlib.GroupTheory.Index
import Mathlib.Order.Filter.AtTopBot.Finite

noncomputable section
open JointGeometry.StableExact.Specs CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.TowerLimit
open IndexGeometry.TOP05.Sequential TheoriesSpec AdamsSpec TowerSpec TowerSpec.Multiplication Couples TowerLimitSpec
open TowerRealization.FilteredSmash (naturalIso)
open private onSequential transportExact from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams
universe u
set_option maxHeartbeats 1500000
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X}
  {T : Quotients D} (L : Completion T)

lemma connecting {A B C : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : Triangle P f g) (j : ℤ) :
    ∃ d : group C (j+1) ⟶ group A j,
      Function.Exact ((homotopy (j+1)).map g) d ∧ Function.Exact d ((homotopy j).map f) := by
  obtain ⟨U,V,w,a,b,c,l,r⟩ := h
  let K : TowerSpec.Cone P f g := ⟨U,V,w,a,b,c,l,r⟩
  obtain ⟨hs,hseq,_⟩ := StableCones.exactness.{u}
  let e := onSequential P
  let a' := (homotopy j).mapIso K.a ≪≫ (e j).app _
  let c' := (homotopy (j+1)).mapIso K.c ≪≫ (e (j+1)).app _
  let d := stablePiMap (convenientBoundary K.w).hom (j+1) ≫
    (hs.choose K.U.obj j).inv
  have eq : delta K hs e (j+1) j rfl ≫ a'.hom = c'.hom ≫ d := by
    change (c'.hom ≫ d ≫ a'.inv) ≫ a'.hom = _
    erw [Category.assoc c'.hom,Category.assoc d,a'.inv_hom_id,Category.comp_id]
    rfl
  exact ⟨_,transportExact _ _ _ _ _ c' a' (naturalIso K.right _ (e _)) eq
    (((hseq K.w).2 j).2.1),transportExact _ _ _ _ c' a' _ eq
      (naturalIso K.left _ (e _)) (((hseq K.w).2 j).2.2)⟩


section Systems
variable {G : ℕ → Type u} (f : ∀ s, G (s+1) → G s)

def drop (s : ℕ) : (n : ℕ) → G (s+n) → G s
  | 0 => id
  | n+1 => fun x => drop s n (f (s+n) x)

def Reach (s n : ℕ) := Set.range (drop f s n)
def Stable (s : ℕ) (x : G s) := ∀ n, x ∈ Reach f s n

lemma reach_step (s n : ℕ) : Reach f s (n+1) = f s '' Reach f (s+1) n := by
  have e (x : G (s+(n+1))) : drop f s (n+1) x =
      f s (drop f (s+1) n (cast (congrArg G (by omega : s+(n+1) = s+1+n)) x)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change drop f s (n+1) (f _ x) = _
      rw [ih]
      have aux {a b : ℕ} (e : a = b) (z : G (a+1)) :
          cast (congrArg G e) (f a z) = f b (cast (congrArg G (congrArg Nat.succ e)) z) := by
        subst b
        rfl
      rw [aux (by omega : s+(n+1) = s+1+n)]
      rfl
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,⟨_,rfl⟩,(e y).symm⟩
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    refine ⟨cast (congrArg G (by omega : s+1+n = s+(n+1))) y,?_⟩
    rw [e,cast_cast,cast_eq]

lemma reach_mono (s : ℕ) : Antitone (Reach f s) := by
  apply antitone_nat_of_succ_le
  rintro n _ ⟨x,rfl⟩
  exact ⟨f (s+n) x,rfl⟩

def Regular := (∀ s, Finite (G s)) ∨ ∃ N, ∀ s ≥ N, Function.Surjective (f s)

lemma stationary (h : Regular f) (s : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ x ∈ Reach f s n, Stable f s x := by
  rcases h with h|⟨N,h⟩
  · have := h s
    apply Filter.eventually_atTop.1
    apply Filter.eventually_all.2
    intro x
    by_cases hx : Stable f s x
    · exact Filter.Eventually.of_forall fun _ _ => hx
    unfold Stable at hx
    push Not at hx
    obtain ⟨m,hm⟩ := hx
    exact Filter.eventually_atTop.2 ⟨m,fun n hn e => (hm (reach_mono f s hn e)).elim⟩
  · refine ⟨N,fun n hn x hx m => ?_⟩
    rcases le_total m n with e|e
    · exact reach_mono f s e hx
    induction m, e using Nat.le_induction with
    | base => exact hx
    | succ m hm ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := h (s+m) (by omega) y
      exact ⟨z,by change drop f s m (f _ z) = x; rw [hz,hy]⟩


lemma sectionThrough (h : ∀ s, Function.Surjective (f s)) (p : ℕ) (x : G p) :
    ∃ b : ∀ s, G s, b p = x ∧ ∀ s, f s (b (s+1)) = b s := by
  induction p generalizing G with
  | zero =>
    choose g hg using h
    let b : ∀ s, G s := Nat.rec x g
    exact ⟨b,rfl,fun s => hg s (b s)⟩
  | succ p ih =>
    obtain ⟨b,hb,e⟩ := ih (G := fun s => G (s+1)) (fun s => f (s+1)) (fun s => h (s+1)) x
    exact ⟨fun s => Nat.casesOn (motive := G) s (f 0 (b 0)) b,hb,fun
      | 0 => rfl
      | s+1 => e s⟩

lemma through (h : Regular f) (p : ℕ) (x : G p) (hx : Stable f p x) :
    ∃ b : ∀ s, G s, b p = x ∧ ∀ s, f s (b (s+1)) = b s := by
  let H := fun s => {y // Stable f s y}
  let g : ∀ s, H (s+1) → H s := fun s y => ⟨f s y.val,by
    intro n
    cases n with
    | zero => exact ⟨_,rfl⟩
    | succ n => rw [reach_step]; exact ⟨_,y.property n,rfl⟩⟩
  have hg (s) : Function.Surjective (g s) := by
    intro y
    obtain ⟨N,hN⟩ := stationary f h (s+1)
    have e := y.property (N+1)
    rw [reach_step] at e
    obtain ⟨z,hz,ez⟩ := e
    exact ⟨⟨z,hN N le_rfl _ hz⟩,Subtype.ext ez⟩
  obtain ⟨b,hb,e⟩ := sectionThrough g hg p ⟨x,hx⟩
  exact ⟨fun s => (b s).val,congrArg Subtype.val hb,fun s => congrArg Subtype.val (e s)⟩

lemma solve [∀ s, Nonempty (G s)] (h : Regular f) :
    ∃ b : ∀ s, G s, ∀ s, f s (b (s+1)) = b s := by
  obtain ⟨N,hN⟩ := stationary f h 0
  let x := Classical.ofNonempty (α := G (0+N))
  obtain ⟨b,_,hb⟩ := through f h 0 _ (hN N le_rfl _ ⟨x,rfl⟩)
  exact ⟨b,hb⟩
end Systems


variable (T) in
lemma qIso (j : ℤ) (s : ℕ) (h : Subsingleton (group (stage F X s) j))
    (k : Subsingleton (group (stage F X s) (j-1))) :
    Function.Bijective ((homotopy j).map (T.q s)) := by
  constructor
  · intro x y e
    obtain ⟨z,hz⟩ := (Adams.triangleExact (T.cofiber s) j (x-y)).mp
      (by rw [map_sub,e,sub_self])
    rw [h.elim z 0,map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · have aux (d : ℤ) (e : j = d+1) (u : Subsingleton (group (stage F X s) d)) :
        Function.Surjective ((homotopy j).map (T.q s)) := by
      subst j
      obtain ⟨δ,hd,_⟩ := connecting (T.cofiber s) d
      exact fun x => (hd x).mp (u.elim _ _)
    exact aux (j-1) (by omega) k

variable (T) in
lemma eventuallyIso (h : Bounded F X) (j : ℤ) :
    ∃ N : ℕ, ∀ s ≥ N, Function.Bijective ((homotopy j).map (T.q s)) := by
  obtain ⟨a,ha⟩ := h j
  obtain ⟨b,hb⟩ := h (j-1)
  exact ⟨max a b,fun s hs => qIso T j s (ha s (by omega)).1 (hb s (by omega)).1⟩

lemma zeroStage (T : Quotients D) (j : ℤ) (x : group (T.obj 0) j) : x = 0 := by
  suffices ∀ i, ∀ y : group (T.obj 0) (i+1), y = 0 by
    have a := this (j-1)
    rw [sub_add_cancel] at a
    exact a x
  intro i y
  obtain ⟨δ,hδ,h⟩ := connecting (T.cofiber 0) i
  have e : (homotopy i).map (toInput D 0) (δ y) = 0 := (h _).mpr ⟨y,rfl⟩
  change (homotopy i).map (𝟙 X) (δ y) = 0 at e
  erw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at e
  obtain ⟨z,rfl⟩ := (hδ _).mp e
  exact (Adams.triangleExact (T.cofiber 0) (i+1) z).mpr
    ⟨z,by change (homotopy _).map (𝟙 X) z = z; rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]⟩

lemma finiteStage (T : Quotients D) (h : FiniteLayers F X) (s : ℕ) (j : ℤ) :
    Finite (group (T.obj s) j) := by
  induction s with
  | zero =>
    have : Subsingleton (group (T.obj 0) j) :=
      ⟨fun x y => (zeroStage T j x).trans (zeroStage T j y).symm⟩
    infer_instance
  | succ s ih =>
    let g := ((homotopy j).map (T.down s)).hom
    apply g.finite_iff_finite_ker_range.mpr
    refine ⟨?_,Finite.of_injective (fun x : g.range => x.val) Subtype.val_injective⟩
    have := h s j
    let f : group (layer F X s) j → g.ker := fun x =>
      ⟨_,(Adams.triangleExact (T.successive s) j _).mpr ⟨x,rfl⟩⟩
    apply Finite.of_surjective f
    intro x
    obtain ⟨y,hy⟩ := (Adams.triangleExact (T.successive s) j x.val).mp x.property
    exact ⟨y,Subtype.ext hy⟩

abbrev changeStage (T : Quotients D) (j : ℤ) (s : ℕ) :
    group (T.obj (s+1)) j → group (T.obj s) j := (homotopy j).map (T.down s)

lemma regular (T : Quotients D) (h : FiniteLayers F X ∨ Bounded F X) (j : ℤ) :
    Regular (G := fun s => group (T.obj s) j) (changeStage T j) := by
  rcases h with h|h
  · exact .inl fun s => finiteStage T h s j
  obtain ⟨N,hN⟩ := eventuallyIso T h j
  refine .inr ⟨N,fun s hs x => ?_⟩
  obtain ⟨y,rfl⟩ := (hN s hs).2 x
  refine ⟨(homotopy j).map (T.q (s+1)) y,?_⟩
  unfold changeStage
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,T.comm]

lemma vanishes (T : Quotients D) (h : FiniteLayers F X ∨ Bounded F X) :
    derivedVanishes T := by
  intro j a
  let f := fun s x => a s + changeStage T j s x
  have hf : Regular (G := fun s => group (T.obj s) j) f := by
    rcases regular T h j with k|⟨N,k⟩
    · exact .inl k
    refine .inr ⟨N,fun s hs x => ?_⟩
    obtain ⟨y,hy⟩ := k s hs (x-a s)
    exact ⟨y,by unfold f; rw [hy]; abel⟩
  obtain ⟨b,hb⟩ := solve (G := fun s => group (T.obj s) j) f hf
  exact ⟨b,fun s => sub_eq_iff_eq_add.mpr (hb s).symm⟩


lemma productPi (j : ℤ) (a : ∀ s, group (T.obj s) j) :
    ∃! x : group L.prod j, ∀ s, (homotopy j).map (L.pr s) x = a s := by
  obtain ⟨S,_,v,hv⟩ := Tower.sphereTests P j
  choose f hf using fun s => (hv _).2 (a s)
  obtain ⟨g,hg,ug⟩ := L.product _ f
  refine ⟨(homotopy j).map g v,fun s => ?_,?_⟩
  · rw [← ConcreteCategory.comp_apply,← Functor.map_comp,hg]
    exact hf s
  intro y hy
  obtain ⟨k,rfl⟩ := (hv _).2 y
  have e : k = g := ug _ fun s => (hv _).1 (by
    dsimp
    rw [Functor.map_comp,ConcreteCategory.comp_apply,hy]
    exact (hf s).symm)
  rw [e]

lemma diffPi (j : ℤ) (x : group L.prod j) (s : ℕ) :
    (homotopy j).map (L.pr s) ((homotopy j).map L.diff x) =
      (homotopy j).map (L.pr s) x -
        changeStage T j s ((homotopy j).map (L.pr (s+1)) x) := by
  let := L.add
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  let : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  let : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  let : HasBinaryProducts Ho.{u} := Adjunction.hasLimitsOfShape_of_equivalence P.comparison.inverse
  let : HasBinaryBiproducts Ho.{u} := HasBinaryBiproducts.of_hasBinaryProducts
  obtain ⟨S,_,v,hv⟩ := Tower.sphereTests P j
  obtain ⟨g,rfl⟩ := (hv _).2 x
  let ev : (_ ⟶ T.obj s) →+ group (T.obj s) j :=
    AddMonoidHom.mk' (fun f => (homotopy j).map f v) (Triangles.addEval (homotopy j) _ v hv _)
  have e := map_sub ev (g ≫ L.pr s) (g ≫ L.pr (s+1) ≫ T.down s)
  change (homotopy j).map (_ - _) v = (homotopy j).map _ v - (homotopy j).map _ v at e
  rw [← Preadditive.comp_sub,← L.formula] at e
  simp only [Functor.map_comp,ConcreteCategory.comp_apply] at e
  exact e

lemma prodExt (j : ℤ) (x y : group L.prod j)
    (h : ∀ s, (homotopy j).map (L.pr s) x = (homotopy j).map (L.pr s) y) : x = y :=
  (productPi L j (fun s => (homotopy j).map (L.pr s) y)).unique h (fun _ => rfl)

lemma milnor (h : derivedVanishes T) : Milnor L := by
  intro j a ha
  obtain ⟨y,hy,_⟩ := productPi L j a
  have e : (homotopy j).map L.diff y = 0 := by
    apply prodExt L j
    intro s
    rw [diffPi,hy,hy,map_zero]
    exact sub_eq_zero.mpr (ha s).symm
  obtain ⟨x,hx⟩ := (Adams.triangleExact L.limit j y).mp e
  refine ⟨x,fun s => by rw [Functor.map_comp,ConcreteCategory.comp_apply,hx,hy],?_⟩
  intro z hz
  have ez : (homotopy j).map L.into (z-x) = 0 := by
    rw [map_sub,hx,sub_eq_zero]
    apply prodExt L j
    intro s
    rw [hy,← ConcreteCategory.comp_apply,← Functor.map_comp,hz]
  obtain ⟨δ,hd,he⟩ := connecting L.limit j
  obtain ⟨w,hw⟩ := (he _).mp ez
  obtain ⟨b,hb⟩ := h (j+1) (fun s => (homotopy (j+1)).map (L.pr s) w)
  obtain ⟨u,hu,_⟩ := productPi L (j+1) b
  apply sub_eq_zero.mp
  rw [← hw]
  apply (hd w).mpr
  refine ⟨u,prodExt L _ _ _ (fun s => ?_)⟩
  rw [diffPi,hu,hu]
  exact hb s


abbrev res (j : ℤ) (s : ℕ) := (homotopy j).map (L.into ≫ L.pr s)

lemma compat (j : ℤ) (x : group L.target j) (s : ℕ) :
    changeStage T j s (res L j (s+1) x) = res L j s x := by
  have e := diffPi L j ((homotopy j).map L.into x) s
  rw [(Adams.triangleExact L.limit j _).mpr ⟨x,rfl⟩, map_zero] at e
  simp only [res,Functor.map_comp,ConcreteCategory.comp_apply]
  exact (sub_eq_zero.mp e.symm).symm

lemma descendPi (T : Quotients D) (j : ℤ) (s n : ℕ) (x : group (T.obj (s+n)) j) :
    (homotopy j).map (AdamsSpec.descend T s n) x =
      drop (G := fun s => group (T.obj s) j) (changeStage T j) s n x := by
  induction n with
  | zero => rw [AdamsSpec.descend,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]; rfl
  | succ n ih =>
    rw [AdamsSpec.descend,Functor.map_comp,ConcreteCategory.comp_apply,ih]
    rfl

lemma restrictPi (j : ℤ) (x : group L.target j) (s n : ℕ) :
    (homotopy j).map (AdamsSpec.descend T s n) (res L j (s+n) x) = res L j s x := by
  induction n with
  | zero => rw [AdamsSpec.descend,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]; rfl
  | succ n ih =>
    rw [AdamsSpec.descend,Functor.map_comp,ConcreteCategory.comp_apply]
    exact (congrArg ((homotopy j).map (AdamsSpec.descend T s n)) (compat L j x (s+n))).trans ih

lemma strong (h : FiniteLayers F X ∨ Bounded F X) (m : Milnor L) : StrongConvergence L := by
  refine ⟨vanishes T h, fun j => ⟨fun x => zeroStage T j _,?_,?_,?_,?_⟩⟩
  · intro s x hx
    change res L j (s+1) x = 0 at hx
    change res L j s x = 0
    rw [← compat,hx]
    exact map_zero _
  · intro x hx
    exact (m j (fun _ => 0) (fun _ => map_zero _)).unique hx (fun _ => map_zero _)
  · intro a ha
    have e (s : ℕ) : changeStage T j s (res L j (s+1) (a (s+1))) = res L j s (a s) := by
      rw [compat]
      have k : res L j s (a (s+1) - a s) = 0 := ha s
      rwa [map_sub,sub_eq_zero] at k
    obtain ⟨x,hx,_⟩ := m j (fun s => res L j s (a s)) e
    refine ⟨x,fun s => ?_⟩
    change res L j s (x - a s) = 0
    rw [map_sub,hx,sub_self]
  · intro s z
    constructor
    · rintro ⟨⟨y,hy⟩,hz⟩
      have st : Stable (G := fun s => group (T.obj s) j) (changeStage T j) (s+1) z := by
        intro n
        obtain ⟨w,hw⟩ := hz n
        rw [descendPi] at hw
        exact ⟨w,hw⟩
      obtain ⟨b,hb,eb⟩ := through (G := fun s => group (T.obj s) j) _ (regular T h j) _ _ st
      obtain ⟨x,hx,_⟩ := m j b eb
      have e : res L j (s+1) x = z := (hx _).trans hb
      refine ⟨x,?_,e⟩
      change res L j s x = 0
      rw [← compat,e]
      exact (Adams.triangleExact (T.successive s) j z).mpr ⟨y,hy⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(Adams.triangleExact (T.successive s) j _).mp ?_,
        fun n => ⟨_,restrictPi L j x (s+1) n⟩⟩
      exact (compat L j x s).trans hx


lemma compareRes (j : ℤ) (s : ℕ) (x : group X j) :
    res L j s ((homotopy j).map L.compare x) = (homotopy j).map (T.q s) x := by
  unfold res
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,L.compatible]

lemma input (h : Bounded F X) (m : Milnor L) : InputComparison L := by
  intro j
  obtain ⟨N,hN⟩ := eventuallyIso T h j
  refine ⟨⟨?_,?_⟩,⟨N,hN⟩,fun s x => ?_⟩
  · intro x y e
    apply (hN N le_rfl).1
    rw [← compareRes L,← compareRes L,e]
  · intro y
    obtain ⟨x,hx⟩ := (hN N le_rfl).2 (res L j N y)
    have e : res L j N ((homotopy j).map L.compare x) = res L j N y :=
      (compareRes L _ _ _).trans hx
    refine ⟨x,(m j (fun s => res L j s y) (compat L j y)).unique ?_ (fun _ => rfl)⟩
    intro s
    change res L j s _ = _
    rcases le_total s N with hs|hs
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
      rw [← restrictPi L j _ s n,e,restrictPi]
    · obtain ⟨z,hz⟩ := (hN s hs).2 (res L j s y)
      have eq := (compareRes L j s z).trans hz
      have ex : x = z := by
        obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
        apply (hN N le_rfl).1
        rw [hx,← compareRes L j N z,← restrictPi L j _ N n,← eq,restrictPi]
      rw [ex,eq]
  · change res L j s ((homotopy j).map L.compare x) = 0 ↔ _
    rw [compareRes]
    exact Adams.triangleExact (T.cofiber s) j x

theorem convergence : TowerLimitSpec.convergence.{u} := by
  intro P E R F X D T L h
  have m := milnor L (vanishes T h)
  exact ⟨finiteStage T,m,strong L h m,fun k => input L k m⟩


theorem pages : TowerLimitSpec.pages.{u} := by
  intro P E R F X D
  constructor
  · obtain ⟨_,A,U,_⟩ := Tower.multiplicative F
    exact ⟨A X D,⟨U X D⟩⟩
  intro V U h p n
  obtain ⟨N,hN⟩ := stationary (G := fun s => group (V.quot.obj s) (-n))
    _ (regular V.quot h (-n)) (p+1)
  refine ⟨max N p,fun t ht => ?_⟩
  have hp : p ≤ t := by omega
  have cyc (a : V.cpl.E p n) : Z V.cpl t p n a ↔ ∀ r, Z V.cpl r p n a := by
    refine ⟨fun ha r => ?_,fun e => e t⟩
    obtain ⟨w,hw⟩ := (U.cycles p t n a).mp ha
    rw [descendPi] at hw
    obtain ⟨v,hv⟩ := hN t (by omega) _ ⟨w,hw⟩ r
    exact (U.cycles p r n a).mpr ⟨v,(descendPi _ _ _ _ _).trans hv⟩
  refine ⟨hp,cyc,?_,U.inj p t n hp,?_⟩
  · intro a
    refine ⟨fun e => ⟨t,e⟩,?_⟩
    rintro ⟨r,hr⟩
    apply (U.boundaries p t n hp a).mpr
    apply (U.boundaries p (p+r) n (by omega) a).mp
    have mono : Monotone (fun i => {x | B V.cpl i p n x}) :=
      monotone_nat_of_le_succ fun i x => (V.pages.nested i p n x).2.1
    exact mono (show r ≤ p+r by omega) hr
  · intro x
    obtain ⟨a,ha,rfl⟩ := (V.pages.page t p n).onto x
    exact U.onto (convergence V.lim h).2.2.1 p t n hp a ((cyc a).mp ha)

end IndexGeometry.TOP05.TowerLimit

