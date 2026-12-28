import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberSystem
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HInfiniteSerreGeneralMap

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open JointTopology.LocalSystems JointTopology.LocalHomology
universe u v w
namespace JointTopology.Homotopy.HInfiniteSerre
open HSerreH HReplacements.Spec HFiberSystem.Spec HFiberWeak.Spec HFilteredNatural
open HCG.Spec C4_2.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open JointTopology.Compare
open HCG (forgetK)
namespace General
variable {A B C : Pages.{w}}
theorem bijectiveStep (f : PageMap A B) (r : ℤ) (hr : 2 ≤ r)
    (h : ∀ p n, Function.Bijective (f.f r p n)) (p n : ℤ) :
    Function.Bijective (f.f (r+1) p n) := by
  suffices aux : ∀ s m, Function.Bijective (f.f (r+1) (s-r) (m-1)) by
    have a := aux (p+r) (n+1)
    rw [add_sub_cancel_right, add_sub_cancel_right] at a
    exact a
  intro s m
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨z,rfl⟩ := A.onto r (s-r) (m-1) hr x
    have hz := f.step r (s-r) (m-1) hr _ _ ⟨z,rfl,rfl⟩
    rw [hx] at hz
    obtain ⟨y,hy⟩ := (B.exact r s m hr _).mp hz
    obtain ⟨w,rfl⟩ := (h s m).2 y
    rw [← f.comm r s m hr] at hy
    obtain ⟨z',he,hz'⟩ := (A.exact r s m hr _).mpr ⟨w,(h _ _).1 hy⟩
    exact (congrArg (A.next r (s-r) (m-1)) (Subtype.ext he.symm)).trans hz'
  · intro y
    obtain ⟨z,rfl⟩ := B.onto r (s-r) (m-1) hr y
    obtain ⟨x,hx⟩ := (h _ _).2 z.val
    have hker : A.d r (s-r) (m-1) x = 0 := by
      apply (h (s-r-r) (m-1-1)).1
      rw [f.comm _ _ _ hr, hx, map_zero]
      exact z.property
    let a : (A.d r (s-r) (m-1)).ker := ⟨x,hker⟩
    obtain ⟨b,hb,hb'⟩ := f.step r (s-r) (m-1) hr _ _ ⟨a,rfl,rfl⟩
    exact ⟨_, hb'.symm.trans (congrArg _ (Subtype.ext (hb.trans hx)))⟩

theorem bijectiveLater (f : PageMap A B)
    (h : ∀ p q : ℕ, Function.Bijective (f.f 2 p ((p : ℤ)+q)))
    (r : ℤ) (hr : 2 ≤ r) (p n : ℤ) : Function.Bijective (f.f r p n) := by
  suffices aux : ∀ k : ℕ, ∀ i j, Function.Bijective (f.f (2+k) i j) by
    have he : 2 + ((r-2).toNat : ℤ) = r := by omega
    have a := aux (r-2).toNat p n
    rw [he] at a
    exact a
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    intro i j
    by_cases bad : i < 0 ∨ j < i
    · let := A.quadrant 2 i j le_rfl bad
      let := B.quadrant 2 i j le_rfl bad
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
    · have hi : (i.toNat : ℤ) = i := by omega
      have hj : i + ((j-i).toNat : ℤ) = j := by omega
      have a := h i.toNat (j-i).toNat
      rw [hi,hj] at a
      exact a
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact bijectiveStep f _ (by omega) ih

def divide (f : PageMap A C) (i : PageMap B C)
    (hi : ∀ r, 2 ≤ r → ∀ p n, Function.Bijective (i.f r p n)) :
    PageMap A B := by
  classical
  let t (r p n : ℤ) : A.E r p n →+ B.E r p n :=
    if h : 2 ≤ r then
      (AddEquiv.ofBijective (i.f r p n) (hi r h p n)).symm.toAddMonoidHom.comp (f.f r p n)
    else 0
  have ht (r p n : ℤ) (h : 2 ≤ r) (x) : i.f r p n (t r p n x) = f.f r p n x := by
    dsimp only [t]
    rw [dite_eq_left h]
    exact (AddEquiv.ofBijective _ (hi r h p n)).apply_symm_apply _
  have comm (r p n : ℤ) (h : 2 ≤ r) (x) :
      t r (p-r) (n-1) (A.d r p n x) = B.d r p n (t r p n x) := by
    apply (hi r h _ _).1
    rw [ht _ _ _ h,i.comm _ _ _ h,ht _ _ _ h,f.comm _ _ _ h]
  refine ⟨t,comm,?_⟩
  rintro r p n h x y ⟨z,rfl,rfl⟩
  have hz : B.d r p n (t r p n z.val) = 0 := by
    rw [← comm _ _ _ h,show A.d r p n z.val = 0 from z.property,map_zero]
  let b : (B.d r p n).ker := ⟨_,hz⟩
  refine ⟨b,rfl,(hi (r+1) (by omega) p n).1 ?_⟩
  rw [ht _ _ _ (by omega)]
  obtain ⟨u,hu,eu⟩ := i.step r p n h _ _ ⟨b,rfl,rfl⟩
  obtain ⟨v,hv,ev⟩ := f.step r p n h _ _ ⟨z,rfl,rfl⟩
  exact eu.symm.trans ((congrArg _ (Subtype.ext (hu.trans
    ((ht _ _ _ h z.val).trans hv.symm)) : u = v)).trans ev)

theorem divide_apply (f : PageMap A C) (i : PageMap B C)
    (hi : ∀ r, 2 ≤ r → ∀ p n, Function.Bijective (i.f r p n))
    (r p n : ℤ) (h : 2 ≤ r) x :
    i.f r p n ((divide f i hi).f r p n x) = f.f r p n x := by
  simp only [divide,dite_eq_left h]
  exact (AddEquiv.ofBijective _ (hi r h p n)).apply_symm_apply _

theorem reflect {T V : ℤ → ModuleCat.{w} ℤ}
    (a : Abutment A T) (b : Abutment B V) (n : ℤ) (hn : 0 ≤ n)
    (i : T n →+ V n) (hi : ∀ p x, x ∈ a.F p n → i x ∈ b.F p n)
    (hg : ∀ p (x : a.F p n) (y : b.F p n), y.val = i x.val →
      b.gr p n y = 0 → a.gr p n x = 0)
    (p : ℤ) (x : T n) (hx : i x ∈ b.F p n) : x ∈ a.F p n := by
  suffices ∀ k : ℕ, x ∈ a.F (p+k) n → x ∈ a.F p n by
    apply this (n-p).toNat
    rw [a.full _ _ hn (by omega)]
    trivial
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    apply ih
    rw [Nat.cast_succ,← add_assoc] at h
    let j := p + (k : ℤ) + 1
    have he : j-1 = p+k := by dsimp [j]; omega
    rw [← he,← a.ker j n hn ⟨x,h⟩]
    apply hg j _ ⟨i x,hi j x h⟩ rfl
    rw [b.ker j n hn,he]
    exact b.mono p _ n (by omega) hx

open P202Specs.RelativeSingularChains (Pair)
section
variable (r : Rules.{u,v}) {P Q : Pair.{u}}
  {L : System.{0,max u v} ℤ P.space} {N W : System.{0,max u v} ℤ Q.space}

theorem covComp (f : P ⟶ Q) (a : L ⟶ pullback f.map N)
    (b : N ⟶ pullback (𝟙 Q.space) W) (c : L ⟶ pullback f.map W)
    (h : ∀ x, a.app x ≫ b.app ⟨f.map x.as⟩ = c.app x) :
    cov r f a ≫ cov r (𝟙 Q) (K := W) b = cov r f c := by
  have e : a ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom) b ≫
      (compIso f.map (𝟙 Q.space) W).hom = c := by
    apply NatTrans.ext
    funext x
    change a.app x ≫ b.app ⟨f.map x.as⟩ ≫ 𝟙 _ = _
    rw [Category.comp_id,h]
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have he := (((r P L n).2 (B := N) f).1 a).2 (D := Q) (E := W) (𝟙 Q) b x
  change relativePush (𝟙 Q) (K := W) b n (relativePush f a n x) =
    relativePush f (K := W) (a ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom) b ≫
      (compIso f.map (𝟙 Q.space) W).hom) n x at he
  rw [e] at he
  exact he

theorem covUnit (N : System.{0,max u v} ℤ Q.space) :
    cov r (𝟙 Q) (K := N) (unitIso N).hom = 𝟙 _ := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext (r Q N n).1.2.2.2.2.1)

theorem covIso (b : N ⟶ pullback (𝟙 Q.space) W) (h : ∀ x, IsIso (b.app x))
    (p : ℕ) : Function.Bijective (homologyMap (cov r (𝟙 Q) (K := W) b) p) := by
  have := NatIso.isIso_of_isIso_app b
  let d : W ⟶ pullback (𝟙 Q.space) N := (unitIso W).hom ≫ inv b ≫ (unitIso N).hom
  have hi : IsIso (cov r (𝟙 Q) (K := W) b) := by
    refine ⟨cov r (𝟙 Q) (K := N) d,?_,?_⟩
    · rw [← covUnit r N]
      apply covComp
      intro x
      change b.app x ≫ 𝟙 _ ≫ (inv b).app x ≫ 𝟙 _ = 𝟙 _
      simp
    · rw [← covUnit r W]
      apply covComp
      intro x
      change (𝟙 _ ≫ (inv b).app x ≫ 𝟙 _) ≫ b.app x = 𝟙 _
      simp
  apply (ConcreteCategory.isIso_iff_bijective _).mp
  exact (homologyFunctor _ _ p).map_isIso _
end

open scoped unitInterval
theorem serreOfHurewicz {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (s : C(E,B)) (h : C1_5.Spec.IsHurewiczFibration.{u,u,u} s) :
    C1_5.Spec.IsSerreFibration s := by
  intro m F a ha
  let U := Fin m → I
  let d : C(kProd (ULift.{u} U) I,kProd U I) :=
    ⟨fun z => forgetK.symm ((forgetK z).1.down,(forgetK z).2),
      (HCGMaps.product U I).comp ((continuous_uliftDown.comp
        HCGMaps.forgetContinuous.fst).prodMk HCGMaps.forgetContinuous.snd)⟩
  let j : C(kProd U I,kProd (ULift.{u} U) I) :=
    ⟨fun z => forgetK.symm (ULift.up (forgetK z).1,(forgetK z).2),
      (HCGMaps.product _ I).comp ((continuous_uliftUp.comp
        HCGMaps.forgetContinuous.fst).prodMk HCGMaps.forgetContinuous.snd)⟩
  obtain ⟨G,g0,g1⟩ := h (ULift.{u} U) (F.comp d)
    ⟨fun x => a x.down,a.continuous.comp continuous_uliftDown⟩ (fun x => ha x.down)
  exact ⟨G.comp j, fun x => g0 (ULift.up x), fun x t => g1 (ULift.up x) t⟩

variable {X Y : Fibration.{u}} {M : Type v} [AddCommGroup M] {r : Rules.{u,v}}
def repl (Y : Fibration.{u}) : Fibration.{u} :=
  let h := HPathFib.endpoint Y.s
  letI := h.choose
  { E := TopCat.of (mappingPath Y.s)
    B := Y.B
    s := ⟨pathProj Y.s,h.choose_spec.choose⟩
    serre := serreOfHurewicz (⟨pathProj Y.s,h.choose_spec.choose⟩ : C(mappingPath Y.s,Y.B)) h.choose_spec.choose_spec }

def incPath (Y : Fibration.{u}) : Square Y (repl Y) :=
  ⟨⟨constantPath Y.s,(HPathFib.shrink Y.s).1⟩,ContinuousMap.id _,fun _ => rfl⟩

variable (g : Square X Y) (c : CellularMap X.B Y.B) (J : g.b.Homotopy c.map)
    (G : C(mappingPath X.s,mappingPath Y.s)) (ho : HLayerMap.Over X.s Y.s c.map G)

def approxSquare (ho : HLayerMap.Over X.s Y.s c.map G) : Square X (repl Y) :=
  ⟨G.comp ⟨constantPath X.s,(HPathFib.shrink X.s).1⟩,c.map,
    fun x => ho (constantPath X.s x)⟩

def Tracks : Prop :=
  ∀ x (y : hofib X.s x), G (forgetK y).val =
    (forgetK (move Y.s (J.evalAt x) (image X.s Y.s g.e g.b g.w y))).val

theorem atConstant {Z : Fibration.{u}} (k : Square X Z) (x : X.B)
    (F : C(hofib X.s x,hofib Z.s (k.b x)))
    (hF : ∀ y, F y = image X.s Z.s k.e k.b k.w y)
    (j : C(Fiber X.s x,hofib X.s x)) (hj : Constant X.s x j)
    (l : C(Fiber Z.s (k.b x),hofib Z.s (k.b x))) (hl : Constant Z.s (k.b x) l)
    (y : Fiber X.s x) (z : Fiber Z.s (k.b x))
    (hz : (forgetK z).val = k.e (forgetK y).val) : F (j y) = l z := by
  obtain ⟨A,B,hA,hB,hs,_⟩ := HFiberSystem.natural.{u,0} X.s Z.s k.e k.b k.w
  have e : F = A x := ContinuousMap.ext fun a => (hF a).trans (hA x a).symm
  have d : B x y = z := forgetK.injective (Subtype.ext ((hB x y).trans hz.symm))
  rw [e,← d]
  exact DFunLike.congr_fun (hs x j l hj hl) y

theorem incStalk (M : Type v) [AddCommGroup M] (q : ℕ) (x : Y.B)
    (F : C(hofib Y.s x,hofib (repl Y).s x))
    (hF : ∀ y, F y = image Y.s (repl Y).s (incPath Y).e (incPath Y).b (incPath Y).w y)
    (l : C(Fiber (repl Y).s x,hofib (repl Y).s x)) (hl : Constant (repl Y).s x l) :
    (H M q).map (TopCat.ofHom F) = (H M q).map (TopCat.ofHom l) := by
  obtain ⟨j,hj,hJ⟩ := HFiberSystem.comparison.{u,v} Y.s Y.serre x
  have hi := (hJ M q).1
  apply (cancel_epi ((H M q).map (TopCat.ofHom j))).mp
  rw [← Functor.map_comp,← Functor.map_comp]
  apply congrArg (H M q).map
  apply TopCat.ext
  intro y
  exact atConstant (incPath Y) x F hF j hj l hl y (j y) (hj y)

variable (S : Sequence M X r) (U : Sequence M Y r) (V : Sequence M (repl Y) r)
abbrev sys (q : ℕ) := system (S.act q)
theorem incBijective (i : PageMap U.pages V.pages)
    (hi : Natural U V (incPath Y) i) (p q : ℕ) :
    Function.Bijective (i.f 2 p ((p : ℤ)+q)) := by
  obtain ⟨F,b,hF,hb,he⟩ := hi.2.2 q
  have iso : ∀ x, IsIso (b.app x) := by
    rintro ⟨x⟩
    obtain ⟨l,hl,hL⟩ := HFiberSystem.comparison.{u,v} _ (repl Y).serre x
    rw [hb,incStalk M q x (F x) (hF x) l hl]
    exact (hL M q).1
  have h := covIso r (Q := emptyPair Y.B) (N := system (U.act q))
    (W := system (V.act q)) b iso p
  have e := funext (he p)
  change V.second p q ∘ (i.f 2 p ((p : ℤ)+q)) =
    (homologyMap (cov r (𝟙 (emptyPair Y.B)) (K := sys (X := repl Y) V q) b) p) ∘
      U.second p q at e
  rw [← Function.Bijective.of_comp_iff' (V.second p q).bijective,e]
  exact h.comp (U.second p q).bijective

theorem stalkTriangle (ht : Tracks g c J G) (q : ℕ) (x : X.B)
    (F : C(hofib X.s x,hofib Y.s (g.b x)))
    (hF : ∀ y, F y = image X.s Y.s g.e g.b g.w y)
    (A : C(hofib X.s x,hofib (repl Y).s (c.map x)))
    (hA : ∀ y, A y = image X.s (repl Y).s (approxSquare c G ho).e c.map
      (approxSquare c G ho).w y)
    (B : C(hofib Y.s (c.map x),hofib (repl Y).s (c.map x)))
    (hB : ∀ y, B y = image Y.s (repl Y).s (incPath Y).e (incPath Y).b (incPath Y).w y) :
    ((H M q).map (TopCat.ofHom F) ≫ (H M q).map (TopCat.ofHom (U.T (J.evalAt x)))) ≫
      (H M q).map (TopCat.ofHom B) = (H M q).map (TopCat.ofHom A) := by
  obtain ⟨j,hj,hJ⟩ := HFiberSystem.comparison.{u,v} X.s X.serre x
  obtain ⟨l,hl,_⟩ := HFiberSystem.comparison.{u,v} _ (repl Y).serre (c.map x)
  rw [incStalk M q _ B hB l hl]
  have hi := (hJ M q).1
  apply (cancel_epi ((H M q).map (TopCat.ofHom j))).mp
  simp only [← Functor.map_comp]
  apply congrArg (H M q).map
  apply TopCat.ext
  intro y
  symm
  apply atConstant (approxSquare c G ho) x A hA j hj l hl y (U.T (J.evalAt x) (F (j y)))
  change (forgetK (U.T (J.evalAt x) (F (j y)))).val = G (constantPath X.s (forgetK y).val)
  rw [U.correct,hF,← ht, hj]
  rfl


theorem localTriangle (r : Rules.{u,v}) {P Q : Pair.{u}}
    (L : System.{0,max u v} ℤ P.space) (N W : System.{0,max u v} ℤ Q.space)
    (u t : P ⟶ Q) (J : u.map.hom.Homotopy t.map.hom)
    (hj : ∀ s (x : P.subspace), J (s,x.val) ∈ Q.subspace)
    (a : L ⟶ pullback u.map N) (b : N ⟶ pullback (𝟙 Q.space) W)
    (d : L ⟶ pullback t.map W)
    (h : ∀ x, (a ≫ (homotopyIso (f := u.map) (g := t.map) J N).hom).app x ≫
      b.app ⟨t.map x.as⟩ = d.app x) (p : ℕ) (z : (chains r P L).homology p) :
    homologyMap (cov r t d) p z = homologyMap (cov r (𝟙 Q) (K := W) b) p
      (homologyMap (cov r u a) p z) := by
  have e := covComp r (P := P) (Q := Q) (L := L) (N := N) (W := W) t
    (a ≫ (homotopyIso (f := u.map) (g := t.map) J N).hom) b d h
  rw [(LocalHomology.homotopy r L N u t J hj p).1 a,← e,homologyMap_comp,ModuleCat.comp_apply]

theorem secondLaw (ht : Tracks g c J G)
    (i : PageMap U.pages V.pages) (hi : Natural U V (incPath Y) i)
    (k : PageMap S.pages V.pages) (hk : Natural S V (approxSquare c G ho) k)
    (f : PageMap S.pages U.pages)
    (hf : ∀ p n x, i.f 2 p n (f.f 2 p n x) = k.f 2 p n x) (q : ℕ) :
    ∃ (F : ∀ x, C(hofib X.s x,hofib Y.s (g.b x)))
      (a : sys S q ⟶ pullback (TopCat.ofHom g.b) (sys U q)),
      (∀ x y, F x y = image X.s Y.s g.e g.b g.w y) ∧
      (∀ x, a.app ⟨x⟩ = (H M q).map (TopCat.ofHom (F x))) ∧
      ∀ (p : ℕ) z, U.second p q (f.f 2 p ((p : ℤ)+q) z) =
        homologyMap (cov r (baseMap (B := X.B) (Y := Y.B) g.b) a) p (S.second p q z) := by
  obtain ⟨F,_,hF,_,_,hn⟩ := HFiberSystem.natural.{u,v} X.s Y.s g.e g.b g.w
  let a : sys S q ⟶ pullback (TopCat.ofHom g.b) (sys U q) :=
    { app := fun x => (H M q).map (TopCat.ofHom (F x.as))
      naturality := by
        rintro ⟨x⟩ ⟨y⟩ ⟨p⟩
        exact (hn S.T U.T S.correct U.correct M q p).1 }
  refine ⟨F,a,hF,fun _ => rfl,?_⟩
  intro p z
  obtain ⟨A,d,hA,hd,ed⟩ := hk.2.2 q
  obtain ⟨B,b,hB,hb,eb⟩ := hi.2.2 q
  let u := baseMap (B := X.B) (Y := Y.B) g.b
  let t := baseMap (B := X.B) (Y := Y.B) c.map
  have ep := localTriangle r (P := emptyPair X.B) (Q := emptyPair Y.B)
    (sys S q) (sys U q) (sys (X := repl Y) V q) u t J (fun _ x => x.property.elim) a b d
    (by
      rintro ⟨x⟩
      rw [hb,hd]
      exact stalkTriangle g c J G ho U ht q x (F x) (hF x) (A x) (hA x)
        (B (c.map x)) (hB (c.map x))) p (S.second p q z)
  obtain ⟨y,hy⟩ := (U.second p q).surjective
    (homologyMap (cov r u (L := sys S q) (K := sys U q) a) p (S.second p q z))
  refine Eq.trans (congrArg (U.second p q) ((incBijective U V i hi p q).1
    ((V.second p q).injective ?_))) hy
  rw [hf,ed,eb,hy]
  exact ep


theorem totalTriangle (M : Type v) [AddCommGroup M] (ht : Tracks g c J G)
    (n : ℤ) (hs : Function.Surjective (push M Y (repl Y) (incPath Y) n))
    (x : total M X n) :
    push M Y (repl Y) (incPath Y) n (push M X Y g n x) =
    push M X (repl Y) (approxSquare c G ho) n x := by
  let t : (repl Y).E ⟶ Y.E := TopCat.ofHom
    (⟨pathSource Y.s,(HPathFib.shrink Y.s).2.1⟩ : C(mappingPath Y.s,Y.E))
  have ti : TopCat.ofHom (incPath Y).e ≫ t = 𝟙 Y.E := rfl
  have tk : TopCat.ofHom (approxSquare c G ho).e ≫ t = TopCat.ofHom g.e := by
    apply TopCat.ext
    intro z
    let y : hofib X.s (X.s z) := forgetK.symm ⟨constantPath X.s z,rfl⟩
    exact congrArg (pathSource Y.s) (ht (X.s z) y)
  have left (z : total M Y n) :
      homologyMap ((K M).map t) n (push M Y (repl Y) (incPath Y) n z) = z := by
    change homologyMap ((K M).map t) n
      (homologyMap ((K M).map (TopCat.ofHom (incPath Y).e)) n z) = z
    rw [← ModuleCat.comp_apply,← homologyMap_comp,← Functor.map_comp,ti,
      (K M).map_id,homologyMap_id]
    rfl
  obtain ⟨z,hz⟩ := hs (push M X (repl Y) (approxSquare c G ho) n x)
  refine Eq.trans ?_ hz
  apply congrArg (push M Y (repl Y) (incPath Y) n)
  refine Eq.trans ?_ (left z)
  rw [hz]
  change homologyMap ((K M).map (TopCat.ofHom g.e)) n x =
    homologyMap ((K M).map t) n
      (homologyMap ((K M).map (TopCat.ofHom (approxSquare c G ho).e)) n x)
  rw [← ModuleCat.comp_apply,← homologyMap_comp,← Functor.map_comp,tk]

end General
open General

theorem generalMap : generalMapType.{u,v} := by
  intro M _ r D cell _ _ X Y g ha
  obtain ⟨c,J,G,ho,_,ht⟩ := ha
  obtain ⟨i,hi,ci⟩ := cell Y (repl Y) (incPath Y) (fun _ _ h => h)
  obtain ⟨k,hk,_⟩ := cell X (repl Y) (approxSquare c G ho) (fun p => c.skeletal (p+1))
  have h2 := incBijective (D Y) (D (repl Y)) i hi
  have bij := bijectiveLater i h2
  have triangle (n : ℤ) (hn : 0 ≤ n) := totalTriangle g c J G ho M ht n
    (show Function.Surjective (push M Y (repl Y) (incPath Y) n) by
      obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact (ci h2 m).2)
  refine ⟨divide k i bij,?_,?_,secondLaw g c J G ho (D X) (D Y) (D (repl Y)) ht
    i hi k hk _ (fun p n => divide_apply k i bij 2 p n le_rfl)⟩
  · intro p n x hx
    by_cases hn : 0 ≤ n
    · refine reflect (D Y).abut (D (repl Y)).abut n hn
        (push M Y (repl Y) (incPath Y) n) (fun j => hi.1 j n) ?_ p _ ?_
      · intro j a b he hz
        apply (bij _ (by omega : 2 ≤ n+2) j n).1
        rw [hi.2.1 j n hn a b he,hz,map_zero]
      · rw [triangle n hn]
        exact hk.1 p n x hx
    · have h : Subsingleton (total M Y n) := ModuleCat.isZero_iff_subsingleton.mp
        (P202.SingularChains.ordinary_negative_homology ℤ M Y.E n (by omega))
      rw [Subsingleton.elim (push M X Y g n x) 0]
      exact AddSubgroup.zero_mem _
  · intro p n hn x y hy
    let z : (D (repl Y)).abut.F p n :=
      ⟨_,hk.1 p n x.val x.property⟩
    have he : z.val = push M Y (repl Y) (incPath Y) n y.val := by
      rw [hy,triangle n hn]
    apply (bij _ (by omega : 2 ≤ n+2) p n).1
    rw [divide_apply _ _ _ _ _ _ (by omega),hk.2.1 p n hn x z rfl,hi.2.1 p n hn y z he]

end JointTopology.Homotopy.HInfiniteSerre
