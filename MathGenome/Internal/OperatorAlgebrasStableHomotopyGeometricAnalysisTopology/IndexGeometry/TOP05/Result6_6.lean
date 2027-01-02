import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_17
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result6_5

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.LowStems
open TheoriesSpec AdamsSpec TowerSpec TowerSpec.Multiplication AdamsCompletionSpec
open AdamsCompletion ModTwoAdamsSpec Couples
open FiniteGeneration (finiteIso stableSphere serre)
set_option maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
variable {P : Presentation.{0}} {E : Ho.{0}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F (AdamsSpec.sphere P)}

lemma sphereBound (P : Presentation.{0}) : Bounded (AdamsSpec.sphere P) 0 := by
  refine ⟨fun j => finiteIso (spherePi P j).some.symm (stableSphere serre j),fun j hj => ?_⟩
  have := sphereDegree.1 j hj
  exact (spherePi P j).some.addCommGroupIsoToAddEquiv.injective.subsingleton

lemma input (P : Presentation.{0}) : Input P (AdamsSpec.sphere P) := by
  obtain ⟨S,hs,x,hx⟩ := Tower.sphereTests P 0
  obtain ⟨y,hy⟩ := TowerSpheres.unitTest P Tower.sphereTests
  obtain ⟨e,_⟩ := TowerSpheres.identify hy hx
  exact ⟨_,.inl (.sphere ⟨S,0,hs,⟨P.comparison.inverse.mapIso e ≪≫
    (P.comparison.unitIso.app _).symm⟩⟩),𝟙 _,𝟙 _,Category.id_comp _⟩

lemma hopf (P : Presentation.{0}) :
    ∃ x : group (AdamsSpec.sphere P) 1, x ≠ 0 ∧ ∀ y : group (AdamsSpec.sphere P) 1,
      (y = 0 ∨ y = x) ∧ (2 : ℕ) • y = 0 := by
  obtain ⟨p,h,e,l,u,_,hn,hd,ha⟩ := firstStableStem
  let i := (spherePi P 1).some.addCommGroupIsoToAddEquiv
  generalize FirstStemSpec.stabilize _ = a at hn hd ha
  refine ⟨i.symm a,by simpa using hn,fun y => ?_⟩
  rcases ha (i y) with h|h
  · have := i.injective (h.trans (map_zero i).symm)
    simp [this]
  · exact ⟨.inr (i.injective (h.trans (i.apply_symm_apply _).symm)),
      i.injective (by rw [two_nsmul,map_add,h,hd,map_zero])⟩

section
variable [Preadditive Ho.{0}] [IsIso F.loc]
def up (a : AdamsSpec.sphere P ⟶ F.I) (Y : Ho.{0}) : (letI := P.derived; Y ⟶ F.I ⊗ Y) :=
  letI := P.derived
  (λ_ Y).inv ≫ right P a Y

omit [Preadditive Ho.{0}] [IsIso F.loc] in
lemma generate {Y : Ho.{0}} (hy : Bounded Y 0) (b : AdamsSpec.sphere P ⟶ Y)
    (hb : Function.Bijective ((homotopy 0).map b))
    (hi : Bounded F.I 0) (a : AdamsSpec.sphere P ⟶ F.I)
    (ha : Function.Surjective ((homotopy 0).map a)) :
    letI := P.derived
    ∀ x : group (F.I ⊗ Y) 1, ∃ y : group Y 1, ∃ z : group (F.I ⊗ AdamsSpec.sphere P) 1,
      x = (homotopy 1).map (up (F := F) a Y) y + (homotopy 1).map (F.I ◁ b) z := by
  letI := P.derived
  letI := P.braiding
  obtain ⟨C,g,t⟩ := Tower.cofiber P b
  have hc := raised (sphereBound P) hy t hb.2
  obtain ⟨δ,ex,ex'⟩ := boundaryExact t 0
  have tr : Triangle P (F.I ◁ b) (F.I ◁ g) :=
    Tower.triangleIso (β_ _ _) (β_ _ _) (β_ _ _)
      (by simp [right]) (by simp [right]) (Tower.smashTriangle t F.I)
  have su : Function.Surjective ((homotopy 1).map (up (F := F) a C)) := by
    unfold up
    rw [Functor.map_comp]
    exact (smashArrow P hc hi ha).2.comp
      ((homotopy 1).mapIso (λ_ C).symm).addCommGroupIsoToAddEquiv.surjective
  intro x
  obtain ⟨w,hw⟩ := su ((homotopy 1).map (F.I ◁ g) x)
  obtain ⟨y,rfl⟩ := (ex w).mp (hb.1 (((ex' _).mpr ⟨w,rfl⟩).trans (map_zero _).symm))
  have nat : g ≫ up (F := F) a C = up (F := F) a Y ≫ F.I ◁ g := by
    unfold up right; erw [← Category.assoc g,leftUnitor_inv_naturality,Category.assoc,whisker_exchange,Category.assoc]
  have eq : (homotopy 1).map (F.I ◁ g) (x - (homotopy 1).map (up (F := F) a Y) y) = 0 := by
    erw [map_sub,← hw,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,← Functor.map_comp,nat,sub_self]
  obtain ⟨z,hz⟩ := (Adams.triangleExact tr 1 _).mp eq
  exact ⟨y,z,by rw [hz,add_sub_cancel]⟩

def drop (F : Fiber P R) [IsIso F.loc] (Y : Ho.{0}) : smash P F.I Y ⟶ Y :=
  letI := P.derived
  right P (F.i ≫ inv F.loc) Y ≫ (λ_ Y).hom

omit [Preadditive Ho.{0}] in
lemma drop_step (D : Resolution F (AdamsSpec.sphere P)) (s : ℕ) :
    step F _ s (D.localStage s) = drop F (stage F (AdamsSpec.sphere P) s) := by
  letI := P.derived
  let H := tensorRight (stage F (AdamsSpec.sphere P) s)
  change H.map F.i ≫ inv (H.map F.loc) ≫ _ = H.map (F.i ≫ inv F.loc) ≫ _
  rw [Functor.map_comp,Functor.map_inv,Category.assoc]

/-- Each stage has bottom group ℤ mapping by 2^s. Its first homotopy
group is killed by two, and after the initial step each transition
is zero on that group. -/
lemma stages (D : Resolution F (AdamsSpec.sphere P)) (he : ModPrime two E) (s : ℕ) :
    let Y := stage F (AdamsSpec.sphere P) s
    Bounded Y 0 ∧
    (∃ b : AdamsSpec.sphere P ⟶ Y, Function.Bijective ((homotopy 0).map b) ∧
      b ≫ toInput D s = (2^s : ℕ) • 𝟙 _ ∧
      (s ≠ 0 → ∀ x, (homotopy 1).map b x = 0)) ∧
    (∀ x : group Y 1, (2 : ℕ) • x = 0) ∧
    (s ≠ 0 → ∀ x, (homotopy 1).map (drop F Y) x = 0) := by
  letI := P.derived
  obtain ⟨hi,a,ha,sur⟩ := unitFiber F he
  have comp (Y : Ho.{0}) : up (F := F) a Y ≫ drop F Y = (2 : ℕ) • 𝟙 _ := by
    let H := tensorRight Y
    have : H.Additive := rightAdditive P Y
    change ((λ_ Y).inv ≫ H.map a) ≫ H.map (F.i ≫ inv F.loc) ≫ (λ_ Y).hom = _
    rw [Category.assoc,← Category.assoc (H.map a),← H.map_comp,ha,H.map_nsmul,H.map_id,
      Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,Iso.inv_hom_id]
    rfl
  have ss (j : ℤ) (hj : j ≠ 0) : Subsingleton (group (layer F (AdamsSpec.sphere P) 0) j) := by
    have := he.2 j hj
    exact ((homotopy j).mapIso (ρ_ E)).addCommGroupIsoToAddEquiv.injective.subsingleton
  have inj : Function.Injective ((homotopy 1).map (drop F (AdamsSpec.sphere P))) := by
    rw [← show step F _ 0 (D.localStage 0) = drop F (AdamsSpec.sphere P) from drop_step D 0]
    have : Subsingleton (group (smash P E (stage F (AdamsSpec.sphere P) 0)) (1+1)) := ss (1+1) (by decide)
    exact injectiveFiber (D.triangles 0) 1 (Function.surjective_to_subsingleton _)
  obtain ⟨_,_,hh⟩ := hopf P
  have kill (x : group (F.I ⊗ AdamsSpec.sphere P) 1) : (2 : ℕ) • x = 0 := by
    apply inj
    rw [map_nsmul,map_zero,(hh _).2]
  have allKill (Y : Ho.{0}) (hy : Bounded Y 0) (b : AdamsSpec.sphere P ⟶ Y)
      (hb : Function.Bijective ((homotopy 0).map b))
      (zb : ∀ x, (homotopy 1).map b x = 0)
      (ky : ∀ x : group Y 1, (2 : ℕ) • x = 0) :
      ∀ x, (homotopy 1).map (drop F Y) x = 0 := by
      intro x
      have gen := generate hy b hb hi a sur
      obtain ⟨y,z,rfl⟩ := gen x
      have nat : F.I ◁ b ≫ drop F Y = drop F (AdamsSpec.sphere P) ≫ b := by
        unfold drop right; erw [← Category.assoc,whisker_exchange,Category.assoc,leftUnitor_naturality,Category.assoc]
      erw [map_add,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
        ← Functor.map_comp,← Functor.map_comp,comp,mapMultiple P,ky,zero_add,nat,
        Functor.map_comp,ConcreteCategory.comp_apply]
      exact zb _
  induction s with
  | zero =>
    refine ⟨sphereBound P,⟨𝟙 _,?_,?_,by simp⟩,fun y => (hh y).2,by simp⟩
    · erw [CategoryTheory.Functor.map_id]; exact Function.bijective_id
    · simp [toInput]
  | succ s ih =>
    obtain ⟨hy,⟨b,hb,eb,zb⟩,ky,_⟩ := ih
    let Y := stage F (AdamsSpec.sphere P) s
    obtain ⟨hy',hu⟩ := smashArrow P hy hi sur
    have ub : Function.Bijective ((homotopy 0).map (up (F := F) a Y)) := by
      constructor
      · intro x y e
        have h := congrArg ((homotopy 0).map (drop F Y)) e
        erw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp,
          comp,mapMultiple P,mapMultiple P] at h
        obtain ⟨x,rfl⟩ := hb.2 x
        obtain ⟨y,rfl⟩ := hb.2 y
        rw [← map_nsmul,← map_nsmul] at h
        let d := (spherePi P 0).some.addCommGroupIsoToAddEquiv.trans sphereDegree.2.choose
        have e' := congrArg d (hb.1 h)
        rw [map_nsmul,map_nsmul,two_nsmul,two_nsmul] at e'
        exact congrArg _ (d.injective (by omega))
      · unfold up
        rw [Functor.map_comp]
        exact hu.comp ((homotopy 0).mapIso (λ_ Y).symm).addCommGroupIsoToAddEquiv.surjective
    have gen := generate hy b hb hi a sur
    let c := b ≫ up (F := F) a Y
    suffices H : Function.Bijective ((homotopy 0).map c) ∧
        c ≫ toInput D (s+1) = (2^(s+1) : ℕ) • 𝟙 _ ∧
        (∀ x, (homotopy 1).map c x = 0) ∧
        ∀ x : group (smash P F.I Y) 1, (2 : ℕ) • x = 0 from
      ⟨hy',⟨c,H.1,H.2.1,fun _ => H.2.2.1⟩,H.2.2.2,
       fun _ => allKill _ hy' c H.1 H.2.2.1 H.2.2.2⟩
    unfold c
    refine ⟨?_,?_,?_,?_⟩
    · rw [Functor.map_comp]; exact ub.comp hb
    · rw [toInput,drop_step D,Category.assoc,← Category.assoc (up (F := F) a Y),comp,
        Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,eb,smul_smul,pow_succ']
    · intro x
      by_cases h : s = 0
      · subst s
        apply inj
        erw [map_zero,← ConcreteCategory.comp_apply,← Functor.map_comp,Category.assoc,
          show up (F := F) a Y ≫ drop F (AdamsSpec.sphere P) = (2 : ℕ) • 𝟙 Y from comp Y,
          Functor.map_comp,ConcreteCategory.comp_apply,mapMultiple P]
        exact (hh _).2
      · rw [Functor.map_comp,ConcreteCategory.comp_apply,zb h,map_zero]
    · intro x
      obtain ⟨y,z,rfl⟩ := gen x
      erw [smul_add,← map_nsmul,← map_nsmul,ky,kill,map_zero,map_zero,zero_add]
end

open LowStemsSpec
variable (V : Data D)
abbrev incl (s : ℕ) (n : ℤ) := Tower.Symbols.f V.laws s n

lemma lineOf (s : ℕ) (n : ℤ) (x : V.cpl.D s n)
    (prev : Function.Injective (i V.cpl s (n+1)))
    (nz : incl V s n x ∉ (incl V (s+1) n).range)
    (span : ∀ y, j V.cpl s n y = 0 ∨ j V.cpl s n y = j V.cpl s n x) :
    Line V s n (incl V s n x) (j V.cpl s n x) := by
  refine ⟨(Tower.pullbackFiltration _ _ _ _).mpr ⟨x,rfl⟩,
    fun h => nz ((Tower.pullbackFiltration _ _ _ _).mp h),?_,fun _ => Bj _,?_⟩
  · change (homotopy (-n)).map (V.quot.incl s)
      ((homotopy (-n)).map (insert P R (stage F (AdamsSpec.sphere P) s)) x) =
      (homotopy (-n)).map (V.lim.into ≫ V.lim.pr (s+1))
        ((homotopy (-n)).map V.lim.compare ((homotopy (-n)).map (toInput D s) x))
    erw [← ConcreteCategory.comp_apply,← Functor.map_comp,V.quot.factor,
      ← ConcreteCategory.comp_apply,← Functor.map_comp,V.lim.compatible,
      ← ConcreteCategory.comp_apply,← Functor.map_comp]
  intro r _ hx
  constructor
  · intro e
    obtain ⟨z,g,h⟩ := ((V.pages.page r s n).zero _ _).mp e
    obtain ⟨w,hw⟩ := (ij (C := V.cpl) (p := s) (n := n) (x-z)).mp (by rw [map_sub,h,sub_self])
    apply nz
    refine ⟨w,?_⟩
    change Tower.Symbols.f V.laws (↑s+1) n w = Tower.Symbols.f V.laws s n x
    erw [← Tower.Symbols.compat,hw,map_sub,← Tower.Symbols.down V.laws g,map_zero,sub_zero]
  · intro z
    obtain ⟨a,ha,rfl⟩ := (V.pages.page r s n).onto z
    obtain ⟨y,rfl⟩ := (jk a).mp (prev (((ki _).mpr ⟨a,rfl⟩).trans (map_zero _).symm))
    rcases span y with e|e
    · exact .inl (((V.pages.page r s n).zero _ _).mpr (e.symm ▸ Bzero))
    · exact .inr (((V.pages.page r s n).eq _ _ _ _).mpr (by rw [e,sub_self]; exact Bzero))

variable [IsIso F.loc] [Preadditive Ho.{0}]
def deg (P : Presentation.{0}) :=
  (spherePi P 0).some.addCommGroupIsoToAddEquiv.trans sphereDegree.2.choose

omit [Preadditive Ho.{0}] in
lemma parity (J : Degrees P) (he : ModPrime two E) :
    deg P ((homotopy 0).map J.zero.hom (J.a 0)) % 2 = 1 := by
  let x := (homotopy 0).map J.zero.hom (J.a 0)
  by_contra h
  let z := (deg P).symm (deg P x / 2)
  have eq : x = (2 : ℕ) • z := by
    apply (deg P).injective
    rw [two_nsmul,map_add,show deg P z = _ from (deg P).apply_symm_apply _]
    change deg P x % 2 ≠ 1 at h
    omega
  let e : group E 0 ≃+ ZMod 2 := he.1.some
  obtain ⟨f,hf⟩ := (J.universal 0 E).2 (e.symm 1)
  have a : (homotopy 0).map (J.zero.inv ≫ f) x = e.symm 1 := by
    unfold x
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,Iso.hom_inv_id_assoc]
    exact hf
  apply one_ne_zero (α := ZMod 2)
  rw [← e.apply_symm_apply 1,← a,eq,map_nsmul,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

lemma coord (he : ModPrime two E) (s : ℕ) :
    ∃ e : V.cpl.D s 0 ≃+ ℤ, ∀ x,
      deg P (incl V s 0 x) = 2^s * e x := by
  obtain ⟨b,hb,eb,_⟩ := (stages D he s).2.1
  let g := AddEquiv.ofBijective ((homotopy 0).map b).hom hb
  refine ⟨g.symm.trans (deg P),?_⟩
  intro x
  obtain ⟨y,rfl⟩ := g.surjective x
  change deg P ((homotopy 0).map (toInput D s) ((homotopy 0).map b y)) =
    2^s * deg P (g.symm (g y))
  erw [← ConcreteCategory.comp_apply,← Functor.map_comp,eb,mapMultiple P,
    map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,g.symm_apply_apply]

lemma inj0 (he : ModPrime two E) (s : ℕ) : Function.Injective (incl V s 0) := by
  obtain ⟨e,h⟩ := coord V he s
  intro x y hxy
  apply e.injective
  apply mul_left_cancel₀ (show (2 : ℤ)^s ≠ 0 by positivity)
  rw [← h,← h,hxy]

lemma injStep (he : ModPrime two E) (s : ℕ) : Function.Injective (i V.cpl s 0) := by
  intro x y h
  apply inj0 V he (s+1)
  change Tower.Symbols.f V.laws (↑s+1) 0 x = Tower.Symbols.f V.laws (↑s+1) 0 y
  erw [← Tower.Symbols.compat,← Tower.Symbols.compat,h]

lemma zeroLine (he : ModPrime two E) (J : Degrees P) (s : ℕ) (x : V.cpl.D s 0)
    (hx : incl V s 0 x = (2^s : ℕ) • (homotopy 0).map J.zero.hom (J.a 0)) :
    Line V s 0 ((2^s : ℕ) • (homotopy 0).map J.zero.hom (J.a 0)) (j V.cpl s 0 x) := by
  obtain ⟨e,h⟩ := coord V he s
  obtain ⟨g,k⟩ := coord V he (s+1)
  have step (w) : e (i V.cpl s 0 w) = 2 * g w := by
    apply mul_left_cancel₀ (show (2 : ℤ)^s ≠ 0 by positivity)
    rw [← h,← mul_assoc,← pow_succ,← k]
    exact congrArg (deg P) (Tower.Symbols.compat V.laws s 0 w)
  have odd : e x % 2 = 1 := by
    have a := h x
    rw [hx,map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at a
    rw [← mul_left_cancel₀ (show (2 : ℤ)^s ≠ 0 by positivity) a]
    exact parity J he
  have even (y : V.cpl.D s 0) (a : e y % 2 = 0) : j V.cpl s 0 y = 0 := by
    apply (ij _).mpr
    refine ⟨g.symm (e y / 2),e.injective ?_⟩
    rw [step,g.apply_symm_apply]
    omega
  rw [← hx]
  apply lineOf
  · have sub : Subsingleton (V.cpl.D (↑s+1) (0+1)) :=
      (stages D he (s+1)).1.2 (-1) (by decide)
    exact @Function.injective_of_subsingleton _ _ sub _
  · rintro ⟨w,hw⟩
    have a := step w
    have b : i V.cpl s 0 w = x := inj0 V he s ((Tower.Symbols.compat V.laws s 0 w).trans hw)
    rw [b] at a
    omega
  · intro y
    by_cases a : e y % 2 = 0
    · exact .inl (even y a)
    · exact .inr (sub_eq_zero.mp (by rw [← map_sub]; apply even; rw [map_sub]; omega))

lemma killStep (he : ModPrime two E) (s : ℕ) (hs : s ≠ 0) (x) :
    i V.cpl s (-1) x = 0 := by
  change (homotopy 1).map (step F _ s (D.localStage s)) x = 0
  rw [drop_step D]
  exact (stages D he s).2.2.2 hs x

lemma vanish (he : ModPrime two E) (s : ℕ) (hs : s ≠ 1) :
    Subsingleton (V.pages.page 1 s (-1)).G := by
  apply subsingleton_of_forall_eq 0
  intro z
  obtain ⟨a,ha,rfl⟩ := (V.pages.page 1 s (-1)).onto z
  apply ((V.pages.page 1 s (-1)).zero _ _).mpr
  cases s with
  | zero =>
    letI := P.derived
    have := he.2 1 (by decide)
    have sub : Subsingleton (V.cpl.E 0 (-1)) :=
      ((homotopy 1).mapIso (ρ_ E)).addCommGroupIsoToAddEquiv.injective.subsingleton
    exact (sub.elim 0 a) ▸ Bzero
  | succ s =>
    have inj : Function.Injective (i V.cpl (s+1 : ℕ) (-1+1)) := injStep V he _
    obtain ⟨y,rfl⟩ := (jk a).mp (inj (((ki _).mpr ⟨a,rfl⟩).trans (map_zero _).symm))
    apply (B_at (a := s) (by omega) _).mpr
    refine ⟨y,?_,rfl⟩
    rw [← killStep V he s (by omega) y]
    exact Down.step (.refl _ _)

lemma hopfLine (he : ModPrime two E) (η : group (AdamsSpec.sphere P) (-(-1 : ℤ)))
    (hn : η ≠ 0) (gen : ∀ x : group (AdamsSpec.sphere P) (-(-1 : ℤ)), x = 0 ∨ x = η) :
    ∃ b, Line V 1 (-1) η b := by
  letI := P.derived
  have sub (q : ℤ) (h : q ≠ 0) :
      Subsingleton (group (smash P E (stage F (AdamsSpec.sphere P) 0)) q) := by
    have := he.2 q h
    exact ((homotopy q).mapIso (ρ_ E)).addCommGroupIsoToAddEquiv.injective.subsingleton
  have inj : Function.Injective (incl V 1 (-1)) := by
    change Function.Injective ((homotopy (-(-1 : ℤ))).map (toInput D 1)).hom
    rw [toInput,show toInput D 0 = 𝟙 _ from rfl,Category.comp_id]
    have := sub (-(-1 : ℤ)+1) (by decide)
    exact injectiveFiber (D.triangles 0) (-(-1 : ℤ)) (Function.surjective_to_subsingleton _)
  obtain ⟨x,hx⟩ := (Adams.triangleExact (D.triangles 0) (-(-1 : ℤ)) η).mp (sub (-(-1 : ℤ)) (by decide) |>.elim _ _)
  have eq : incl V 1 (-1) x = η := by
    change (homotopy (-(-1 : ℤ))).map (toInput D 1) x = η
    erw [toInput,show toInput D 0 = 𝟙 _ from rfl,Category.comp_id,hx]
  refine ⟨j V.cpl 1 (-1) x,?_⟩
  rw [← eq]
  apply lineOf V 1 (-1) x (injStep V he 1)
  · rintro ⟨w,hw⟩
    have h : incl V 1 (-1) (i V.cpl 1 (-1) w) = η :=
      (Tower.Symbols.compat V.laws 1 (-1) w).trans (hw.trans eq)
    erw [killStep V he 1 (by decide),map_zero] at h
    exact hn h.symm
  · intro y
    rcases gen (incl V 1 (-1) y) with h|h
    · rw [inj (h.trans (map_zero _).symm),map_zero]; exact .inl rfl
    · exact .inr (congrArg _ (inj (h.trans eq.symm)))

open TowerBoundary (evalComp)

lemma product (he : ModPrime two E) (J : Degrees P) (U : Symbols V)
    (f : ∀ s, J.S 0 ⟶ stage F (AdamsSpec.sphere P) s)
    (hf : ∀ s, f s ≫ toInput D s = (2^s : ℕ) • J.zero.hom) :
    letI := P.derived
    ∀ (M : Pairing V V V J (λ_ (AdamsSpec.sphere P)).hom U U U) (s : ℕ),
    let x := fun s => (homotopy 0).map (f s) (J.a 0)
    M.raw s 1 0 0 (s+1 : ℕ) 0 (by omega) rfl
      (j V.cpl s 0 (x s)) (j V.cpl 1 0 (x 1)) =
      j V.cpl (s+1 : ℕ) 0 (x (s+1)) := by
  letI := P.derived
  intro M s x
  let S := AdamsSpec.sphere P
  let v := (f s ⊗ₘ f 1) ≫ M.w s 1
  have lift : M.raw s 1 0 0 (s+1 : ℕ) 0 (by omega) rfl
      (j V.cpl s 0 (x s)) (j V.cpl 1 0 (x 1)) =
      j V.cpl (s+1 : ℕ) 0 ((homotopy 0).map v (J.test 0 0)) := by
    have e := M.onLayers s 1 0 0 (f s ≫ insert P R _) (f 1 ≫ insert P R _)
    erw [← tensorHom_comp_tensorHom,Category.assoc,M.square,← Category.assoc _ (M.w s 1),
      evalComp _ (f s),evalComp _ (f 1),
      evalComp _ _ (insert P R (stage F S (s+1)))] at e
    exact e
  rw [lift]
  apply congrArg (j V.cpl (s+1 : ℕ) 0)
  apply inj0 V he (s+1)
  have rightMul (k : ℕ) : (k • J.zero.hom) ▷ J.S 0 = k • (J.zero.hom ▷ J.S 0) := by
    have := rightAdditive P (J.S 0)
    exact (tensorRight (J.S 0)).map_nsmul
  have eq : (J.split 0 0 0 rfl).hom ≫ v ≫ toInput D (s+1) = f (s+1) ≫ toInput D (s+1) := by
    unfold v
    erw [Category.assoc _ (M.w s 1),M.over,← Category.assoc (f s ⊗ₘ f 1),
      tensorHom_comp_tensorHom,hf,hf,hf,MonoidalCategory.tensorHom_def,Category.assoc _ (S ◁ _),
      leftUnitor_naturality,rightMul,Preadditive.nsmul_comp,Preadditive.comp_nsmul,
      ← Category.assoc,J.left,Iso.inv_hom_id_assoc,smul_smul,pow_one,pow_succ]
  change (homotopy 0).map (toInput D (s+1)) ((homotopy 0).map v
    ((homotopy 0).map (J.split 0 0 0 rfl).hom (J.a 0))) =
    (homotopy 0).map (toInput D (s+1)) ((homotopy 0).map (f (s+1)) (J.a 0))
  erw [← evalComp,← evalComp,← evalComp,eq]

omit [Preadditive Ho.{0}] in
theorem result : LowStemsSpec.result := by
  refine ⟨firstStableStem,ModTwoAdams.result.1,?_⟩
  intro P E R he hc
  letI := P.derived
  obtain ⟨F,loc,D,V,U,J,calculation,_,pair⟩ := (PrimeAdams.result P two E R he hc).2 _ (input P)
  obtain ⟨M⟩ := pair (λ_ (AdamsSpec.sphere P)).hom
  letI := V.lim.add
  have hhopf := hopf P
  rw [← neg_neg (1 : ℤ)] at hhopf
  obtain ⟨η,hn,hη⟩ := hhopf
  have gen := fun x => (hη x).1
  obtain ⟨b,hb⟩ := hopfLine V he η hn gen
  choose g hg using powerLift D he
  let f := fun s => J.zero.hom ≫ g s
  have hf (s : ℕ) : f s ≫ toInput D s = (2^s : ℕ) • J.zero.hom := by
    unfold f
    rw [Category.assoc,hg,Preadditive.comp_nsmul,Category.comp_id]
    rfl
  let x := fun s => (homotopy 0).map (f s) (J.a 0)
  refine ⟨F,loc,D,V,U,J,M,calculation,fun s => j V.cpl s 0 (x s),b,η,hn,gen,?_,?_,hb,vanish V he,?_,?_⟩
  · have iso : Nonempty (group (AdamsSpec.sphere P) (-(-1 : ℤ)) ≃+ FirstStemSpec.stem) := by
      rw [neg_neg]
      exact ⟨(spherePi P 1).some.addCommGroupIsoToAddEquiv⟩
    obtain ⟨e⟩ := iso
    refine ⟨e,fun z hz => ?_⟩
    obtain ⟨x,rfl⟩ := e.surjective z
    rcases gen x with h|h
    · exact False.elim (hz (by rw [h,map_zero]))
    · exact congrArg e h.symm
  · intro s
    apply zeroLine V he J s (x s)
    change (homotopy 0).map (toInput D s) ((homotopy 0).map (f s) (J.a 0)) = _
    have := piAdditive P 0
    rw [← evalComp,hf,Functor.map_nsmul]
    rfl
  · intro s h k l
    obtain ⟨_,e⟩ := (M.pages 1).reps s 1 0 0 (s+1 : ℕ) 0 (by omega) rfl _ _ h k
    refine e.trans ?_
    apply ((V.pages.page 1 (s+1 : ℕ) 0).eq _ _ _ _).mpr
    erw [product V he J U f hf M s,sub_self]
    exact Bzero
  · intro h k
    have sub := vanish V he 2 (by decide)
    exact ⟨sub.elim _ _,sub.elim _ _⟩

end IndexGeometry.TOP05.LowStems
