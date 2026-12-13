import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PoleFiltrationBases
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open Specs.GeoVolumeTwo.PoleFiltrationBases
open SchemeFoundations.LineBundles (restrictSection_tensorSection)
open scoped TensorProduct

universe u
noncomputable section
namespace GeoVolumeTwo.PoleFiltrationBases
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open private tensor_frame tensorSection_smul isIso_sectionMap_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private unit_one_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
open private pullSection_restrict pullSection_restrict_smul pullSection_frame pullSection_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private restrictModule_refl restrictModule_comp
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

private lemma extend {R A D E : Type*} [AddCommGroup A] [AddCommGroup D] [AddCommGroup E]
    {n : ℕ} (f : A →+ D) (g : D →+ E) (hf : Function.Injective f)
    (hex : ∀ d, (∃ a, f a = d) ↔ g d = 0)
    (a : (Fin n → R) → A) (b : R → D) (d : (Fin (n+1) → R) → D)
    (ha : Function.Bijective a) (hb : Function.Bijective (fun r => g (b r)))
    (hd : ∀ c r, d (Fin.snoc c r) = f (a c) + b r) : Function.Bijective d := by
  have eval (c : Fin n → R) (r : R) : g (d (Fin.snoc c r)) = g (b r) := by
    rw [hd, map_add, (hex _).mp ⟨_,rfl⟩, zero_add]
  constructor
  · intro x y
    induction x using Fin.snocCases with | snoc c r =>
      induction y using Fin.snocCases with | snoc c' r' =>
        intro h
        have eq := congrArg g h
        rw [eval,eval] at eq
        obtain rfl := hb.1 eq
        rw [hd,hd] at h
        rw [ha.1 (hf (add_right_cancel h))]
  · intro t
    obtain ⟨r,hr⟩ := hb.2 (g t)
    change g (b r) = g t at hr
    obtain ⟨s,hs⟩ := (hex (t - b r)).mpr (by rw [map_sub,hr,sub_self])
    obtain ⟨c,rfl⟩ := ha.2 s
    exact ⟨Fin.snoc c r, by rw [hd,hs,sub_add_cancel]⟩

variable {X B : Scheme.{u}} {L M : X.Modules} {V : X.Opens}

private lemma normalizedPull (o : B ⟶ X) (h : ⊤ ≤ o ⁻¹ᵁ V)
    (s : Γ(M,⊤)) (e : Γ(M,V)) (he : IsIso (sectionMap e))
    (a : Γ(X,V)) (hs : res V s = a • e) (ha : o.appLE V ⊤ h a = 1) :
    Function.Bijective (fun r : Γ(B,⊤) => r • (show Γ((Scheme.Modules.pullback o).obj M,⊤) from pullSection o s)) := by
  have eq : restrictModule h (pullSection o e) = pullSection o s := by
    change restrictModule le_top s = a • e at hs
    calc
      _ = o.appLE V ⊤ h a • restrictModule h (pullSection o e) := by rw [ha,one_smul]
      _ = _ := by
        rw [← pullSection_restrict_smul, ← hs, pullSection_restrict, restrictModule_comp]
        exact restrictModule_refl _
  rw [← eq]
  exact (isIso_sectionMap_iff _).mp (pullSection_frame o e he) ⊤ h

private def shift (z : Γ(L,⊤)) (n : ℕ) :
    Γ(tensorPower L n,⊤) →+ Γ(tensorPower L (n+1),⊤) :=
  AddMonoidHom.mk' (step z n) (by
    intro a b
    unfold step tensorSection
    rw [TensorProduct.add_tmul]
    exact map_add ((tensorToSheaf _ _).app _).hom _ _)

private lemma shiftScalar (z : Γ(L,⊤)) (n : ℕ) (a : Γ(X,⊤)) (s : Γ(tensorPower L n,⊤)) :
    shift z n (a • s) = a • shift z n s := by
  simpa only [one_smul,mul_one] using! tensorSection_smul ⊤ a (1 : Γ(X,⊤)) s z

private def append (z : Γ(L,⊤)) {n : ℕ} (v : Fin n → Γ(tensorPower L n,⊤))
    (s : Γ(tensorPower L (n+1),⊤)) : Fin (n+1) → Γ(tensorPower L (n+1),⊤) :=
  Fin.snoc (fun i => step z n (v i)) s

private lemma nextBasis (p : X ⟶ B) (o : B ⟶ X) (hop : o ≫ p = 𝟙 B)
    (z : Γ(L,⊤)) {n : ℕ} {v : Fin n → Γ(tensorPower L n,⊤)}
    (hv : basisOver p v) (s : Γ(tensorPower L (n+1),⊤))
    (ex : Function.Injective (step z n) ∧
      ∀ t, (∃ a, step z n a = t) ↔ pullSection o t = 0)
    (hs : Function.Bijective (fun r : Γ(B,⊤) =>
      r • (show Γ((Scheme.Modules.pullback o).obj (tensorPower L (n+1)),⊤) from pullSection o s))) :
    basisOver p (append z v s) := by
  let N := tensorPower L (n+1)
  let g : Γ(N,⊤) →+ Γ((Scheme.Modules.pullback o).obj N,⊤) :=
    AddMonoidHom.mk' (fun t => pullSection o t) (fun t u =>
      map_add (((Scheme.Modules.pullbackPushforwardAdjunction o).unit.app N).app ⊤).hom t u)
  unfold basisOver at *
  refine extend (shift z n) g ex.1 ex.2 _ (fun r => p.appTop r • s) _ hv ?_ ?_
  · have id (r : Γ(B,⊤)) : o.app ⊤ (p.appTop r) = r := by
      change (o ≫ p).appTop r = r
      rw [hop, Scheme.Hom.id_appTop]
      rfl
    have eq (r : Γ(B,⊤)) : g (p.appTop r • s) =
        r • (show Γ((Scheme.Modules.pullback o).obj N,⊤) from pullSection o s) := by
      change pullSection o (p.appTop r • s) = _
      rw [pullSection_smul, id]
    rw [funext eq]
    exact hs
  · intro c r
    dsimp only [append]
    rw [Fin.sum_univ_castSucc, map_sum]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, shiftScalar]
    rfl

private lemma first (p : X ⟶ B) (s : Γ(M,⊤))
    (hs : Function.Bijective (fun a : Γ(B,⊤) => p.appTop a • s)) :
    basisOver p (fun _ : Fin 1 => s) := by
  unfold basisOver
  simp only [Fin.sum_univ_one]
  exact hs.comp (show Function.Bijective (fun c : Fin 1 → Γ(B,⊤) => c 0) from
    ⟨fun c d h => funext fun i => by rw [Subsingleton.elim i 0]; exact h,
     fun a => ⟨fun _ => a,rfl⟩⟩)

private lemma powerFrame (P : Powers L)
    (h0 : ∀ U e, P U e 0 = (1 : Γ(X,U)))
    (hs : ∀ U e n, P U e (n+1) = tensorSection _ L U (P U e n) e)
    (e : Γ(L,V)) (he : IsIso (sectionMap e)) (n : ℕ) :
    IsIso (sectionMap (P V e n)) := by
  induction n with
  | zero => rw [h0]; exact unit_one_frame V
  | succ n ih => rw [hs]; exact tensor_frame ih he

private lemma coeff (s : Γ(M,V)) (e : Γ(M,V)) (he : IsIso (sectionMap e)) :
    ∃ a : Γ(X,V), s = a • e := by
  obtain ⟨a,ha⟩ := ((isIso_sectionMap_iff _).mp he V le_rfl).2 s
  exact ⟨a, by simpa only [SchemeFoundations.LineBundles.restrictSection_self] using ha.symm⟩

private lemma shiftCoeff (P : Powers L)
    (hs : ∀ U e n, P U e (n+1) = tensorSection _ L U (P U e n) e)
    (z : Γ(L,⊤)) {n : ℕ} {s : Γ(tensorPower L n,⊤)} {a : Γ(X,V)}
    (h : res V s = a • P V (res V z) n) :
    res V (step z n s) = a • P V (res V z) (n+1) := by
  rw [hs]
  refine (restrictSection_tensorSection (homOfLE (show V ≤ ⊤ from le_top)) s z).trans ?_
  change tensorSection _ L V (res V s) (res V z) = _
  rw [h]
  simpa only [one_smul,mul_one] using! tensorSection_smul V a (1 : Γ(X,V))
    (P V (res V z) n) (res V z)

theorem orderedBases : Specs.GeoVolumeTwo.PoleFiltrationBases.orderedBases.{u} := by
  intro X B p o hop L _ z P mul h0 hs hr hm h1 hex x y V e he a b hx hy h ha hb
  let xx := mul 2 2 x x
  let xy := mul 2 3 x y
  let xxx := mul 4 2 xx x
  have hxx : res V xx = (a*a) • P V e 4 := hm 2 2 x x V e he a a hx hx
  have hxy : res V xy = (a*b) • P V e 5 := hm 2 3 x y V e he a b hx hy
  have hxxx : res V xxx = (a*a*a) • P V e 6 := hm 4 2 xx x V e he _ _ hxx hx
  have frame := powerFrame P h0 hs e he
  have prod (r t : Γ(X,V)) (u : o.appLE V ⊤ h r = 1) (v : o.appLE V ⊤ h t = 1) :
      o.appLE V ⊤ h (r*t) = 1 := by
    rw [map_mul, u, v, one_mul]
  let v₁ : Fin 1 → Γ(tensorPower L 1,⊤) := fun _ => P ⊤ z 1
  let v₂ := append z v₁ x
  let v := append z v₂ y
  let v₄ := append z v xx
  let v₅ := append z v₄ xy
  let w := append z v₅ xxx
  have b₁ : basisOver p v₁ := first p _ h1
  have b₂ : basisOver p v₂ := nextBasis p o hop z b₁ x (hex 1 le_rfl (by decide))
    (normalizedPull o h x _ (frame 2) a hx ha)
  have b₃ : basisOver p v := nextBasis p o hop z b₂ y (hex 2 (by decide) (by decide))
    (normalizedPull o h y _ (frame 3) b hy hb)
  have b₄ : basisOver p v₄ := nextBasis p o hop z b₃ xx (hex 3 (by decide) (by decide))
    (normalizedPull o h xx _ (frame 4) _ hxx (prod _ _ ha ha))
  have b₅ : basisOver p v₅ := nextBasis p o hop z b₄ xy (hex 4 (by decide) (by decide))
    (normalizedPull o h xy _ (frame 5) _ hxy (prod _ _ ha hb))
  have b₆ : basisOver p w := nextBasis p o hop z b₅ xxx (hex 5 (by decide) le_rfl)
    (normalizedPull o h xxx _ (frame 6) _ hxxx (prod _ _ (prod _ _ ha ha) ha))
  have vz : v 0 = P ⊤ z 3 := by
    rw [hs ⊤ z 2, hs ⊤ z 1]
    rfl
  refine ⟨v,w,vz,rfl,b₃,b₆,?_⟩
  intro W hz
  let f := res W z
  have fw := powerFrame P h0 hs f hz
  obtain ⟨r,hx'⟩ := coeff (res W x) _ (fw 2)
  obtain ⟨t,hy'⟩ := coeff (res W y) _ (fw 3)
  have hh0 : res W (v 0) = (1 : Γ(X,W)) • P W f 3 := by
    rw [vz,hr,one_smul]
  have hh1 : res W (v 1) = r • P W f 3 := shiftCoeff P hs z hx'
  have hh2 : res W (v 2) = t • P W f 3 := hy'
  have hh3 : res W xx = (r^2) • P W f 4 := by
    rw [pow_two]
    exact hm 2 2 x x W f hz _ _ hx' hx'
  have hh4 : res W xy = (r*t) • P W f 5 := hm 2 3 x y W f hz _ _ hx' hy'
  have hh5 : res W xxx = (r^3) • P W f 6 := by
    rw [pow_succ]
    exact hm 4 2 xx x W f hz _ _ hh3 hx'
  refine ⟨r,t,hx',hy',?_,?_⟩
  · intro i
    fin_cases i
    · exact hh0
    · exact hh1
    · exact hh2
  · intro i
    fin_cases i
    · exact shiftCoeff P hs z (shiftCoeff P hs z (shiftCoeff P hs z hh0))
    · exact shiftCoeff P hs z (shiftCoeff P hs z (shiftCoeff P hs z hh1))
    · exact shiftCoeff P hs z (shiftCoeff P hs z (shiftCoeff P hs z hh2))
    · exact shiftCoeff P hs z (shiftCoeff P hs z hh3)
    · exact shiftCoeff P hs z hh4
    · exact hh5

end GeoVolumeTwo.PoleFiltrationBases
