import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09a2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Factor
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ChangeBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09a1

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u v w z t l m
namespace PC2D1.FND06.D01_09a2

theorem derived : derivedExpected.{u,w} := by
  intro V _ B U Z M h emb crit le
  obtain ⟨E,trace,fr,factors⟩ := Factor.factor.{u,w} U Z M h emb crit le
  refine ⟨E,trace,fr,fun X a ha n s => trace X a ha (tuple B.large.pair n s),?_⟩
  intro rank
  obtain ⟨codes,j,I,k,F⟩ := factors rank
  have mem (x y) : edge E.toShort rank x y ↔ B.r (k x).val (k y).val :=
    F.elementaryK (Core.mem (0 : Fin 2) 1) ![x,y]
  have inj : Function.Injective k := by
    intro x y
    have e : x = y ↔ k x = k y := F.elementaryK (Core.eq (0 : Fin 2) 1) ![x,y]
    exact e.mpr
  refine ⟨codes,(D01_09a1.represent fr E.toShort rank).1,j,I,k,F,?_,?_⟩
  · intro wf
    exact Subrelation.wf (fun {x y} e => (mem x y).mp e)
      (InvImage.wf (fun x => (k x).val) wf)
  intro inaccessible R D hier dr K L hK hL incl
  obtain ⟨cover,agree,below,missing⟩ := F.agreement inaccessible R D hier dr K L hK hL incl
  choose i hi using fun x : Below B.r L => cover x.val x.property
  refine ⟨⟨i,?_,hi,?_,fun A sub x => agree A sub x.val x.property (i x) (hi x)⟩,below,missing⟩
  · intro x y e
    exact Subtype.ext ((hi x).symm.trans ((congrArg (fun a => (k a).val) e).trans (hi y)))
  · intro x y
    rw [mem, hi]
    constructor
    · intro hy
      let z : Below B.r L := ⟨_,(hier.2.2.2.1 _ _ hL).1 x.val x.property _ hy⟩
      exact ⟨z,hy,inj (Subtype.ext (hi z).symm)⟩
    · rintro ⟨z,hz,rfl⟩
      rwa [hi]

theorem changeBase : changeExpected.{u,v,w,z} := by
  refine ⟨?_,ChangeBase.ranks,ChangeBase.ambient⟩
  intro M Q B agree E
  obtain ⟨F,uses,graph⟩ := ChangeBase.transfer agree E.toShort
  exact ⟨F,uses,graph E.graph E.codes,fun fr rank => D01_09a1.represent fr F rank⟩

theorem commutingSquare : squareExpected.{u,v,w,z,t,l,m} :=
  ⟨ChangeBase.square,ChangeBase.codes⟩

end PC2D1.FND06.D01_09a2
