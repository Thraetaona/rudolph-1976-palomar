module

public import Frontier.RudolphCoverRank.Statements
public import Frontier.RudolphRealOrbit.Proofs
public import Frontier.RudolphSheetTransfer.Proofs
public import Frontier.RudolphCyclicRank.Proofs
public import Frontier.RudolphFullRank.Proofs
public import Frontier.RudolphPairRank.Proofs
public import Frontier.RudolphOuter.Proofs
public import Frontier.RudolphOuterH1.Proofs
public import Frontier.RudolphRepresent.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphCoverRank
open Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTube Frontier.RudolphFilled
  Frontier.RudolphSpace Frontier.RudolphCyclicRank Frontier.RudolphRealOrbit
  Frontier.RudolphCochainCover Frontier.RudolphCochainEnds Frontier.RudolphCocycles
  Frontier.RudolphHeight Frontier.RudolphHeightBoundary Frontier.RudolphStep
  Frontier.RudolphTower Frontier.RudolphLift
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G}

theorem sheets (Z : FiberBundleCore X X ℤ) (reg : Regular π W)
    (l : G →+ ℤ) (sur : Function.Surjective l)
    (h : IsCoveringMap (RudolphTower.forget Z W l)) :
    RudolphTransfer.Sheets (⟨RudolphTower.forget Z W l,h.continuous⟩ : C(W.TotalSpace,Z.TotalSpace))
      (fun g : l.ker => ⟨RudolphSpace.deck W g.val, reg.acts _⟩) := by
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · rintro ⟨y,i⟩
    change ℤ at i
    obtain ⟨j,rfl⟩ := sur i
    exact ⟨⟨y,j⟩,rfl⟩
  · rintro ⟨y,i⟩
    change G at i
    exact congrArg (fun g : G => (⟨y,g⟩ : W.TotalSpace)) (zero_add i)
  · rintro g u ⟨y,i⟩
    change G at i
    exact congrArg (fun g : G => (⟨y,g⟩ : W.TotalSpace)) (add_assoc g.val u.val i).symm
  · rintro g ⟨y,i⟩
    change G at i
    apply congrArg (fun n : ℤ => (⟨y,n⟩ : Z.TotalSpace))
    change l (g.val + i) = l i
    rw [map_add,show l g.val = 0 from g.property,zero_add]
  · rintro ⟨y,i⟩ ⟨z,j⟩ e
    have eq : y = z := congrArg Z.proj e
    subst z
    change G at i j
    have eq' : l i = l j := congrArg (fun w : Z.TotalSpace => (show ℤ from w.snd)) e
    let g : l.ker := ⟨j-i,by rw [AddMonoidHom.mem_ker,map_sub,eq',sub_self]⟩
    refine ⟨g,congrArg (fun b : G => (⟨y,b⟩ : W.TotalSpace)) (sub_add_cancel j i),?_⟩
    intro k hk
    have e' : k.val + i = j := congrArg (fun w : W.TotalSpace => (show G from w.snd)) hk
    exact Subtype.ext (eq_sub_of_add_eq e')

theorem pair {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}
    (t : Tube d e r) (pos : 0 < a) (lt : a < r) (hc : IsCompact (K d e a))
    {Y : Type} [TopologicalSpace Y] (p : Y → ↥(complement d)) (cover : IsCoveringMap p)
    (k : Type) [Field k] (m : Module.Finite k (H2 k Y))
    (b : Module.Finite k (H1 k ↥(p ⁻¹' RudolphFullRank.old d e a))) :
    OnPair k p (K d e a) (full d e a) := by
  obtain ⟨_,_,ind⟩ := RudolphFullRank.fullRank t pos lt p cover
  have mf := (ind k).2 b
  obtain ⟨c,l⟩ := RudolphPairRank.compact t pos lt p cover k m
  have rel := l mf
  exact ⟨m,c,mf,rel,fun h law => ⟨(law _ hc).1,@(law _ hc).2 k _ (full d e a) rel⟩⟩

theorem rank : Rank_Stmt := by
  intro xs k d hs hd e r a tube pos lt x hx t ht hi deg Z reg one
  let _ := isPathConnected_iff_pathConnectedSpace.mp (RudolphSmooth.exterior k d hd).1
  have body := RudolphFilled.body xs k d hs hd e r tube a pos lt
  obtain ⟨H,start,last,_⟩ := RudolphDiskExterior.retract d e r tube a pos lt
  have compress : RudolphCompact.Compress ↥(complement d) := ⟨H,start,_,body.1,last⟩
  obtain ⟨s,fs,reps⟩ := RudolphRepresent.represent hd compress
  have abs (F : Type) [Field F] : Module.Finite F (H2 F Z.TotalSpace) :=
    (cyclic t hi one reg F ⟨s,fs,(reps Z.TotalSpace ⟨Z.proj,Z.continuous_proj⟩ reg.cover).2 F⟩).1
  obtain ⟨connected,gens⟩ := RudolphOuter.outer xs k d hs hd e r tube a pos lt
  have rim := @RudolphOuterH1.outer k d e r a hd tube pos lt connected gens x hx t ht hi
  let _ : Finite (AddMonoidHom.id ℤ).ker := by rw [AddMonoidHom.ker_id]; infer_instance
  have ex (p : ℕ) (g : (AddMonoidHom.id ℤ).ker) : p • g = 0 := by
    have h : g = 0 := Subtype.ext (show g.val = 0 from g.property)
    rw [h,smul_zero]
  have cyc (p : ℕ) [Fact p.Prime] :=
    rim reg (AddMonoidHom.id ℤ) one p (ex p)
  refine ⟨abs,fun p _ => pair tube pos lt body.1 Z.proj reg.cover _ (abs _) (cyc p).1,
    pair tube pos lt body.1 Z.proj reg.cover _ (abs ℝ) (cyc 2).2,?_⟩
  intro G _ _ π W hw l _ hl cover p _ exp
  have sur : Function.Surjective l := fun n =>
    ⟨n • π (cls t),by rw [map_zsmul,hl,zsmul_eq_mul,Int.cast_id,mul_one]⟩
  have modp := RudolphTransfer.transfer (sheets Z hw l sur cover) p exp (abs _)
  have re := RudolphRealOrbit.passage hw l (π (cls t)) hl
    ⟨s,fs,(reps W.TotalSpace ⟨W.proj,W.continuous_proj⟩ hw.cover).1⟩ p modp
  have old := rim hw l hl p exp
  exact ⟨pair tube pos lt body.1 W.proj hw.cover _ modp old.1,
    pair tube pos lt body.1 W.proj hw.cover _ re old.2⟩

end
end Frontier.RudolphCoverRank
